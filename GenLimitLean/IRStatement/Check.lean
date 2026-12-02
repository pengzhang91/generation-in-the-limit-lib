import Lean.Elab.Command
import Lean.Elab.SyntheticMVars
import Lean.Elab.Tactic.NormCast
import Lean.Util.Sorry

open Lean Elab Command

/--
Whether `push_cast` proves `a ↔ b`, by a proof that the kernel checks. An IR statement writes no
type conversion, as in exact arithmetic, and Lean places them at the leaves: `↑a + ↑b` where the
declaration may have `↑(a + b)`. These are different terms but the same proposition once
`push_cast` has moved every conversion to the leaves; it uses only Lean's lemmas about conversions.
-/
def IRStatement.castEquivalent (a b : Expr) : TermElabM Bool := do
  let goal := mkApp2 (mkConst ``Iff) a b
  let mvar ← Meta.mkFreshExprMVar goal
  try
    let rest ← Tactic.run mvar.mvarId! do
      Tactic.evalTactic (← `(tactic| (push_cast; try exact Iff.rfl)))
    unless rest.isEmpty do return false
  catch _ => return false
  let proof ← instantiateMVars mvar
  if proof.hasMVar || proof.hasFVar || proof.hasSorry then return false
  let env ← getEnv
  match Kernel.check env {} proof with
  | .ok type => return (Kernel.isDefEq env {} type goal).toOption.getD false
  | .error _ => return false

/--
`#check_statement name against P` checks that the kernel considers the full declared
type of `name` definitionally equal to the proposition `P`, or equal to it once `push_cast`
has moved the type conversions of both (`IRStatement.castEquivalent`). Write all theorem
parameters as binders in `P`. The declaration's universe names are in scope.
-/
def IRStatement.checkReading (info : ConstantInfo) (prop : Syntax) : CommandElabM Unit := do
  let name := info.name
  liftTermElabM do
    Term.withLevelNames info.levelParams do
      let candidate ← Term.elabTermEnsuringType prop (some (mkSort .zero))
      Term.synthesizeSyntheticMVarsNoPostponing
      let candidate ← instantiateMVars candidate
      if candidate.hasExprMVar || candidate.hasFVar || candidate.hasSorry then
        throwErrorAt prop "the statement must be closed and contain no holes or sorry"

      -- Only inferred universe levels in the candidate may be instantiated.
      -- The reference type is taken verbatim from the environment with rigid levels.
      if candidate.hasLevelMVar then
        discard <| Meta.withTransparency .all <| Meta.isDefEq candidate info.type
      let candidate ← instantiateMVars candidate
      if candidate.hasLevelMVar then
        throwErrorAt prop "unresolved universe levels in statement for '{name}'; specify the universes"

      let env ← getEnv
      discard <| ofExceptKernelException (Kernel.check env {} candidate)
      unless ← ofExceptKernelException (Kernel.isDefEq env {} candidate info.type) do
        unless ← IRStatement.castEquivalent candidate info.type do
          withOptions (fun opts => opts.setBool `pp.universes true) do
            throwErrorAt prop m!"statement mismatch for '{name}'\n  IR:   {candidate}\n  Lean: {info.type}"

elab "#check_statement " decl:ident " against " prop:term : command => do
  let info ← getConstInfo (← resolveGlobalConstNoOverload decl)
  IRStatement.checkReading info prop
