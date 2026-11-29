import GenLimit.Paper39_DenseGeneration.Blocks.Causality
import GenLimit.Paper39_DenseGeneration.Randomized.PatientBlocks
import GenLimit.Paper39_DenseGeneration.Randomized.PriorityLaw
import Mathlib.Tactic.DeriveEncodable

/-! # The random block process on finite histories

A fixed discrete book determines the next focus and whether a new permutation
is read. Countable case splitting on the book proves measurability through the
recursion, including when the block width depends on its past.
-/

namespace GenLimit.DenseGeneration.Randomized

open Blocks MeasureTheory
open scoped Classical

deriving instance Encodable for GenLimit.PatientMachine.MoveKind, GenLimit.PatientMachine.State, Book, Blocks.Move

instance : MeasurableSpace Book := ⊤
instance : MeasurableSingletonClass Book := ⟨fun _ => trivial⟩
instance : MeasurableSpace Blocks.Move := ⊤
instance : MeasurableSingletonClass Blocks.Move := ⟨fun _ => trivial⟩

variable {Ω : Type*} [MeasurableSpace Ω] {O : OracleFamily}

/-- Measurability of one creation for a fixed discrete pre-creation history. -/
def MeasurableRule (rules : Ω → Rule O) : Prop :=
  ∀ r f b, Measurable (fun ω => (⟨(rules ω r f b).first,some (rules ω r f b).groups⟩ : Blocks.Move))

theorem measurable_move (rules : Ω → Rule O) (h : MeasurableRule rules) (a : ℕ → ℕ) (t : ℕ)
    (book : Book) (d : PatientMachine.Decision) : Measurable (fun ω => move (rules ω) a t book d) := by
  simp only [move]
  cases reply book.blocks (a t) (sample a (t+1) ∪ book.used) with
  | some y => exact measurable_const
  | none => exact h _ _ _

theorem measurable_run (rules : Ω → Rule O) (h : MeasurableRule rules) (a : ℕ → ℕ) (t : ℕ) :
    Measurable (fun ω => run (rules ω) a t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    let d (b : Book) := PatientMachine.decide O.language a t b.scopeState
    let step (p : Ω × Book) := commit p.2 (d p.2) (move (rules p.1) a t p.2 (d p.2))
    have hs : Measurable step := measurable_from_prod_countable_left (fun b =>
      (measurable_of_countable (commit b (d b))).comp (measurable_move rules h a t b (d b)))
    exact hs.comp (measurable_id.prodMk ih)

theorem measurable_play (rules : Ω → Rule O) (h : MeasurableRule rules) (a : ℕ → ℕ) (t : ℕ) :
    Measurable (fun ω => play (rules ω) a t) := by
  let step (p : Ω × Book) := move (rules p.1) a t p.2 (PatientMachine.decide O.language a t p.2.scopeState)
  have hs : Measurable step := measurable_from_prod_countable_left
    (fun b => measurable_move rules h a t b (PatientMachine.decide O.language a t b.scopeState))
  exact hs.comp (measurable_id.prodMk (measurable_run rules h a t))

theorem measurable_output (rules : Ω → Rule O) (h : MeasurableRule rules) (a : ℕ → ℕ) (t : ℕ) :
    Measurable (fun ω => output (rules ω) a t) :=
  (measurable_of_countable Blocks.Move.output).comp (measurable_play rules h a t)

noncomputable def blockStrategy (rules : Ω → Rule O) (h : MeasurableRule rules) : Strategy Ω where
  play t hist ω := historyOperator (rules ω) t hist
  measurable_play t hist := by
    cases t with
    | zero => exact measurable_const
    | succ t => exact measurable_output rules h _ t

theorem blockStrategy_output (rules : Ω → Rule O) (h : MeasurableRule rules) (a : ℕ → ℕ) (t : ℕ) (ω : Ω) :
    (blockStrategy rules h).output a t ω = output (rules ω) a t := historyOutput_eq _ _ _

/-- One product space samples every possible positive width at every creation. -/
abbrev SingleSeed := PriorityLaw.Seed id

noncomputable def singleSampledRule (O : OracleFamily) (width : Language → Finset ℕ → ℕ)
    (hw : ∀ F b, 0 < width F b) (ω : SingleSeed) : Rule O :=
  singleRule O width hw (fun r f b => (ω r (width (O.language f) b)).perm)

theorem measurable_singleRule (O : OracleFamily) (width : Language → Finset ℕ → ℕ)
    (hw : ∀ F b, 0 < width F b) : MeasurableRule (singleSampledRule O width hw) := by
  intro r f b
  let key := width (O.language f) b
  let mk (p : PriorityLaw.Draw key) : Blocks.Move :=
    let R := singleRule O width hw (fun _ f' b' => if he : width (O.language f') b' = key
      then he.symm ▸ p.perm else Equiv.refl _) r f b
    ⟨R.first,some R.groups⟩
  have h : Measurable (fun ω : SingleSeed => mk (ω r key)) :=
    (measurable_of_countable mk).comp ((measurable_pi_apply key).comp (measurable_pi_apply r))
  convert h using 1
  funext ω
  simp [mk,singleSampledRule,singleRule,key]

noncomputable def singleStrategy (O : OracleFamily) (width : Language → Finset ℕ → ℕ)
    (hw : ∀ F b, 0 < width F b) : Strategy SingleSeed :=
  blockStrategy _ (measurable_singleRule O width hw)

end GenLimit.DenseGeneration.Randomized
