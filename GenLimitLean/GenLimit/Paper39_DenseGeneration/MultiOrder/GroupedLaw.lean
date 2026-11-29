import GenLimit.Paper39_DenseGeneration.Randomized.FiniteBooks
import GenLimit.Paper39_DenseGeneration.MultiOrder.PatientBlocks

/-! # Independent group priorities on finite histories -/

namespace GenLimit.DenseGeneration.MultiOrder

open Blocks Randomized MeasureTheory
open scoped Classical

abbrev GroupedSeed := PriorityLaw.Seed (Finset.card (α := ℕ))

def groupPriorities (ω : GroupedSeed) : Priorities := fun r G => (ω r G).perm

noncomputable def groupedSampledRule (O : OracleFamily) {k : ℕ} (orders : Fin (k+1) → Equiv.Perm ℕ)
    (ω : GroupedSeed) : Rule O := groupedRule O orders (groupPriorities ω)

variable (O : OracleFamily) {k : ℕ} (orders : Fin (k+1) → Equiv.Perm ℕ)

noncomputable def partAt (f : ℕ) (ban : Finset ℕ) :=
  let F := O.language f
  let A := F \ (ban : Set ℕ)
  let hA := (O.infinite' f).diff ban.finite_toSet
  let m := leastRank orders F A
  partition orders hA (groupedSizes_pos m (leastRank_pos orders F A)).1
    (groupedSizes_pos m (leastRank_pos orders F A)).2

private def extendParts (parts : Finset (Finset ℕ)) (p : (G : parts) → PriorityLaw.Draw G.val.card) : GroupedSeed :=
  fun _ G => if h : G ∈ parts then p ⟨G,h⟩ else default

private theorem restrict_eq (r f : ℕ) (ban : Finset ℕ) (ω : GroupedSeed) :
    let P := partAt O orders f ban
    groupedSampledRule O orders ω r f ban =
      groupedSampledRule O orders (extendParts P.parts (fun G => ω r G.val)) r f ban := by
  intro P
  apply makeRule_local O orders groupedSizes groupedSizes_pos false r f ban
  intro G hG
  change G ∈ P.parts at hG
  simp [groupPriorities,extendParts,hG]

theorem measurable_groupedRule : MeasurableRule (groupedSampledRule O orders) := by
  intro r f ban
  let P := partAt O orders f ban
  let val (p : (G : P.parts) → PriorityLaw.Draw G.val.card) : Blocks.Move :=
    let R := groupedSampledRule O orders (extendParts P.parts p) r f ban
    ⟨R.first,some R.groups⟩
  have hm : Measurable (fun ω : GroupedSeed => val (fun G : P.parts => ω r G.val)) :=
    (measurable_of_countable val).comp (measurable_pi_iff.mpr (fun G => (measurable_pi_apply G.val).comp (measurable_pi_apply r)))
  convert hm using 1
  funext ω
  rw [restrict_eq O orders r f ban ω]

noncomputable def groupedStrategy : Strategy GroupedSeed := blockStrategy _ (measurable_groupedRule O orders)

theorem grouped_locality (ω ω' : GroupedSeed) (r f : ℕ) (b : Finset ℕ) (h : ω r = ω' r) :
    groupedSampledRule O orders ω r f b = groupedSampledRule O orders ω' r f b := by
  apply makeRule_local O orders groupedSizes groupedSizes_pos false r f b
  intro G _
  exact congrArg (fun p : PriorityLaw.Row (Finset.card (α := ℕ)) => (p G).perm) h

theorem grouped_finite_books (a : ℕ → ℕ) (t : ℕ) :
    (Set.range (fun ω => run (groupedSampledRule O orders ω) a t)).Finite := by
  apply finite_books
  intro t old d
  let ban := sample a (t+1) ∪ old.used ∪ reserved old.blocks
  let P := partAt O orders d.focus ban
  let val (p : (G : P.parts) → PriorityLaw.Draw G.val.card) :=
    move (groupedSampledRule O orders (extendParts P.parts p)) a t old d
  apply (Set.finite_range val).subset
  rintro _ ⟨ω,rfl⟩
  refine ⟨fun G => ω old.blocks.length G.val,?_⟩
  have he := restrict_eq O orders old.blocks.length d.focus ban ω
  dsimp only at he
  simp only [val,move]
  cases reply old.blocks (a t) (sample a (t+1) ∪ old.used) <;> first | rfl |
    rw [show sample a (t+1) ∪ old.used ∪ reserved old.blocks = ban from rfl,← he]

end GenLimit.DenseGeneration.MultiOrder
