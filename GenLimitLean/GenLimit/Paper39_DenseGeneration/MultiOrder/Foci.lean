import GenLimit.Paper39_DenseGeneration.Blocks.Foci
import GenLimit.Paper39_DenseGeneration.MultiOrder.Incomplete

/-! # Relevant foci for paired and grouped blocks (Lemmas D.3 and E.3) -/

namespace GenLimit.DenseGeneration.MultiOrder

open Blocks
open scoped Classical

variable {O : OracleFamily} {k : ℕ}

def FocusCount (rule : Rule O) (a : ℕ → ℕ) (K : Language) (σ : Equiv.Perm ℕ) (T : ℕ) : Prop :=
  ∀ n (S : Finset ℕ), (∀ t ∈ S, T ≤ t ∧ ∃ x ∈ augmented rule a t, x ∈ headSet σ K n) →
    (S.image (fun t => (decision rule a t).focus)).card ≤ 2*Nat.log2 n+1

theorem multi_foci (orders : Fin (k+1) → Equiv.Perm ℕ) (sizes : ℕ → ℕ × ℕ)
    (hs : ∀ m, 0 < m → 0 < (sizes m).1 ∧ 0 < (sizes m).2) (π : Priorities) (paired : Bool)
    {a : ℕ → ℕ} {z : ℕ} (hp : Presents a (O.language z)) (hi : Function.Injective a) :
    let rule := makeRule O orders sizes hs π paired
    ∃ T, ∀ i, FocusCount rule a (O.language z) (orders i) T := by
  intro rule
  obtain ⟨T,hT⟩ := eventually_settled O a (tick rule a) hp (cofinal_creation rule a)
  refine ⟨T,?_⟩
  intro i n S hS
  let w (t : ℕ) := (sizes (rankAt orders rule a t)).1
  let D := orderedHeadData rule a (orders i) w 1 (fun t => (hs _ (leastRank_pos orders _ _)).1)
    (fun t ht => by rw [blockSet_makeRule orders sizes hs π paired a t ht]; exact finiteHead_padded orders (eligibleAt_infinite rule a t) _ _ i)
  simpa only [head_card (orders i) (O.infinite' z)] using
    distinct_focus_bound rule a hp hi hT D (headSet (orders i) (O.language z) n)
      (head_initial _ (O.infinite' z) n) S hS

theorem lemma_D_3 (O : OracleFamily) (orders : Fin (k+1) → Equiv.Perm ℕ)
    {a : ℕ → ℕ} {z : ℕ} (hp : Presents a (O.language z)) (hi : Function.Injective a) :
    ∃ T, ∀ i, FocusCount (variablePairedRule O orders) a (O.language z) (orders i) T :=
  multi_foci orders (fun m => (variableWidth m,2)) (fun m hm => ⟨variableWidth_pos m hm,Nat.zero_lt_two⟩)
    (fun _ _ => Equiv.refl _) true hp hi

theorem lemma_E_3 (O : OracleFamily) (orders : Fin (k+1) → Equiv.Perm ℕ) (π : Priorities)
    {a : ℕ → ℕ} {z : ℕ} (hp : Presents a (O.language z)) (hi : Function.Injective a) :
    ∃ T, ∀ i, FocusCount (groupedRule O orders π) a (O.language z) (orders i) T :=
  multi_foci orders groupedSizes groupedSizes_pos π false hp hi

end GenLimit.DenseGeneration.MultiOrder
