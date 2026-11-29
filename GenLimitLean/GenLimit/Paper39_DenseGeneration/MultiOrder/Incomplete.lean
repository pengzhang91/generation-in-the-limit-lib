import GenLimit.Paper39_DenseGeneration.Blocks.Incomplete
import GenLimit.Paper39_DenseGeneration.MultiOrder.PatientBlocks

/-!
# Incomplete-head bounds for paired and grouped blocks

The numeric rank is measured in the chosen ambient order. The finite cut
is exactly the first `n` points of the target in that order, including for
sparse targets. The settling time works for all orders and all prefixes.
-/

namespace GenLimit.DenseGeneration.MultiOrder

open Blocks
open scoped Classical

variable {k : ℕ} {O : OracleFamily}

def InitialCut (σ : Equiv.Perm ℕ) (K : Language) (cut : Finset ℕ) : Prop :=
  ∀ x ∈ K, ∀ y ∈ cut, σ.symm x ≤ σ.symm y → x ∈ cut

theorem head_initial (σ : Equiv.Perm ℕ) {K : Language} (hK : K.Infinite) (n : ℕ) :
    InitialCut σ K (headSet σ K n) := by
  intro x hx y hy hle
  by_contra hn
  exact hle.not_gt (head_before σ hK hx hn hy)

/-- Uniform finite-family form of the paper's count. The range of creation
times is unbounded; the inequality holds for every finite selection. -/
def LossAt (rule : Rule O) (a : ℕ → ℕ) (K : Language) (σ : Equiv.Perm ℕ)
    (width : ℕ → ℕ) (m T : ℕ) : Prop :=
  ∀ (n : ℕ) (S : Finset ℕ),
    (∀ t ∈ S, T ≤ t ∧ ¬ CompleteHead σ (blockSet rule a t) (width t) (headSet σ K n) ∧
      ∃ x ∈ augmented rule a t, x ∈ headSet σ K n) →
    S.card ≤ Nat.log2 (n/m)+1

noncomputable def orderedHeadData (rule : Rule O) (a : ℕ → ℕ) (σ : Equiv.Perm ℕ)
    (width : ℕ → ℕ) (m : ℕ) (hw : ∀ c, m ≤ width c)
    (hshape : ∀ c, tick rule a c = true → finiteHead σ (blockSet rule a c) (width c) =
      headSet σ (eligibleAt rule a c) (width c)) : HeadData rule a σ.symm m := by
  let H (t : ℕ) := finiteHead σ (blockSet rule a t) (width t)
  have hsub (t : ℕ) : H t ⊆ blockSet rule a t := Finset.filter_subset _ _
  exact {
    head := H
    subset_block := hsub
    min_size := fun t ht => by
      dsimp only [H]
      rw [hshape t ht, head_card _ (eligibleAt_infinite rule a t)]
      exact hw t
    before := fun t x hxe hxb y hy => by
      have ht : tick rule a t = true := by
        by_contra! hn
        have he : (play rule a t).newBlock = none := by simpa [tick] using hn
        have := hsub t hy
        simp [blockSet,he] at this
      have he : H t = headSet σ (eligibleAt rule a t) (width t) := hshape t ht
      exact head_before σ (eligibleAt_infinite rule a t) hxe
        (fun hx => hxb (hsub t (he.symm ▸ hx))) (he ▸ hy) }

theorem loss_of_heads (rule : Rule O) (a : ℕ → ℕ) {z T : ℕ} (hp : Presents a (O.language z))
    (hi : Function.Injective a) (σ : Equiv.Perm ℕ) (width : ℕ → ℕ) (m : ℕ) (hm : 0 < m)
    (hw : ∀ c, m ≤ width c)
    (hshape : ∀ c, tick rule a c = true → finiteHead σ (blockSet rule a c) (width c) =
      headSet σ (eligibleAt rule a c) (width c))
    (hsettled : ∀ t ≥ T, z < (control O.language a (tick rule a) t).scope ∧ RecursiveCritical O.language a t z) :
    LossAt rule a (O.language z) σ width m T := by
  let D := orderedHeadData rule a σ width m hw hshape
  intro n S hS
  simpa only [head_card σ (O.infinite' z)] using
    incomplete_bound rule a hp hi hsettled D hm (headSet σ (O.language z) n)
      (head_initial σ (O.infinite' z) n) S hS

noncomputable def rankAt (orders : Fin (k+1) → Equiv.Perm ℕ) (rule : Rule O) (a : ℕ → ℕ) (c : ℕ) :=
  leastRank orders (O.language (decision rule a c).focus) (eligibleAt rule a c)

theorem multi_loss (orders : Fin (k+1) → Equiv.Perm ℕ) (sizes : ℕ → ℕ × ℕ)
    (hsizes : ∀ m, 0 < m → 0 < (sizes m).1 ∧ 0 < (sizes m).2) (π : Priorities) (paired : Bool)
    (m : ℕ) (hm : 0 < m) (hw : ∀ r, 0 < r → m ≤ (sizes r).1) {a : ℕ → ℕ} {z : ℕ}
    (hp : Presents a (O.language z)) (hi : Function.Injective a) :
    let rule := makeRule O orders sizes hsizes π paired
    ∃ T, ∀ i, LossAt rule a (O.language z) (orders i) (fun c => (sizes (rankAt orders rule a c)).1) m T := by
  intro rule
  obtain ⟨T,hT⟩ := eventually_settled O a (tick rule a) hp (cofinal_creation rule a)
  refine ⟨T,fun i => loss_of_heads rule a hp hi (orders i) _ m hm
    (fun c => hw _ (leastRank_pos orders _ _)) (fun c hc => ?_) hT⟩
  rw [blockSet_makeRule orders sizes hsizes π paired a c hc]
  exact finiteHead_padded orders (eligibleAt_infinite rule a c) _ _ i

/-- Lemma 5.7 for the fixed paired machine, simultaneously in its orders. -/
theorem lemma_5_7 (O : OracleFamily) (orders : Fin (k+1) → Equiv.Perm ℕ) (m : ℕ) (hm : 0 < m)
    {a : ℕ → ℕ} {z : ℕ} (hp : Presents a (O.language z)) (hi : Function.Injective a) :
    ∃ T, ∀ i, LossAt (fixedPairedRule O orders m hm) a (O.language z) (orders i) (fun _ => m) m T :=
  multi_loss orders (fun _ => (m,2)) (fun _ _ => ⟨hm,Nat.zero_lt_two⟩) (fun _ _ => Equiv.refl _) true m hm (fun _ _ => le_rfl) hp hi

/-- Lemma D.2, with the actual varying width at each creation. -/
theorem lemma_D_2 (O : OracleFamily) (orders : Fin (k+1) → Equiv.Perm ℕ)
    {a : ℕ → ℕ} {z : ℕ} (hp : Presents a (O.language z)) (hi : Function.Injective a) :
    let rule := variablePairedRule O orders
    ∃ T, ∀ i, LossAt rule a (O.language z) (orders i)
      (fun c => variableWidth (rankAt orders rule a c)) 1 T :=
  multi_loss orders (fun r => (variableWidth r,2)) (fun r hr => ⟨variableWidth_pos r hr,Nat.zero_lt_two⟩) (fun _ _ => Equiv.refl _) true 1 (by decide) variableWidth_pos hp hi

/-- Lemma E.2 for arbitrary realizations of all group priorities. -/
theorem lemma_E_2 (O : OracleFamily) (orders : Fin (k+1) → Equiv.Perm ℕ) (π : Priorities)
    {a : ℕ → ℕ} {z : ℕ} (hp : Presents a (O.language z)) (hi : Function.Injective a) :
    let rule := groupedRule O orders π
    ∃ T, ∀ i, LossAt rule a (O.language z) (orders i)
      (fun c => (groupedSizes (rankAt orders rule a c)).1) 1 T :=
  multi_loss orders groupedSizes groupedSizes_pos π false 1 (by decide)
    (fun _ hr => Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hr) _)) hp hi

end GenLimit.DenseGeneration.MultiOrder
