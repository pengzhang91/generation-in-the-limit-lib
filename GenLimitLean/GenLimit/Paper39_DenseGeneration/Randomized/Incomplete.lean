import GenLimit.Paper39_DenseGeneration.Randomized.PatientBlocks
import GenLimit.Paper39_DenseGeneration.MultiOrder.Incomplete

/-!
# Counting incomplete single-order reservations

Lemmas 4.11 and C.2 count realized blocks meeting a target prefix either
through a reserved point or their trigger. The logarithmic bound uses the
fixed size in Section 4, and the minimum width one in Appendix C.
-/

namespace GenLimit.DenseGeneration.Randomized

open Blocks MultiOrder
open scoped Classical

variable {O : OracleFamily}

/-- The cutoff is the first `n` points of the target in its natural order. -/
def BlockLoss (rule : Rule O) (a : ℕ → ℕ) (K : Language) (m : ℕ) : Prop :=
  ∃ T, ∀ (n : ℕ) (S : Finset ℕ),
    (∀ t ∈ S, T ≤ t ∧ ¬ blockSet rule a t ⊆ headSet (Equiv.refl ℕ) K n ∧
      ∃ x ∈ augmented rule a t, x ∈ headSet (Equiv.refl ℕ) K n) →
    S.card ≤ Nat.log2 (n/m) + 1

noncomputable def singleHeadData (O : OracleFamily) (width : Language → Finset ℕ → ℕ)
    (hw : ∀ F b, 0 < width F b) (π : (r f : ℕ) → (b : Finset ℕ) → Equiv.Perm (Fin (width (O.language f) b)))
    (m : ℕ) (hmin : ∀ F b, m ≤ width F b) (a : ℕ → ℕ) :
    HeadData (singleRule O width hw π) a (Equiv.refl ℕ).symm m := by
  let rule := singleRule O width hw π
  let w (c : ℕ) := width (O.language (decision rule a c).focus) (bannedAt rule a c)
  let σ := Equiv.refl ℕ
  have hshape (c : ℕ) (hc : tick rule a c = true) :
      blockSet rule a c = headSet σ (eligibleAt rule a c) (w c) := by
    ext x
    exact (single_block_spec O width hw π a c hc x).trans
      ((head_mem_iff σ (eligibleAt_infinite rule a c) (w c) x).symm)
  exact {
    head := blockSet rule a
    subset_block := fun _ => Finset.Subset.rfl
    min_size := fun c hc => by rw [hshape c hc, head_card _ (eligibleAt_infinite rule a c)]; exact hmin _ _
    before := fun c x hxe hxb y hy => by
      have hc : tick rule a c = true := by
        by_contra! hn
        have he : (play rule a c).newBlock = none := by simpa [tick] using hn
        simp [blockSet,he] at hy
      rw [hshape c hc] at hxb hy
      exact head_before σ (eligibleAt_infinite rule a c) hxe hxb hy }

theorem single_loss (O : OracleFamily) (width : Language → Finset ℕ → ℕ)
    (hw : ∀ F b, 0 < width F b) (π : (r f : ℕ) → (b : Finset ℕ) → Equiv.Perm (Fin (width (O.language f) b)))
    (m : ℕ) (hm : 0 < m) (hmin : ∀ F b, m ≤ width F b) {a : ℕ → ℕ} {z : ℕ}
    (hp : Presents a (O.language z)) (hi : Function.Injective a) :
    BlockLoss (singleRule O width hw π) a (O.language z) m := by
  let rule := singleRule O width hw π
  let σ := Equiv.refl ℕ
  let D := singleHeadData O width hw π m hmin a
  obtain ⟨T,hT⟩ := eventually_settled O a (tick rule a) hp (cofinal_creation rule a)
  refine ⟨T,fun n S hS => ?_⟩
  simpa only [head_card σ (O.infinite' z)] using incomplete_bound rule a hp hi hT D hm
    (headSet σ (O.language z) n) (head_initial σ (O.infinite' z) n) S hS

theorem lemma_4_11 (O : OracleFamily) (m : ℕ) (hm : 0 < m) (π : ℕ → Equiv.Perm (Fin m))
    {a : ℕ → ℕ} {z : ℕ} (hp : Presents a (O.language z)) (hi : Function.Injective a) :
    BlockLoss (fixedRule O m hm π) a (O.language z) m :=
  single_loss O (fun _ _ => m) (fun _ _ => hm) (fun r _ _ => π r) m hm (fun _ _ => le_rfl) hp hi

theorem lemma_C_2 (O : OracleFamily) (π : (r m : ℕ) → Equiv.Perm (Fin m))
    {a : ℕ → ℕ} {z : ℕ} (hp : Presents a (O.language z)) (hi : Function.Injective a) :
    BlockLoss (variableRule O π) a (O.language z) 1 :=
  single_loss O variableSize variableSize_pos (fun r _ _ => π r _) 1 Nat.zero_lt_one variableSize_pos hp hi

end GenLimit.DenseGeneration.Randomized
