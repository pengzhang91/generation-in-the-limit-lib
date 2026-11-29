import GenLimit.Paper38_HallucinationRates.BreadthBudgets

/-! # Finite labeled blocks with one target token per optional bin -/

namespace GenLimit.HallucinationRates

open GenLimit.Generic GenLimit.Support
open scoped Classical

def stageBoundary (i : ℕ) : ℕ := FiniteBlocks.offset (fun j => j + 1) i
def labelLimit (i : ℕ) : ℕ := 2 * stageBoundary i + 1
def binSize (i : ℕ) : ℕ := 2 * (stageBoundary i + (i + 1)) + 1

theorem labelLimit_pos (i : ℕ) : 0 < labelLimit i := by simp [labelLimit]
theorem binSize_pos (i : ℕ) : 0 < binSize i := by simp [binSize]

def tokenLimit (P : BlockBudget) (i : ℕ) : ℕ :=
  P.safeSize i + (P.errors i - 1) * binSize i

def ValidBinnedWord (P : BlockBudget) (w : BlockWord) : Prop :=
  w.2.1 < labelLimit w.1 ∧ w.2.2 < tokenLimit P w.1

structure BinnedData (P : BlockBudget) where
  label : ℕ → ℕ
  label_lt : ∀ i, label i < labelLimit i
  choice : ℕ → ℕ → ℕ
  choice_lt : ∀ i j, j < P.errors i - 1 → choice i j < binSize i

def BinnedData.optionalToken {P : BlockBudget} (D : BinnedData P) (i j : ℕ) : ℕ :=
  P.safeSize i + j * binSize i + D.choice i j

theorem BinnedData.optionalToken_ge {P : BlockBudget} (D : BinnedData P) (i j : ℕ) :
    P.safeSize i ≤ D.optionalToken i j := by dsimp [optionalToken]; omega

theorem BinnedData.optionalToken_bin {P : BlockBudget} (D : BinnedData P)
    (i j : ℕ) (hj : j < P.errors i - 1) :
    (D.optionalToken i j - P.safeSize i) / binSize i = j := by
  simp only [optionalToken, Nat.add_assoc, Nat.add_sub_cancel_left]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (binSize_pos i),
    Nat.div_eq_of_lt (D.choice_lt i j hj), Nat.zero_add]

theorem BinnedData.optionalToken_lt {P : BlockBudget} (D : BinnedData P)
    (i j : ℕ) (hj : j < P.errors i - 1) : D.optionalToken i j < tokenLimit P i := by
  have hc := D.choice_lt i j hj
  have hm := Nat.mul_le_mul_right (binSize i) (Nat.succ_le_of_lt hj)
  dsimp [optionalToken, tokenLimit]
  nlinarith

noncomputable def BinnedData.toBlockData {P : BlockBudget} (D : BinnedData P) : BlockData P where
  label := D.label
  tokens := fun i => Finset.range (P.safeSize i) ∪
    (Finset.range (P.errors i - 1)).image (D.optionalToken i)
  card_tokens := by
    intro i
    have hd : Disjoint (Finset.range (P.safeSize i))
        ((Finset.range (P.errors i - 1)).image (D.optionalToken i)) := by
      rw [Finset.disjoint_left]
      intro k hk hk'
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hk'
      have := D.optionalToken_ge i j
      have := Finset.mem_range.mp hk
      omega
    rw [Finset.card_union_of_disjoint hd, Finset.card_image_iff.mpr]
    · simp only [Finset.card_range]
      have := P.safeSize_add_errors i
      have := P.positive i
      omega
    · intro a ha b hb hab
      have heq := congrArg (fun k => (k - P.safeSize i) / binSize i) hab
      simpa only [D.optionalToken_bin i a (Finset.mem_range.mp ha),
        D.optionalToken_bin i b (Finset.mem_range.mp hb)] using heq
  safe_subset := fun _ => Finset.subset_union_left

theorem BinnedData.mem_tokens {P : BlockBudget} (D : BinnedData P) (i k : ℕ) :
    k ∈ D.toBlockData.tokens i ↔ k < P.safeSize i ∨
      ∃ j < P.errors i - 1, D.optionalToken i j = k := by
  simp [toBlockData]

theorem BinnedData.language_valid {P : BlockBudget} (D : BinnedData P)
    {w : BlockWord} (hw : w ∈ D.toBlockData.language) : ValidBinnedWord P w := by
  refine ⟨?_, ?_⟩
  · simpa only [hw.1] using D.label_lt w.1
  · rcases (D.mem_tokens w.1 w.2.2).mp hw.2 with hk | ⟨j, hj, heq⟩
    · exact hk.trans_le (Nat.le_add_right _ _)
    · rw [← heq]
      exact D.optionalToken_lt _ _ hj

def binnedClass (P : BlockBudget) : LanguageClass BlockWord :=
  Set.range (fun D : BinnedData P => D.toBlockData.language)

theorem binnedClass_subset (P : BlockBudget) : binnedClass P ⊆ blockClass P := by
  rintro K ⟨D, rfl⟩
  exact ⟨D.toBlockData, rfl⟩

theorem binnedClass_infinite (P : BlockBudget) {K : Set BlockWord} (hK : K ∈ binnedClass P) :
    K.Infinite := blockClass_infinite P (binnedClass_subset P hK)

theorem binnedClass_rate_generates (β : ℝ) (hβ : 0 ≤ β) :
    RateGenerates (blockGenerator (breadthBudget β)) (binnedClass (breadthBudget β)) β :=
  fun K hK x hx => breadthBudget_generates β hβ K (binnedClass_subset _ hK) x hx

end GenLimit.HallucinationRates
