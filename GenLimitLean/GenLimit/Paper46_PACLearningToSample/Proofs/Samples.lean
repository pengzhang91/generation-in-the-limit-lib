import GenLimit.Paper46_PACLearningToSample.Proofs.Uniform

/-!
# P46 proofs: i.i.d. samples (blueprint SA1–SA7)

Subadditivity of total variation over i.i.d. samples, Claim 3.3,
Lemmas 6.13 and 6.14, and Remark 1 without conditioning.
-/

namespace GenLimit.PACLearningToSample.Proofs

open GenLimit.DiscreteIID GenLimit.PACLearningToSample
open scoped ENNReal NNReal

noncomputable section

universe u

variable {α : Type u}

/-- SA1 (`tvDist_samples_le`). -/
theorem tvDist_samples_le' (p q : PMF α) (N : ℕ) :
    tvDist (samples p N) (samples q N) ≤ N * tvDist p q := by
  sorry

/-- SA2 (`claim_3_3`). -/
theorem claim_3_3' [DecidableEq α] [Inhabited α] (L g : Finset α) (hg : g.Nonempty) (D : PMF α)
    (η β : ℝ) (hD : tvDist D (uniformOn g) ≤ η) (hβ : ((L ∩ g).card : ℝ) ≤ β * g.card)
    (N : ℕ) : 1 - N * β - N * η ≤ probability (samples D N) {S | ∀ x ∈ S, x ∉ L} := by
  sorry

/-- SA3: all `N` draws land in a set of probability at most `1 − ε`. -/
theorem probability_all_mem_le_exp (p : PMF α) (A : Set α) (ε : ℝ)
    (h : probability p A ≤ 1 - ε) (N : ℕ) :
    probability (samples p N) {S | ∀ x ∈ S, x ∈ A} ≤ Real.exp (-(ε * N)) := by
  sorry

/-- SA4 (`lemma_6_13`). -/
theorem lemma_6_13' [Fintype α] [Inhabited α] (C : Set (Concept α)) (L : Finset α)
    (hL : L.Nonempty) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (N : ℕ)
    (hN : (1 / ε) * Real.log (C.ncard / δ) ≤ N) :
    probability (samples (uniformOn L) N)
      {S | ∃ f ∈ C, (∀ x ∈ S, f x = true) ∧
        probability (uniformOn L) {x | f x = true} < 1 - ε} ≤ δ := by
  sorry

/-- SA5 (`lemma_6_14`). -/
theorem lemma_6_14' [Fintype α] [Inhabited α] (C : Set (Concept α)) (g : Finset α)
    (hg : g.Nonempty) (D : PMF α) (c δ : ℝ) (hc : 0 < c) (hδ : 0 < δ) (N : ℕ)
    (hN : (1 / c) * Real.log (2 * C.ncard / δ) ≤ N) (hD : tvDist D (uniformOn g) ≤ δ / (2 * N)) :
    probability (samples D N)
      {S | ∃ f ∈ C, (∀ x ∈ S, f x = false) ∧
        c * mass g < mass (g.filter fun x => f x = true)} ≤ δ := by
  sorry

/-- SA6: the expected number of copies of `y` in `n` draws is `n · p(y)`. -/
theorem tsum_samples_count [DecidableEq α] (p : PMF α) (n : ℕ) (y : α) :
    ∑' xs, samples p n xs * (xs.count y : ℝ≥0∞) = n * p y := by
  sorry

/-- The empirical distribution of a nonempty sample (the same function as
`Results.empirical`, which is stated after this file). -/
def empiricalLaw [Inhabited α] : List α → PMF α
  | [] => PMF.pure default
  | x :: xs => PMF.ofMultiset ((x :: xs : List α) : Multiset α) (by simp)

/-- SA7 (`remark_1_unconditional`). -/
theorem remark_1_unconditional' [Inhabited α] (p : PMF α) (N : ℕ) :
    (samples p (N + 1)).bind empiricalLaw = p := by
  sorry

end

end GenLimit.PACLearningToSample.Proofs
