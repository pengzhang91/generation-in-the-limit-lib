import GenLimit.Core.NaturalDensity
import GenLimit.Support.Asymptotics.SparseSquares

/-!
# Points of square rank have density zero

Let `K ⊆ ℕ` be infinite, ordered increasingly. If every point of `F` is the
element of rank `j * j` of `K` for some `j`, then `F` has upper density `0`
in `K` (`upperDensity_squarePositions_eq_zero`): among the first `n` elements
of `K` at most `√n + 1` have square rank.

Paper-independent; first used for P48 (Debmalya Panigrahi, Fan Wei and Ian
Zhang, Appendix D), where the padding strings of the active adversary are
taken at square ranks of the target.
-/

namespace GenLimit.Support

/-- Points of square rank in an infinite `K ⊆ ℕ` have upper density `0` in
`K`. -/
theorem upperDensity_squarePositions_eq_zero {K : Set ℕ} (hK : K.Infinite) (F : Set ℕ)
    (hF : ∀ v ∈ F, ∃ j, Nat.nth (· ∈ K) (j * j) = v) :
    (KleinbergWei.OrderedLanguage.increasing K hK).upperDensity F = 0 := by
  classical
  let Kord := KleinbergWei.OrderedLanguage.increasing K hK
  have hbound : ∀ n, Kord.prefixRatio F n ≤ ((Nat.sqrt n : ℝ) + 1) / n := by
    intro n
    by_cases hn : n = 0
    · simp [hn]
    rw [KleinbergWei.OrderedLanguage.prefixRatio, if_neg hn]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    have hc : Kord.prefixCount F n ≤ Nat.count SparseSquares.IsSquare n := by
      rw [Nat.count_eq_card_filter_range]
      unfold KleinbergWei.OrderedLanguage.prefixCount
      apply Finset.card_le_card
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
      refine ⟨hi.1, ?_⟩
      obtain ⟨j, hj⟩ := hF _ hi.2
      exact ⟨j, Nat.nth_injective hK hj⟩
    have hc' := hc.trans (SparseSquares.count_isSquare_le_sqrt_add_one n)
    exact_mod_cast hc'
  have ht : Filter.Tendsto (fun n : ℕ => ((Nat.sqrt n : ℝ) + 1) / n) Filter.atTop (nhds 0) := by
    have h₂ : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / n) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa [add_div] using SparseSquares.natSqrt_div_self_tendsto_zero.add h₂
  exact (squeeze_zero (Kord.prefixRatio_nonneg F) hbound ht).limsup_eq

end GenLimit.Support
