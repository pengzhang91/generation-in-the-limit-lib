import GenLimit.Paper38_HallucinationRates.Definitions

/-! # The time-density identity in Lemma 2.5 -/

namespace GenLimit.HallucinationRates

open Filter GenLimit.Generic GenLimit.KleinbergWei

theorem correct_lowerDensity_eq {α : Type*} (G : FreshGenerator α)
    (K : Generic.Language α) (x : Stream α) :
    timeOrder.lowerDensity (correctTimes G K x) = 1 - hallucinationRate G K x := by
  simpa [timeOrder, wrongTimes, hallucinationRate, Set.diff_eq] using
    timeOrder.lowerDensity_diff (wrongTimes G K x)

/-- Lemma 2.5, first for an individual run. -/
theorem lemma_2_5_run {α : Type*} (G : FreshGenerator α)
    (K : Generic.Language α) (x : Stream α) (β : ℝ) :
    hallucinationRate G K x ≤ β ↔
      1 - β ≤ timeOrder.lowerDensity (correctTimes G K x) := by
  rw [correct_lowerDensity_eq]
  constructor <;> intro h <;> linarith

/-- Lemma 2.5 with the generator and adversary quantifiers of Definition 2.4. -/
theorem lemma_2_5 {α : Type*} (G : FreshGenerator α)
    (C : LanguageClass α) (β : ℝ) :
    RateGenerates G C β ↔
      ∀ K ∈ C, ∀ x, Enumeration x K →
        1 - β ≤ timeOrder.lowerDensity (correctTimes G K x) := by
  simp only [RateGenerates, lemma_2_5_run]

theorem hallucinationRate_nonneg {α : Type*} (G : FreshGenerator α)
    (K : Generic.Language α) (x : Stream α) : 0 ≤ hallucinationRate G K x :=
  timeOrder.upperDensity_nonneg _

theorem hallucinationRate_le_one {α : Type*} (G : FreshGenerator α)
    (K : Generic.Language α) (x : Stream α) : hallucinationRate G K x ≤ 1 :=
  timeOrder.upperDensity_le_one _

theorem hallucinationRate_eq_one_of_always_wrong {α : Type*}
    (G : FreshGenerator α) (K : Generic.Language α) (x : Stream α)
    (h : ∀ n, prediction G x n ∉ K) : hallucinationRate G K x = 1 := by
  have hw : wrongTimes G K x = timeOrder.carrier := by
    ext n
    simp [wrongTimes, correctTimes, timeOrder, h]
  simp only [hallucinationRate, hw, OrderedLanguage.upperDensity_carrier]

/-- The ordinary finite-error guarantee implies rate zero, so the separation
in Theorem 1.1 is strict in the expected direction. -/
theorem FiniteErrorGenerates.rate_zero {α : Type*} {G : FreshGenerator α}
    {C : LanguageClass α} (hG : FiniteErrorGenerates G C) : RateGenerates G C 0 := by
  intro K hK x hx
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hG K hK x hx)
  have hfinite : (wrongTimes G K x).Finite := by
    apply (Set.finite_Iio T).subset
    intro n hn
    by_contra hlt
    exact hn (hT n (by simpa using hlt))
  exact (timeOrder.upperDensity_eq_zero_of_finite hfinite).le

end GenLimit.HallucinationRates
