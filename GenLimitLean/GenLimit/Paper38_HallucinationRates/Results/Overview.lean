import GenLimit.Paper38_HallucinationRates.AllInfiniteLanguages
import GenLimit.Paper38_HallucinationRates.ZeroBreadth
import GenLimit.Paper38_HallucinationRates.Hierarchy
import GenLimit.Paper38_HallucinationRates.RateBreadthHierarchy
import GenLimit.Paper38_HallucinationRates.NonrepeatingHierarchy
import GenLimit.Paper38_HallucinationRates.NonrepeatingRateBreadthHierarchy

/-!
# Paper 38: main theorems

Panigrahi--Wei--Zhang, *Hallucination Rates in Language Generation*,
arXiv:2607.23361v1.

Theorems 1.1--1.7 are proved in full, for semantic deterministic generators
with injective exact inputs and fresh outputs. Theorems 1.1--1.5 permit output
repetitions; Theorems 1.6--1.7 require output nonrepetition. The
hierarchy and zero-breadth results use alternative existential witnesses;
the PaperMap records these changes. The time-density identity (Lemma 2.5)
is in `Rates.lean`. Both joint hierarchies cover every endpoint and have
independent rate and breadth obstructions.

The rate results cover arbitrary countably infinite universes. For breadth,
`order : α ≃ ℕ` records the paper's arbitrary fixed ambient ordering.
-/

namespace GenLimit.HallucinationRates.Results

/-- Theorem 1.1: a collection can have rate zero without admitting
finite-error generation. -/
theorem theorem_1_1 {α : Type*} [Countable α] [Infinite α] :
    ∃ C : Generic.LanguageClass α, (∀ K ∈ C, K.Infinite) ∧
      RateGeneratable C 0 ∧ ¬FiniteErrorGeneratable C :=
  GenLimit.HallucinationRates.theorem_1_1

/-- Theorem 1.2: every positive hallucination rate is a strict threshold. -/
theorem theorem_1_2 {α : Type*} [Countable α] [Infinite α]
    (β : ℝ) (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) :
    ∃ C : Generic.LanguageClass α, (∀ K ∈ C, K.Infinite) ∧
      RateGeneratable C β ∧ ∀ β' : ℝ, β' < β → ¬RateGeneratable C β' :=
  GenLimit.HallucinationRates.theorem_1_2 β hβ₀ hβ₁

/-- Theorem 1.3: all infinite languages resist every rate below one;
indeed each generator has an exact injective run with no correct output. -/
theorem theorem_1_3 {α : Type*} [Countable α] [Infinite α] :
    (∀ β : ℝ, β < 1 → ¬RateGeneratable {K : Set α | K.Infinite} β) ∧
      ∀ G : FreshGenerator α, ∃ K : Set α, K.Infinite ∧
        ∃ x, Enumeration x K ∧ ∀ n, prediction G x n ∉ K :=
  GenLimit.HallucinationRates.theorem_1_3_countable

/-- Theorem 1.4: finite-error generation is compatible with the impossibility
of any positive upper breadth, even without a hallucination-rate constraint. -/
theorem theorem_1_4 {α : Type*} (order : α ≃ ℕ) :
    ∃ C : Generic.LanguageClass α, (∀ K ∈ C, K.Infinite) ∧
      (∃ G, FiniteErrorGenerates G C ∧ UpperBreadthGeneratesInOrder order G C 0) ∧
      ∀ a : ℝ, 0 < a → ¬∃ G, UpperBreadthGeneratesInOrder order G C a :=
  GenLimit.HallucinationRates.theorem_1_4_in_order order

/-- Theorem 1.5: the optimal hallucination rate and breadth can be prescribed
independently. The breadth obstruction holds without any rate restriction. -/
theorem theorem_1_5 {α : Type*} (order : α ≃ ℕ)
    (β a : ℝ) (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) :
    ∃ C : Generic.LanguageClass α, (∀ K ∈ C, K.Infinite) ∧
      RateWithLowerBreadthGeneratableInOrder order C β a ∧
      (∀ β' : ℝ, β' < β → ¬RateGeneratable C β') ∧
      ∀ a' : ℝ, a < a' → ¬∃ G, UpperBreadthGeneratesInOrder order G C a' :=
  GenLimit.HallucinationRates.theorem_1_5 order β a hβ₀ hβ₁ ha₀ ha₁

/-- Theorem 1.6: every positive hallucination rate is a strict threshold
also when the generator may never repeat an output. -/
theorem theorem_1_6 {α : Type*} [Countable α] [Infinite α]
    (β : ℝ) (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) :
    ∃ C : Generic.LanguageClass α, (∀ K ∈ C, K.Infinite) ∧
      NonrepeatingRateGeneratable C β ∧
      ∀ β' : ℝ, β' < β → ¬NonrepeatingRateGeneratable C β' :=
  GenLimit.HallucinationRates.theorem_1_6 β hβ₀ hβ₁

/-- Theorem 1.7: every rate and breadth in the stated ranges are independent
sharp thresholds also when the generator may never repeat an output. -/
theorem theorem_1_7 {α : Type*} (order : α ≃ ℕ)
    (β a : ℝ) (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) :
    ∃ C : Generic.LanguageClass α, (∀ K ∈ C, K.Infinite) ∧
      NonrepeatingRateWithLowerBreadthGeneratableInOrder order C β a ∧
      (∀ β' : ℝ, β' < β → ¬NonrepeatingRateGeneratable C β') ∧
      ∀ a' : ℝ, a < a' → ¬∃ G, NoOutputRepetitions G ∧
        UpperBreadthGeneratesInOrder order G C a' :=
  GenLimit.HallucinationRates.theorem_1_7 order β a hβ₀ hβ₁ ha₀ ha₁

end GenLimit.HallucinationRates.Results
