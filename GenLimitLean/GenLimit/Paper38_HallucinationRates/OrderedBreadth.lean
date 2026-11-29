import GenLimit.Paper38_HallucinationRates.Renaming

/-! # Lower breadth and simultaneous guarantees in a fixed ambient order -/

namespace GenLimit.HallucinationRates

open GenLimit.Generic GenLimit.Support

noncomputable def lowerBreadthInOrder (order : α ≃ ℕ) (G : FreshGenerator α)
    (K : Set α) (hK : K.Infinite) (x : Stream α) : ℝ :=
  lowerBreadth (renameFreshGenerator order G) (renameLanguage order K)
    (hK.image order.injective.injOn) (renameStream order x)

def LowerBreadthGeneratesInOrder (order : α ≃ ℕ) (G : FreshGenerator α)
    (C : LanguageClass α) (a : ℝ) : Prop :=
  ∀ K ∈ C, ∀ hK : K.Infinite, ∀ x, Enumeration x K → a ≤ lowerBreadthInOrder order G K hK x

def RateWithLowerBreadthGeneratableInOrder (order : α ≃ ℕ) (C : LanguageClass α) (β a : ℝ) : Prop :=
  ∃ G, RateGenerates G C β ∧ LowerBreadthGeneratesInOrder order G C a

def RateWithUpperBreadthGeneratableInOrder (order : α ≃ ℕ) (C : LanguageClass α) (β a : ℝ) : Prop :=
  ∃ G, RateGenerates G C β ∧ UpperBreadthGeneratesInOrder order G C a

@[simp] theorem outputSet_rename_mem (e : α ≃ β) (G : FreshGenerator α) (x : Stream α) (w : α) :
    e w ∈ outputSet (renameFreshGenerator e G) (renameStream e x) ↔ w ∈ outputSet G x := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, e.injective (by simpa only [prediction_rename] using hn)⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, by simp only [prediction_rename, hn]⟩

end GenLimit.HallucinationRates
