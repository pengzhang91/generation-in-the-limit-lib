import GenLimit.Support.FiniteFiberOrder
import GenLimit.Support.Asymptotics.RelativeDensity

/-! # Increasing embeddings preserve relative ordered density -/

namespace GenLimit.Support.IncreasingImage

open GenLimit.KleinbergWei
open scoped Classical

theorem prefixRatio_eq {f : ℕ → ℕ} (hf : StrictMono f) (K : Set ℕ) (hK : K.Infinite)
    (A : Set ℕ) (n : ℕ) :
    (OrderedLanguage.increasing (f '' K) (hK.image hf.injective.injOn)).prefixRatio A n =
      (OrderedLanguage.increasing K hK).prefixRatio (f ⁻¹' A) n := by
  simp only [OrderedLanguage.prefixRatio, OrderedLanguage.prefixCount,
    OrderedLanguage.increasing, FiniteFiberOrder.nth_image_eq hf K hK, Set.mem_preimage]

theorem lowerDensity_eq {f : ℕ → ℕ} (hf : StrictMono f) (K : Set ℕ) (hK : K.Infinite)
    (A : Set ℕ) :
    (OrderedLanguage.increasing (f '' K) (hK.image hf.injective.injOn)).lowerDensity A =
      (OrderedLanguage.increasing K hK).lowerDensity (f ⁻¹' A) := by
  unfold OrderedLanguage.lowerDensity
  congr 1
  funext n
  exact prefixRatio_eq hf K hK A n

theorem upperDensity_eq {f : ℕ → ℕ} (hf : StrictMono f) (K : Set ℕ) (hK : K.Infinite)
    (A : Set ℕ) :
    (OrderedLanguage.increasing (f '' K) (hK.image hf.injective.injOn)).upperDensity A =
      (OrderedLanguage.increasing K hK).upperDensity (f ⁻¹' A) := by
  unfold OrderedLanguage.upperDensity
  congr 1
  funext n
  exact prefixRatio_eq hf K hK A n

end GenLimit.Support.IncreasingImage
