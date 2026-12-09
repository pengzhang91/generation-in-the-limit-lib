import GenLimit.Paper44_StableCertifiableGeneration.Proofs.MarkerClass

/-!
# Corollary C.3: a tagged disjoint union

The domain is `Σ n, Dom (n + 1)` and the collection consists of the tagged
copies of every `markerClass (n + 1)`. Restricting an admissible assignment
to one component gives an admissible assignment of that component, so
`SNC⁺ ≥ n + 1` for every `n`; the tagged generator applies the component
generator to sequences inside one component.
-/

namespace GenLimit.StableCertifiableGeneration

universe u v

/-- Restricting along an injective map: if every `ι '' L` (for `L ∈ H`) lies in
`H'`, then `SNC⁺ H ≤ SNC⁺ H'`. -/
theorem sncPlus_le_of_injective_image {Y : Type u} {Z : Type v} {ι : Y → Z}
    (hι : Function.Injective ι) {H : Set (Set Y)} {H' : Set (Set Z)}
    (hH : ∀ L ∈ H, ι '' L ∈ H') : SNCPlus H ≤ SNCPlus H' := by
  sorry

namespace MarkerConstruction

/-- The domain of Corollary C.3. -/
abbrev TaggedDom : Type := Σ n : ℕ, Dom (n + 1)

/-- The collection of Corollary C.3. -/
def taggedClass : Set (Set TaggedDom) :=
  {L | ∃ n : ℕ, ∃ L₀ ∈ markerClass (n + 1), L = Sigma.mk n '' L₀}

theorem taggedClass_countable : taggedClass.Countable := by
  sorry

theorem taggedClass_infinite : taggedClass.Infinite := by
  sorry

theorem taggedClass_uus : Generic.UUS taggedClass := by
  sorry

theorem taggedClass_sgtd : SGTD taggedClass = 1 := by
  sorry

theorem taggedClass_sncPlus : SNCPlus taggedClass = ⊤ := by
  sorry

end MarkerConstruction

end GenLimit.StableCertifiableGeneration
