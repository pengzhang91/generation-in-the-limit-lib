import GenLimit.Paper37_GloballyConsistentColoring.Proofs.Borel

/-!
# Paper 37 proofs: Theorem 8 relative to an infinite `Z` (footnote 3)

The published Galvin–Prikry theorem (`GalvinPrikry`, Borel subsets of Cantor
space) gives the paper's relative form by moving everything along the
increasing enumeration `π` of `Z`: `A ↦ π(A)` is Borel on Cantor space, a Borel
`R ⊆ [ℕ]^ω` is the trace of a Borel `R₀ ⊆ 2^ℕ`, and the infinite subsets of
`π(Y')` are exactly the images of the infinite subsets of `Y'`.
-/

namespace GenLimit.GloballyConsistentColoring

/-- `A ↦ π(A)` is Borel on Cantor space for an injective `π : ℕ → ℕ`. -/
theorem measurable_image_of_injective {π : ℕ → ℕ} (hπ : Function.Injective π) :
    Measurable fun A : Set ℕ => π '' A := by
  refine measurable_set_iff.2 fun n => ?_
  by_cases hn : n ∈ Set.range π
  · obtain ⟨k, rfl⟩ := hn
    have : (fun A : Set ℕ => π k ∈ π '' A) = fun A => k ∈ A := by
      funext A
      exact propext hπ.mem_set_image
    rw [this]
    exact measurable_set_mem k
  · have : (fun A : Set ℕ => n ∈ π '' A) = fun _ => False := by
      funext A
      exact propext ⟨fun ⟨k, _, hk⟩ => hn ⟨k, hk⟩, False.elim⟩
    rw [this]
    exact measurable_const

/-- Theorem 8 (Galvin–Prikry) relative to an infinite `Z`, from the published
case `Z = ℕ` (footnote 3). -/
theorem theorem_8' (hGP : GalvinPrikry) (Z : InfSet) (R : Set InfSet) (hR : MeasurableSet R) :
    ∃ Y : InfSet, Y.carrier ⊆ Z.carrier ∧
      ((∀ X : InfSet, X.carrier ⊆ Y.carrier → X ∈ R) ∨
        (∀ X : InfSet, X.carrier ⊆ Y.carrier → X ∉ R)) := by
  obtain ⟨R₀, hR₀, rfl⟩ := InfSet.measurableSet_iff_carrier.1 hR
  have hπ : Function.Injective Z.enum := Z.enum_strictMono.injective
  obtain ⟨Y', hY', hdich⟩ :=
    hGP ((fun A : Set ℕ => Z.enum '' A) ⁻¹' R₀) (measurable_image_of_injective hπ hR₀)
  refine ⟨⟨Z.enum '' Y', hY'.image hπ.injOn⟩, ?_, ?_⟩
  · rintro _ ⟨k, -, rfl⟩
    exact Z.enum_mem k
  · -- every infinite `X ⊆ π(Y')` is `π(π⁻¹ X)` with `π⁻¹ X ⊆ Y'` infinite
    have key : ∀ X : InfSet, X.carrier ⊆ Z.enum '' Y' →
        Z.enum ⁻¹' X.carrier ⊆ Y' ∧ (Z.enum ⁻¹' X.carrier).Infinite ∧
          Z.enum '' (Z.enum ⁻¹' X.carrier) = X.carrier := by
      intro X hX
      have himg : Z.enum '' (Z.enum ⁻¹' X.carrier) = X.carrier :=
        Set.image_preimage_eq_of_subset (hX.trans (Set.image_subset_range _ _))
      refine ⟨fun a ha => ?_, ?_, himg⟩
      · obtain ⟨b, hb, hba⟩ := hX ha
        exact hπ hba ▸ hb
      · intro hfin
        exact X.infinite (himg ▸ hfin.image _)
    rcases hdich with hin | hout
    · left
      intro X hX
      obtain ⟨hsub, hinf, himg⟩ := key X hX
      have := hin _ hsub hinf
      simp only [Set.mem_preimage, himg] at this
      exact this
    · right
      intro X hX hXR
      obtain ⟨hsub, hinf, himg⟩ := key X hX
      apply hout _ hsub hinf
      simp only [Set.mem_preimage, himg]
      exact hXR

end GenLimit.GloballyConsistentColoring
