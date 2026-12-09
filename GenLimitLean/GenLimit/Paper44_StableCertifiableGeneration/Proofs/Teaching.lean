import GenLimit.Paper44_StableCertifiableGeneration.Proofs.LimitBridges
import GenLimit.Paper44_StableCertifiableGeneration.Proofs.Separations

/-!
# Section 5: Theorem 5.2, the chain of Theorem 5.7, and Theorem 5.9

* `GTD ≤ SGTD`: a stable generation teaching set is a generation teaching
  set (take the empty continuation).
* `SGTD ≤ SNC⁺`: `witnessGenerator` of Theorem 3.4.
* `SNC⁺ ≤ CGTD`: assign to every language the first (in a fixed injection
  of `Finset X` into `ℕ`) certifying set of size at most `CGTD` inside it.
* Theorem 5.2 (second part): the direct construction for countable
  collections, `tᵢ` in an infinite Venn region of `Kᵢ` relative to
  `K₀, …, Kᵢ₋₁`, and `G(σ) = ⋂{Kᵢ : tᵢ ∈ σ ⊆ Kᵢ}`.
* Theorem 5.9: for finite collections, one point outside the finite part of
  every finite subintersection containing `L` certifies `L`.
-/

namespace GenLimit.StableCertifiableGeneration

universe u

variable {X : Type u}

/-! ## The chain -/

theorem gtd_le_sgtd (H : Set (Set X)) : GTD H ≤ SGTD H := by
  sorry

theorem sgtd_le_sncPlus [Infinite X] (H : Set (Set X)) : SGTD H ≤ SNCPlus H := by
  sorry

theorem sncPlus_le_cgtd [Countable X] (H : Set (Set X)) : SNCPlus H ≤ CGTD H := by
  sorry

/-! ## Finite dimensions give the generation notions -/

theorem limitGeneratable_of_gtd_ne_top {H : Set (Set X)} (h : GTD H ≠ ⊤) :
    LimitGeneratable H := by
  sorry

theorem stablyGeneratable_of_sgtd_ne_top {H : Set (Set X)} (h : SGTD H ≠ ⊤) :
    StablyGeneratable H := by
  sorry

theorem sgtd_eq_top_of_not_stable {H : Set (Set X)} (h : ¬ StablyGeneratable H) :
    SGTD H = ⊤ := by
  by_contra hne
  exact h (stablyGeneratable_of_sgtd_ne_top hne)

/-- `CGTD = ∞` as soon as one target has no finite set with an infinite
common core. -/
theorem cgtd_eq_top_of_no_witness {H : Set (Set X)} {K : Set X} (hK : K ∈ H)
    (h : ∀ T : Finset X, (↑T : Set X) ⊆ K → (Generic.commonCore H T).Finite) :
    CGTD H = ⊤ := by
  sorry

/-- A collection whose common intersection is finite has all four dimensions
at least one. -/
theorem one_le_gtd_of_core_finite [Infinite X] {H : Set (Set X)}
    (h : (Generic.subclassCore H).Finite) : 1 ≤ GTD H := by
  sorry

/-! ## Theorem 5.2 -/

theorem limitGeneratable_iff_teachingSets [Countable X] [Infinite X] {H : Set (Set X)}
    (hH : Generic.UUS H) :
    LimitGeneratable H ↔
      ∃ G : Generator X, ∀ K ∈ H, ∃ T : Finset X, IsGenerationTeachingSet G K T := by
  sorry

theorem gtd_le_one_of_countable [Infinite X] {H : Set (Set X)} (hH : Generic.UUS H)
    (hC : H.Countable) : GTD H ≤ 1 := by
  sorry

/-! ## Theorem 5.7, first separation -/

theorem coSingletonNatClass_gtd_le_one :
    GTD CharikarPabbaraju.coSingletonNatClass ≤ 1 := by
  sorry

theorem coSingletonNatClass_sgtd_eq_top :
    SGTD CharikarPabbaraju.coSingletonNatClass = ⊤ :=
  sgtd_eq_top_of_not_stable coSingletonNatClass_not_stable

/-! ## Theorem 5.9 -/

theorem cgtd_eq_zero_of_core_infinite {H : Set (Set X)}
    (h : (Generic.subclassCore H).Infinite) : CGTD H = 0 := by
  sorry

theorem cgtd_le_one_of_finite {H : Set (Set X)} (hH : Generic.UUS H) (hfin : H.Finite) :
    CGTD H ≤ 1 := by
  sorry

theorem finite_dimensions [Countable X] [Infinite X] {H : Set (Set X)}
    (hH : Generic.UUS H) (hfin : H.Finite) :
    ((Generic.subclassCore H).Infinite →
      GTD H = 0 ∧ SGTD H = 0 ∧ SNCPlus H = 0 ∧ CGTD H = 0) ∧
    ((Generic.subclassCore H).Finite →
      GTD H = 1 ∧ SGTD H = 1 ∧ SNCPlus H = 1 ∧ CGTD H = 1) := by
  sorry

end GenLimit.StableCertifiableGeneration
