import GenLimit.Paper44_StableCertifiableGeneration.Proofs.Identification
import GenLimit.Paper44_StableCertifiableGeneration.Examples
import GenLimit.Paper04_ExploringFacetsOfLanguageGeneration.BreadthClaim52

/-!
# The separating collections of Theorem 3.6 and Figure 1

* `dyadicClass` (certifiable, not uniform);
* `coSingletonClass` (stable and identifiable, not certifiable);
* `CharikarPabbaraju.coSingletonNatClass` (generatable in the limit with the
  generator `{x : x > max σ}`, not stable; this also gives `GTD ≤ 1`);
* `evenCoreClass`, an elementary collection that is `0`-uniformly
  generatable but not identifiable (used for Theorem 4.7 instead of the
  pattern languages, whose non-identifiability is external).
-/

namespace GenLimit.StableCertifiableGeneration

open Examples

/-! ## The dyadic collection -/

theorem dyadicClass_countable : dyadicClass.Countable := by
  sorry

theorem dyadicClass_uus : Generic.UUS dyadicClass := by
  sorry

/-- The odd elements `2^i (2k - 1) - 1` of `L_i` determine `i`. -/
theorem dyadicOddPart_disjoint {i j : ℕ} (hij : i ≠ j) (hi : 1 ≤ i) (hj : 1 ≤ j) :
    Disjoint (dyadicOddPart i) (dyadicOddPart j) := by
  sorry

theorem dyadicClass_hasCertifyingWitnesses : HasCertifyingWitnesses dyadicClass := by
  sorry

theorem dyadicClass_not_uniform : ¬ UniformlyGeneratable dyadicClass := by
  sorry

/-! ## The co-singleton collection `{ℕ ∖ {i}}` -/

theorem coSingletonClass_countable : coSingletonClass.Countable := by
  sorry

theorem coSingletonClass_uus : Generic.UUS coSingletonClass := by
  sorry

theorem coSingletonClass_stable : StablyGeneratable coSingletonClass := by
  sorry

theorem coSingletonClass_identifiable : IdentifiableInLimit coSingletonClass := by
  sorry

theorem coSingletonClass_not_hasCertifyingWitnesses :
    ¬ HasCertifyingWitnesses coSingletonClass := by
  sorry

/-! ## The co-singleton collection with `ℕ` -/

theorem coSingletonNatClass_countable : CharikarPabbaraju.coSingletonNatClass.Countable := by
  sorry

theorem coSingletonNatClass_uus : Generic.UUS CharikarPabbaraju.coSingletonNatClass := by
  sorry

/-- The generator `σ ↦ {x : ∀ y ∈ σ, y < x}`. -/
def aboveMaxGenerator : Generator ℕ where
  toFun σ := {x | ∀ y ∈ σ, y < x}
  infinite_toFun σ := by
    sorry

/-- Every target has a generation teaching set of size at most one for
`aboveMaxGenerator` (`∅` for `ℕ`, `{i + 1}` for `ℕ ∖ {i}`). -/
theorem coSingletonNatClass_gtdWith_le_one :
    GTDWith CharikarPabbaraju.coSingletonNatClass aboveMaxGenerator ≤ 1 := by
  sorry

theorem coSingletonNatClass_limit : LimitGeneratable CharikarPabbaraju.coSingletonNatClass := by
  sorry

/-- `{ℕ} ∪ {ℕ ∖ {i}}` is not stably generatable: the witness of `ℕ` from
Theorem 3.4 would be shared by every `ℕ ∖ {i}` with `i` outside it. -/
theorem coSingletonNatClass_not_stable :
    ¬ StablyGeneratable CharikarPabbaraju.coSingletonNatClass := by
  sorry

/-! ## A uniformly generatable, non-identifiable collection -/

/-- `{ℕ} ∪ {evens ∪ F : F a finite set of odd numbers}`. -/
def evenCoreClass : Set (Set ℕ) :=
  {L | L = Set.univ ∨ ∃ F : Finset ℕ, (∀ x ∈ F, Odd x) ∧ L = {m | Even m} ∪ ↑F}

theorem evenCoreClass_countable : evenCoreClass.Countable := by
  sorry

theorem evenCoreClass_uus : Generic.UUS evenCoreClass := by
  sorry

theorem evenCoreClass_uniformAt_zero : UniformlyGeneratableAt evenCoreClass 0 := by
  sorry

/-- `ℕ` has no finite tell-tale in `evenCoreClass`. -/
theorem evenCoreClass_no_tellTale (T : Finset ℕ) :
    ¬ Generic.IsFiniteTellTale evenCoreClass Set.univ T := by
  sorry

theorem evenCoreClass_not_identifiable : ¬ IdentifiableInLimit evenCoreClass := by
  sorry

end GenLimit.StableCertifiableGeneration
