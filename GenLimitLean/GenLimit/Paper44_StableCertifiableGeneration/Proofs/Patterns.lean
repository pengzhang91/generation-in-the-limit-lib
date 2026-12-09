import GenLimit.Paper44_StableCertifiableGeneration.Proofs.Identification
import GenLimit.Paper44_StableCertifiableGeneration.PatternLanguages

/-!
# Theorems 3.7 and 3.8: the generation parts

* Erasing pattern languages of patterns with a variable are infinite, and
  the collections `eP_Σ`, `eTFP_Σ` are countable.
* `eTFP_Σ`: replacing every letter `c` of a word `w ∈ L_E(α)` by `c^k`
  stays in `L_E(α)` (α is terminal-free), so any nonempty word certifies,
  and two distinct examples contain a nonempty word (2-uniform). The empty
  word lies in every `L_E(x^r)`, and `⋂_r L_E(x^r) = {ε}` (not 1-uniform).
* `eP_Σ` is not uniformly generatable: `L_E(xaxb) ∩ L_E(yaby) =
  {b^j a b^(j+1)}` and `L_E(z₁^1 ⋯ z_{m−1}^(m−1) a z₀ z₁^2 ⋯ z_{m−1}^m)` cuts
  this down to `j < m`.
-/

namespace GenLimit.StableCertifiableGeneration

universe u

variable {Γ : Type u}

theorem identifiableInLimit_mono {X : Type*} {H H' : Set (Set X)} (h : H' ⊆ H)
    (hH : IdentifiableInLimit H) : IdentifiableInLimit H' := by
  sorry

theorem uniformlyGeneratableAt_mono_class {X : Type*} {H H' : Set (Set X)} (h : H' ⊆ H)
    {i : ℕ} (hH : UniformlyGeneratableAt H i) : UniformlyGeneratableAt H' i := by
  sorry

theorem erasingLanguage_infinite [Nonempty Γ] {p : Pattern Γ} (hp : p.HasVariable) :
    (erasingLanguage p).Infinite := by
  sorry

theorem eTFPClass_subset_ePClass : eTFPClass Γ ⊆ ePClass Γ := by
  sorry

theorem ePClass_countable [Countable Γ] : (ePClass Γ).Countable := by
  sorry

theorem ePClass_uus [Nonempty Γ] : Generic.UUS (ePClass Γ) := by
  sorry

theorem eTFPClass_uus [Nonempty Γ] : Generic.UUS (eTFPClass Γ) := fun L hL =>
  ePClass_uus L (eTFPClass_subset_ePClass hL)

/-! ## Terminal-free patterns -/

/-- Replace every letter `c` by `c^k`. -/
def inflate (k : ℕ) (w : List Γ) : List Γ := w.flatMap fun c => List.replicate k c

theorem inflate_mem {p : Pattern Γ} (hp : p.IsTerminalFree) {w : List Γ}
    (hw : w ∈ erasingLanguage p) (k : ℕ) : inflate k w ∈ erasingLanguage p := by
  sorry

theorem inflations_infinite {w : List Γ} (hw : w ≠ []) :
    {v | ∃ k, v = inflate (k + 1) w}.Infinite := by
  sorry

theorem nil_mem_erasingLanguage {p : Pattern Γ} (hp : p.IsTerminalFree) :
    [] ∈ erasingLanguage p := by
  sorry

theorem eTFPClass_hasCertifyingWitnesses [Nonempty Γ] :
    HasCertifyingWitnesses (eTFPClass Γ) := by
  sorry

theorem eTFPClass_uniformAt_two [Countable Γ] [Nonempty Γ] :
    UniformlyGeneratableAt (eTFPClass Γ) 2 := by
  sorry

theorem eTFPClass_not_uniformAt_one [Countable Γ] [Nonempty Γ] :
    ¬ UniformlyGeneratableAt (eTFPClass Γ) 1 := by
  sorry

/-! ## Patterns with terminals: no uniform threshold -/

/-- The word equation `u a u b = v a b v` (with `a ≠ b`) forces `u = v = b^j`. -/
theorem word_equation {a b : Γ} (hab : a ≠ b) {u v : List Γ}
    (h : u ++ a :: u ++ [b] = v ++ a :: b :: v) : ∃ j, u = List.replicate j b ∧ v = u := by
  sorry

theorem ePClass_not_uniform [Countable Γ] {a b : Γ} (hab : a ≠ b) :
    ¬ UniformlyGeneratable (ePClass Γ) := by
  sorry

end GenLimit.StableCertifiableGeneration
