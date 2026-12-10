import GenLimit.Paper45_PrivateUniformGeneration.Results.Supporting
import GenLimit.Paper45_PrivateUniformGeneration.Proofs.Exclusion
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The upper bound (Theorems 5.16, 1.2 and 1.1 (⇐))

Wang and Ye (arXiv:2611.00797v1), Section 5.4, pp. 17–19, and Section 1.1.

`selectionLaw` is the first half of Algorithm 1: it samples an occurring
barred profile `σ` with probability `exp(ε λ_S(σ)/8) / Z_S` and releases the
block core `γ_S(σ)`. Theorem 5.16 is `selection_exists`; Theorem 1.2 combines
it with the input exclusion of Theorem 5.17 (`exclusion_exists`); Theorem 1.1
(⇐) applies Theorem 1.2 with `ε = 1/2` and `δₙ = 1/n²`. The `Results.Overview`
statements are wrappers around these.
-/

namespace GenLimit.PrivateUniformGeneration

open MeasureTheory Filter Topology GenLimit.Generic
open scoped ENNReal

universe u

variable {X : Type u}

open Classical in
/-- The occurring barred profiles `P_S = {σ : λ_S(σ) > 0}`. -/
noncomputable def occurring (C : LanguageClass X) (c h D m : ℕ) {n : ℕ} (S : Fin n → X) :
    Finset (List ℕ) :=
  (Finset.range (robustLength c h m)).image fun t =>
    augProfile C D (robustClosure C c h (sequenceSample S) t)

/-- The normalizer `Z_S = ∑_{σ ∈ P_S} exp(ε λ_S(σ)/8)`. -/
noncomputable def normalizer (C : LanguageClass X) (c h D m : ℕ) (ε : ℝ) {n : ℕ}
    (S : Fin n → X) : ℝ :=
  ∑ σ ∈ occurring C c h D m S, Real.exp (ε * blockLength C c h D m S σ / 8)

/-- Algorithm 1, first half: the exponential selection of a profile block. -/
noncomputable def selectionLaw (C : LanguageClass X) (c h D m : ℕ) (ε : ℝ) {n : ℕ}
    (S : Fin n → X) : Measure (Set X) :=
  ∑ σ ∈ occurring C c h D m S,
    ENNReal.ofReal (Real.exp (ε * blockLength C c h D m S σ / 8) / normalizer C c h D m ε S) •
      Measure.dirac (blockCore C c h D m S σ)

/-- UB1. With at least one robust closure the selection law is a probability
measure. -/
theorem isProbabilityMeasure_selectionLaw (C : LanguageClass X) {c h D m : ℕ}
    (hN : 0 < robustLength c h m) (ε : ℝ) {n : ℕ} (S : Fin n → X) :
    IsProbabilityMeasure (selectionLaw C c h D m ε S) := by
  constructor
  have hne : (occurring C c h D m S).Nonempty :=
    (Finset.nonempty_range_iff.2 hN.ne').image _
  have hZ : 0 < normalizer C c h D m ε S := Finset.sum_pos (fun _ _ => Real.exp_pos _) hne
  simp only [selectionLaw, Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ← Finset.sum_div,
    show (∑ σ ∈ occurring C c h D m S, Real.exp (ε * blockLength C c h D m S σ / 8)) =
      normalizer C c h D m ε S from rfl, div_self hZ.ne', ENNReal.ofReal_one]

/-- UB2. Occurring profiles lie in `Ξ = Ξ_D ∪ {(D + 1)}`. -/
theorem occurring_subset_XiAug {C : LanguageClass X} {c h D : ℕ}
    (hD : NBDim C = D) (m : ℕ) {n : ℕ} (S : Fin n → X) :
    ∀ σ ∈ occurring C c h D m S, σ ∈ XiAug D := by
  intro σ hσ
  simp only [occurring, Finset.mem_image] at hσ
  obtain ⟨t, -, rfl⟩ := hσ
  unfold augProfile
  split_ifs with h1 h2
  · exact Or.inl (Results.profile_mem_Xi hD h1).1
  · exact Or.inr rfl
  · exact Or.inl ⟨List.Pairwise.nil, by simp⟩

/-- UB3. Block lengths of occurring profiles add up to `N(C, m)`. -/
theorem sum_blockLength (C : LanguageClass X) (c h D m : ℕ) {n : ℕ} (S : Fin n → X) :
    ∑ σ ∈ occurring C c h D m S, blockLength C c h D m S σ = robustLength c h m := by
  classical
  unfold occurring blockLength
  rw [← Finset.card_eq_sum_card_image, Finset.card_range]

/-- Under the threshold on `m` there is at least one robust closure. -/
theorem robustLength_pos_of_threshold {c h D : ℕ} (h1 : 1 ≤ h) {ε δ : ℝ} (hε : 0 < ε)
    (hε1 : ε < 1) {m : ℕ}
    (hm : (c : ℝ) + 8 * h * (2 ^ D + 1) / ε *
        max (Real.log (2 * (2 ^ D + 1) / ε)) (Real.log ((2 ^ D + 1) / δ) + ε / 4) ≤ m) :
    0 < robustLength c h m := by
  have hh0 : (0 : ℝ) < h := by exact_mod_cast h1
  have hpos : 0 < 8 * (h : ℝ) * (2 ^ D + 1) / ε *
      max (Real.log (2 * (2 ^ D + 1) / ε)) (Real.log ((2 ^ D + 1) / δ) + ε / 4) := by
    refine mul_pos (by positivity) (lt_max_of_lt_left (Real.log_pos ?_))
    rw [lt_div_iff₀ hε]
    have : (1 : ℝ) ≤ 2 ^ D := one_le_pow₀ (by norm_num)
    nlinarith
  unfold robustLength
  apply Nat.ceil_pos.2
  apply div_pos _ hh0
  linarith

/-- At most `|Ξ| = 2^D + 1` profiles occur. -/
theorem occurring_card_le {C : LanguageClass X} {c h D : ℕ} (hD : NBDim C = D) (m : ℕ) {n : ℕ}
    (S : Fin n → X) : ((occurring C c h D m S).card : ℝ) ≤ 2 ^ D + 1 := by
  have hsub : (↑(occurring C c h D m S) : Set (List ℕ)) ⊆ XiAug D :=
    fun σ hσ => occurring_subset_XiAug hD m S σ hσ
  have := Set.ncard_le_ncard hsub (Results.XiAug_ncard D).1
  rw [Set.ncard_coe_finset, (Results.XiAug_ncard D).2] at this
  exact_mod_cast this

/-- Profiles that do not occur have block length zero. -/
theorem blockLength_eq_zero_of_notMem {C : LanguageClass X} {c h D m n : ℕ} {S : Fin n → X}
    {σ : List ℕ} (hσ : σ ∉ occurring C c h D m S) : blockLength C c h D m S σ = 0 := by
  unfold blockLength
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t ht heq
  exact hσ (Finset.mem_image.2 ⟨t, ht, heq⟩)

/-- The normalizer is positive when there is a robust closure. -/
theorem normalizer_pos {C : LanguageClass X} {c h D m : ℕ} (hN : 0 < robustLength c h m)
    (ε : ℝ) {n : ℕ} (S : Fin n → X) : 0 < normalizer C c h D m ε S :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _)
    ((Finset.nonempty_range_iff.2 hN.ne').image _)

/-- UB4. The normalizer bounds `Z_S ≥ 2M/ε` and `Z_S ≥ M e^{ε/4}/δ` with
`M = 2^D + 1`, from the threshold on `m`. -/
theorem normalizer_ge {C : LanguageClass X} (hne : C.Nonempty) (hU : UUS C) {c h D : ℕ}
    (hc : HasClosureDimension C c) (hfin0 : (⋂₀ C).Finite) (hh : hfin C = h)
    (hD : NBDim C = D) {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) (hδ1 : δ < 1)
    {m : ℕ}
    (hm : (c : ℝ) + 8 * h * (2 ^ D + 1) / ε *
        max (Real.log (2 * (2 ^ D + 1) / ε)) (Real.log ((2 ^ D + 1) / δ) + ε / 4) ≤ m)
    {n : ℕ} (S : Fin n → X) :
    2 * (2 ^ D + 1) / ε ≤ normalizer C c h D m ε S ∧
      (2 ^ D + 1) * Real.exp (ε / 4) / δ ≤ normalizer C c h D m ε S := by
  classical
  have h1 := Results.one_le_of_hfin_eq hh
  have hh0 : (0 : ℝ) < h := by exact_mod_cast h1
  have hM0 : (0 : ℝ) < 2 ^ D + 1 := by positivity
  have hN := robustLength_pos_of_threshold h1 hε hε1 hm
  have hne' : (occurring C c h D m S).Nonempty :=
    (Finset.nonempty_range_iff.2 hN.ne').image _
  obtain ⟨σ, hσP, hσmax⟩ := Finset.exists_max_image (occurring C c h D m S)
    (blockLength C c h D m S) hne'
  have hsum := sum_blockLength C c h D m S
  have hNle : robustLength c h m ≤ (occurring C c h D m S).card * blockLength C c h D m S σ := by
    rw [← hsum, ← smul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ hσmax
  have hNle' : (robustLength c h m : ℝ) ≤ (2 ^ D + 1) * blockLength C c h D m S σ := by
    have e : (robustLength c h m : ℝ) ≤
        ((occurring C c h D m S).card : ℝ) * blockLength C c h D m S σ := by exact_mod_cast hNle
    exact e.trans (mul_le_mul_of_nonneg_right (occurring_card_le hD m S) (Nat.cast_nonneg _))
  have hceil : ((m : ℝ) - c) / h ≤ robustLength c h m := Nat.le_ceil _
  rw [div_le_iff₀ hh0] at hceil
  set Mx := max (Real.log (2 * (2 ^ D + 1) / ε)) (Real.log ((2 ^ D + 1) / δ) + ε / 4) with hMx
  set lam : ℝ := (blockLength C c h D m S σ : ℝ) with hlam
  have hA : 8 * h * (2 ^ D + 1) / ε * Mx ≤ (h : ℝ) * ((2 ^ D + 1) * lam) := by
    have := mul_le_mul_of_nonneg_left hNle' hh0.le
    nlinarith
  have hB : 8 * (h : ℝ) * (2 ^ D + 1) * Mx ≤ ε * ((h : ℝ) * ((2 ^ D + 1) * lam)) := by
    have := mul_le_mul_of_nonneg_left hA hε.le
    rwa [show ε * (8 * h * (2 ^ D + 1) / ε * Mx) = 8 * (h : ℝ) * (2 ^ D + 1) * Mx by
      field_simp] at this
  have hC : Mx ≤ ε * lam / 8 := by
    have hhM : 0 < (h : ℝ) * (2 ^ D + 1) := by positivity
    have : (h : ℝ) * (2 ^ D + 1) * (8 * Mx) ≤ (h : ℝ) * (2 ^ D + 1) * (ε * lam) := by
      nlinarith
    have := le_of_mul_le_mul_left this hhM
    linarith
  have hZ : Real.exp Mx ≤ normalizer C c h D m ε S := by
    refine (Real.exp_le_exp.2 hC).trans ?_
    exact Finset.single_le_sum (f := fun τ => Real.exp (ε * blockLength C c h D m S τ / 8))
      (fun τ _ => (Real.exp_pos _).le) hσP
  constructor
  · refine le_trans ?_ hZ
    rw [← Real.exp_log (show 0 < 2 * (2 ^ D + 1) / ε by positivity)]
    exact Real.exp_le_exp.2 (le_max_left _ _)
  · refine le_trans ?_ hZ
    have e : (2 ^ D + 1) * Real.exp (ε / 4) / δ =
        Real.exp (Real.log ((2 ^ D + 1) / δ) + ε / 4) := by
      rw [Real.exp_add, Real.exp_log (by positivity)]
      ring
    rw [e]
    exact Real.exp_le_exp.2 (le_max_right _ _)

/-- UB5. `Z_{S'} ≤ e^{3ε/4} Z_S` for neighbouring datasets. -/
theorem normalizer_neighbor_le {C : LanguageClass X} (hne : C.Nonempty) (hU : UUS C)
    {c h D : ℕ} (hc : HasClosureDimension C c) (hfin0 : (⋂₀ C).Finite) (hh : hfin C = h)
    (hD : NBDim C = D) {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) (hδ1 : δ < 1)
    {m : ℕ}
    (hm : (c : ℝ) + 8 * h * (2 ^ D + 1) / ε *
        max (Real.log (2 * (2 ^ D + 1) / ε)) (Real.log ((2 ^ D + 1) / δ) + ε / 4) ≤ m)
    {n : ℕ} {S S' : Fin n → X} (hSS : Privacy.Neighbors S S') :
    normalizer C c h D m ε S' ≤ Real.exp (3 * ε / 4) * normalizer C c h D m ε S := by
  classical
  obtain ⟨hZ1, -⟩ := normalizer_ge hne hU hc hfin0 hh hD hε hε1 hδ hδ1 hm S
  have hZ0 : 0 ≤ normalizer C c h D m ε S := le_trans (by positivity) hZ1
  have hterm : ∀ σ ∈ occurring C c h D m S',
      Real.exp (ε * blockLength C c h D m S' σ / 8) ≤
        Real.exp (ε / 4) * Real.exp (ε * blockLength C c h D m S σ / 8) := by
    intro σ hσ
    have hσX := occurring_subset_XiAug hD m S' σ hσ
    have hb := (Results.lemma_5_15 hne hU hc hfin0 hh hD m hSS hσX).1
    have hle : blockLength C c h D m S' σ ≤ blockLength C c h D m S σ + 2 := by
      have := abs_le.1 hb
      omega
    have hle' : (blockLength C c h D m S' σ : ℝ) ≤ blockLength C c h D m S σ + 2 := by
      exact_mod_cast hle
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have := mul_le_mul_of_nonneg_left hle' hε.le
    linarith
  have hsum : ∑ σ ∈ occurring C c h D m S', Real.exp (ε * blockLength C c h D m S σ / 8) ≤
      normalizer C c h D m ε S + (2 ^ D + 1) := by
    rw [← Finset.sum_inter_add_sum_diff (occurring C c h D m S') (occurring C c h D m S)]
    have e1 : ∑ σ ∈ occurring C c h D m S' ∩ occurring C c h D m S,
        Real.exp (ε * blockLength C c h D m S σ / 8) ≤ normalizer C c h D m ε S :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        (fun _ _ _ => (Real.exp_pos _).le)
    have e2 : ∑ σ ∈ occurring C c h D m S' \ occurring C c h D m S,
        Real.exp (ε * blockLength C c h D m S σ / 8) ≤ 2 ^ D + 1 := by
      have : ∀ σ ∈ occurring C c h D m S' \ occurring C c h D m S,
          Real.exp (ε * blockLength C c h D m S σ / 8) = 1 := by
        intro σ hσ
        rw [blockLength_eq_zero_of_notMem (Finset.mem_sdiff.1 hσ).2]
        simp
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact (Nat.cast_le.2 (Finset.card_le_card Finset.sdiff_subset)).trans
        (occurring_card_le hD m S')
    linarith
  have hM : (2 : ℝ) ^ D + 1 ≤ ε / 2 * normalizer C c h D m ε S := by
    rw [div_le_iff₀ hε] at hZ1
    linarith
  have hexp := Real.add_one_le_exp (ε / 2)
  calc normalizer C c h D m ε S'
      ≤ ∑ σ ∈ occurring C c h D m S',
          Real.exp (ε / 4) * Real.exp (ε * blockLength C c h D m S σ / 8) :=
        Finset.sum_le_sum hterm
    _ = Real.exp (ε / 4) *
          ∑ σ ∈ occurring C c h D m S', Real.exp (ε * blockLength C c h D m S σ / 8) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp (ε / 4) * (normalizer C c h D m ε S + (2 ^ D + 1)) :=
        mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
    _ ≤ Real.exp (ε / 4) * (Real.exp (ε / 2) * normalizer C c h D m ε S) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        nlinarith
    _ = Real.exp (3 * ε / 4) * normalizer C c h D m ε S := by
        rw [← mul_assoc, ← Real.exp_add]
        ring_nf

open Classical in
/-- The selection law of a measurable event, as a real sum. -/
theorem selectionLaw_apply (C : LanguageClass X) (c h D m : ℕ) (ε : ℝ) {n : ℕ}
    (S : Fin n → X) {E : Set (Set X)} (hE : MeasurableSet E) :
    selectionLaw C c h D m ε S E = ENNReal.ofReal (∑ σ ∈ occurring C c h D m S,
      Real.exp (ε * blockLength C c h D m S σ / 8) / normalizer C c h D m ε S *
        (if blockCore C c h D m S σ ∈ E then 1 else 0)) := by
  classical
  simp only [selectionLaw, Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ hE, Set.indicator_apply, Pi.one_apply]
  have hZ0 : 0 ≤ normalizer C c h D m ε S :=
    Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  rw [ENNReal.ofReal_sum_of_nonneg (fun σ _ => mul_nonneg (div_nonneg (Real.exp_pos _).le hZ0)
    (by split_ifs <;> norm_num))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs <;> simp

/-- UB6. The selection is `(ε, δ)`-private. -/
theorem selection_private {C : LanguageClass X} (hne : C.Nonempty) (hU : UUS C)
    {c h D : ℕ} (hc : HasClosureDimension C c) (hfin0 : (⋂₀ C).Finite) (hh : hfin C = h)
    (hD : NBDim C = D) {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) (hδ1 : δ < 1)
    {m : ℕ}
    (hm : (c : ℝ) + 8 * h * (2 ^ D + 1) / ε *
        max (Real.log (2 * (2 ^ D + 1) / ε)) (Real.log ((2 ^ D + 1) / δ) + ε / 4) ≤ m)
    (n : ℕ) :
    Privacy.DifferentiallyPrivate ε (ENNReal.ofReal δ)
      (fun S : Fin n → X => selectionLaw C c h D m ε S) := by
  classical
  intro S S' hSS E hE
  simp only
  rw [selectionLaw_apply C c h D m ε S hE, selectionLaw_apply C c h D m ε S' hE]
  have h1 := Results.one_le_of_hfin_eq hh
  have hN := robustLength_pos_of_threshold h1 hε hε1 hm
  have hZ := normalizer_pos (C := C) (D := D) hN ε S
  have hZ' := normalizer_pos (C := C) (D := D) hN ε S'
  have hZZ := normalizer_neighbor_le hne hU hc hfin0 hh hD hε hε1 hδ hδ1 hm hSS
  obtain ⟨-, hZ2⟩ := normalizer_ge hne hU hc hfin0 hh hD hε hε1 hδ hδ1 hm S
  set P := occurring C c h D m S with hP
  set P' := occurring C c h D m S' with hP'
  set Z := normalizer C c h D m ε S with hZdef
  set Z' := normalizer C c h D m ε S' with hZ'def
  set lam := blockLength C c h D m S with hlam
  set lam' := blockLength C c h D m S' with hlam'
  set w : List ℕ → ℝ := fun σ => if blockCore C c h D m S σ ∈ E then 1 else 0 with hw
  set w' : List ℕ → ℝ := fun σ => if blockCore C c h D m S' σ ∈ E then 1 else 0 with hw'
  have hw0 : ∀ σ, 0 ≤ w σ ∧ w σ ≤ 1 := fun σ => by
    simp only [hw]; split_ifs <;> norm_num
  have hw0' : ∀ σ, 0 ≤ w' σ := fun σ => by
    simp only [hw']; split_ifs <;> norm_num
  have hB0 : 0 ≤ ∑ σ ∈ P', Real.exp (ε * lam' σ / 8) / Z' * w' σ :=
    Finset.sum_nonneg fun σ _ => mul_nonneg (div_nonneg (Real.exp_pos _).le hZ'.le) (hw0' σ)
  have hgood : ∑ σ ∈ P.filter (fun σ => 2 < lam σ), Real.exp (ε * lam σ / 8) / Z * w σ ≤
      Real.exp ε * ∑ σ ∈ P', Real.exp (ε * lam' σ / 8) / Z' * w' σ := by
    rw [Finset.mul_sum]
    calc ∑ σ ∈ P.filter (fun σ => 2 < lam σ), Real.exp (ε * lam σ / 8) / Z * w σ
        ≤ ∑ σ ∈ P.filter (fun σ => 2 < lam σ),
            Real.exp ε * (Real.exp (ε * lam' σ / 8) / Z' * w' σ) := by
          refine Finset.sum_le_sum fun σ hσ => ?_
          obtain ⟨hσP, hσ2⟩ := Finset.mem_filter.1 hσ
          have hσX := occurring_subset_XiAug hD m S σ hσP
          obtain ⟨hb, hb2⟩ := Results.lemma_5_15 hne hU hc hfin0 hh hD m hSS hσX
          obtain ⟨-, hcore⟩ := hb2 hσ2
          have hww : w σ = w' σ := by simp only [hw, hw', hcore]
          rw [hww, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (hw0' σ)
          have hle : lam σ ≤ lam' σ + 2 := by
            have := abs_le.1 hb
            rw [hlam, hlam']
            omega
          have hle' : (lam σ : ℝ) ≤ lam' σ + 2 := by exact_mod_cast hle
          have ha : Real.exp (ε * lam σ / 8) ≤
              Real.exp (ε / 4) * Real.exp (ε * lam' σ / 8) := by
            rw [← Real.exp_add]
            apply Real.exp_le_exp.2
            have := mul_le_mul_of_nonneg_left hle' hε.le
            linarith
          rw [mul_div_assoc', div_le_div_iff₀ hZ hZ']
          calc Real.exp (ε * lam σ / 8) * Z'
              ≤ (Real.exp (ε / 4) * Real.exp (ε * lam' σ / 8)) * (Real.exp (3 * ε / 4) * Z) :=
                mul_le_mul ha hZZ hZ'.le
                  (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
            _ = Real.exp ε * Real.exp (ε * lam' σ / 8) * Z := by
                rw [show Real.exp ε = Real.exp (ε / 4) * Real.exp (3 * ε / 4) by
                  rw [← Real.exp_add]; ring_nf]
                ring
      _ ≤ ∑ σ ∈ P', Real.exp ε * (Real.exp (ε * lam' σ / 8) / Z' * w' σ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_
            (fun σ _ _ => mul_nonneg (Real.exp_pos _).le
              (mul_nonneg (div_nonneg (Real.exp_pos _).le hZ'.le) (hw0' σ)))
          intro σ hσ
          obtain ⟨hσP, hσ2⟩ := Finset.mem_filter.1 hσ
          have hσX := occurring_subset_XiAug hD m S σ hσP
          obtain ⟨-, hb2⟩ := Results.lemma_5_15 hne hU hc hfin0 hh hD m hSS hσX
          by_contra hn
          have := blockLength_eq_zero_of_notMem hn
          have := (hb2 hσ2).1
          omega
  have hbad : ∑ σ ∈ P.filter (fun σ => ¬ 2 < lam σ), Real.exp (ε * lam σ / 8) / Z * w σ ≤ δ := by
    calc ∑ σ ∈ P.filter (fun σ => ¬ 2 < lam σ), Real.exp (ε * lam σ / 8) / Z * w σ
        ≤ ∑ σ ∈ P.filter (fun σ => ¬ 2 < lam σ), Real.exp (ε / 4) / Z := by
          refine Finset.sum_le_sum fun σ hσ => ?_
          have hσ2 := (Finset.mem_filter.1 hσ).2
          have hle : (lam σ : ℝ) ≤ 2 := by exact_mod_cast (not_lt.1 hσ2)
          have ha : Real.exp (ε * lam σ / 8) ≤ Real.exp (ε / 4) := by
            apply Real.exp_le_exp.2
            have := mul_le_mul_of_nonneg_left hle hε.le
            linarith
          calc Real.exp (ε * lam σ / 8) / Z * w σ ≤ Real.exp (ε * lam σ / 8) / Z * 1 :=
                mul_le_mul_of_nonneg_left (hw0 σ).2 (div_nonneg (Real.exp_pos _).le hZ.le)
            _ ≤ Real.exp (ε / 4) / Z := by
                rw [mul_one]
                exact div_le_div_of_nonneg_right ha hZ.le
      _ = (P.filter (fun σ => ¬ 2 < lam σ)).card * (Real.exp (ε / 4) / Z) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 ^ D + 1) * (Real.exp (ε / 4) / Z) := by
          refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (Real.exp_pos _).le hZ.le)
          exact (Nat.cast_le.2 (Finset.card_le_card (Finset.filter_subset _ _))).trans
            (occurring_card_le hD m S)
      _ ≤ δ := by
          rw [← mul_div_assoc, div_le_iff₀ hZ]
          rw [div_le_iff₀ hδ] at hZ2
          linarith
  have hsplit := Finset.sum_filter_add_sum_filter_not P (fun σ => 2 < lam σ)
    (fun σ => Real.exp (ε * lam σ / 8) / Z * w σ)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_add
    (mul_nonneg (Real.exp_pos _).le hB0) hδ.le]
  apply ENNReal.ofReal_le_ofReal
  linarith

/-- Barred iterated cores are infinite. -/
theorem augCore_infinite {C : LanguageClass X} (hne : C.Nonempty) (hU : UUS C)
    (hD : NBDim C ≠ ⊤) (K : Set X) : (augCore C K).Infinite := by
  unfold augCore
  split_ifs with hK
  · exact infinite_of_mem_infClosure (Results.iteratedCore_mem hD hK).1
  · obtain ⟨L, hL⟩ := hne
    exact (hU L hL).mono (Set.subset_univ _)

/-- Block cores (including the junk value) are infinite. -/
theorem blockCore_infinite {C : LanguageClass X} (hne : C.Nonempty) (hU : UUS C)
    (hD : NBDim C ≠ ⊤) (c h D m : ℕ) {n : ℕ} (S : Fin n → X) (σ : List ℕ) :
    (blockCore C c h D m S σ).Infinite := by
  unfold blockCore
  split_ifs
  · exact augCore_infinite hne hU hD _
  · obtain ⟨L, hL⟩ := hne
    exact (hU L hL).mono (Set.subset_univ _)

/-- UB7. Every block core is infinite, so the output is almost surely
infinite. -/
theorem selection_infinite [Countable X] {C : LanguageClass X} (hne : C.Nonempty) (hU : UUS C)
    {c h D : ℕ} (hc : HasClosureDimension C c) (hfin0 : (⋂₀ C).Finite) (hh : hfin C = h)
    (hD : NBDim C = D) {m : ℕ} (hN : 0 < robustLength c h m) (ε : ℝ) {n : ℕ}
    (S : Fin n → X) : selectionLaw C c h D m ε S {Z | Z.Infinite} = 1 := by
  haveI := isProbabilityMeasure_selectionLaw C (D := D) hN ε S
  have hD' : NBDim C ≠ ⊤ := by
    rw [hD]
    exact ENat.coe_ne_top D
  have hall : ∀ σ, Measure.dirac (blockCore C c h D m S σ) {Z : Set X | Z.Infinite} = 1 :=
    fun σ => Measure.dirac_apply_of_mem (blockCore_infinite hne hU hD' c h D m S σ)
  calc selectionLaw C c h D m ε S {Z | Z.Infinite} = selectionLaw C c h D m ε S Set.univ := by
        simp only [selectionLaw, Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply,
          smul_eq_mul, hall, measure_univ]
    _ = 1 := measure_univ

/-- UB8. On a consistent dataset with at least `m` distinct examples every
block core is an infinite subset of `⟨Ŝ⟩_C`. -/
theorem selection_utility [Countable X] {C : LanguageClass X} (hne : C.Nonempty) (hU : UUS C)
    {c h D : ℕ} (hc : HasClosureDimension C c) (hfin0 : (⋂₀ C).Finite) (hh : hfin C = h)
    (hD : NBDim C = D) {m : ℕ} (hcm : c < m) (ε : ℝ) {n : ℕ} (S : Fin n → X)
    (hS : ∃ L ∈ C, Set.range S ⊆ L) (hm : m ≤ (sequenceSample S).card) :
    selectionLaw C c h D m ε S
      {Z | Z.Infinite ∧ Z ⊆ commonCore C (sequenceSample S)} = 1 := by
  classical
  have h1 : 1 ≤ h := by
    have : (1 : ℕ∞) ≤ hfin C := le_iInf₂ fun h' hP => by exact_mod_cast hP.1
    rw [hh] at this
    exact_mod_cast this
  have hh0 : (0 : ℝ) < h := Nat.cast_pos.2 (by omega)
  have hN : 0 < robustLength c h m := by
    unfold robustLength
    apply Nat.ceil_pos.2
    apply div_pos _ hh0
    have : (c : ℝ) < m := by exact_mod_cast hcm
    linarith
  haveI := isProbabilityMeasure_selectionLaw C (D := D) hN ε S
  have hD' : NBDim C ≠ ⊤ := by
    rw [hD]
    exact ENat.coe_ne_top D
  obtain ⟨L, hL, hSL⟩ := hS
  have hgoodQ : ∀ t, t < robustLength c h m →
      robustClosure C c h (sequenceSample S) t ∈ infClosure C ∧
        robustClosure C c h (sequenceSample S) t ⊆ commonCore C (sequenceSample S) := by
    intro t ht
    have hsize : c + h * t < (sequenceSample S).card := by
      have h2 : (t : ℝ) < ((m : ℝ) - c) / h := Nat.lt_ceil.1 ht
      rw [lt_div_iff₀ hh0] at h2
      have h3 : ((c + h * t : ℕ) : ℝ) < m := by
        push_cast
        linarith
      have h4 : c + h * t < m := by exact_mod_cast h3
      omega
    have htle : t ≤ h * t := Nat.le_mul_of_pos_left t h1
    have hR : (robustFamily C (sequenceSample S) t).Nonempty := by
      obtain ⟨T, hTS, hTc⟩ := Finset.exists_subset_card_eq
        (show (sequenceSample S).card - t ≤ (sequenceSample S).card from Nat.sub_le _ _)
      refine ⟨T, hTS, by omega, L, hL, (Finset.coe_subset.2 hTS).trans ?_⟩
      rw [coe_sequenceSample]
      exact hSL
    refine ⟨Results.lemma_5_10 hne hU hc hfin0 hh hsize hR, ?_⟩
    obtain ⟨T, hT⟩ := hR
    unfold robustClosure
    rw [if_neg (not_le.2 hsize), if_pos ⟨T, hT⟩]
    exact (Set.biInter_subset_of_mem hT).trans (Results.commonCore_anti hT.1)
  have hall : ∀ σ ∈ occurring C c h D m S, Measure.dirac (blockCore C c h D m S σ)
      {Z | Z.Infinite ∧ Z ⊆ commonCore C (sequenceSample S)} = 1 := by
    intro σ hσ
    apply Measure.dirac_apply_of_mem
    have hex : ∃ t, t < robustLength c h m ∧
        augProfile C D (robustClosure C c h (sequenceSample S) t) = σ := by
      simp only [occurring, Finset.mem_image, Finset.mem_range] at hσ
      exact hσ
    unfold blockCore
    rw [dif_pos hex]
    obtain ⟨hQ, hQsub⟩ := hgoodQ _ (Nat.find_spec hex).1
    unfold augCore
    rw [if_pos hQ]
    obtain ⟨hI, hIsub⟩ := Results.iteratedCore_mem hD' hQ
    exact ⟨infinite_of_mem_infClosure hI, hIsub.trans hQsub⟩
  calc selectionLaw C c h D m ε S {Z | Z.Infinite ∧ Z ⊆ commonCore C (sequenceSample S)}
      = selectionLaw C c h D m ε S Set.univ := by
        simp only [selectionLaw, Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply,
          smul_eq_mul, measure_univ]
        exact Finset.sum_congr rfl fun σ hσ => by rw [hall σ hσ]
    _ = 1 := measure_univ

/-- UB9 (Theorem 5.16). -/
theorem selection_exists [Countable X] {C : LanguageClass X} (hne : C.Nonempty) (hU : UUS C)
    {c h D : ℕ} (hc : HasClosureDimension C c) (hfin0 : (⋂₀ C).Finite)
    (hh : hfin C = h) (hD : NBDim C = D)
    {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) (hδ1 : δ < 1) (m : ℕ)
    (hm : (c : ℝ) + 8 * h * (2 ^ D + 1) / ε *
        max (Real.log (2 * (2 ^ D + 1) / ε)) (Real.log ((2 ^ D + 1) / δ) + ε / 4) ≤ m)
    (n : ℕ) :
    ∃ A : SetMechanism X n, IsPrivate ε δ A ∧
      (∀ S, A.law S {Z | Z.Infinite} = 1) ∧
      ∀ S : Fin n → X, (∃ L ∈ C, Set.range S ⊆ L) → m ≤ (sequenceSample S).card →
        A.law S {Z | Z.Infinite ∧ Z ⊆ commonCore C (sequenceSample S)} = 1 := by
  have h1 : 1 ≤ h := by
    have : (1 : ℕ∞) ≤ hfin C := le_iInf₂ fun h' hP => by exact_mod_cast hP.1
    rw [hh] at this
    exact_mod_cast this
  have hh0 : (0 : ℝ) < h := by exact_mod_cast h1
  have hpos : 0 < 8 * (h : ℝ) * (2 ^ D + 1) / ε *
      max (Real.log (2 * (2 ^ D + 1) / ε)) (Real.log ((2 ^ D + 1) / δ) + ε / 4) := by
    refine mul_pos (by positivity) (lt_max_of_lt_left (Real.log_pos ?_))
    rw [lt_div_iff₀ hε]
    have : (1 : ℝ) ≤ 2 ^ D := one_le_pow₀ (by norm_num)
    linarith
  have hcm : c < m := by
    have : (c : ℝ) < m := by linarith
    exact_mod_cast this
  have hN : 0 < robustLength c h m := by
    unfold robustLength
    apply Nat.ceil_pos.2
    apply div_pos _ hh0
    have : (c : ℝ) < m := by exact_mod_cast hcm
    linarith
  exact ⟨⟨fun S => selectionLaw C c h D m ε S,
      fun S => isProbabilityMeasure_selectionLaw C hN ε S⟩,
    selection_private hne hU hc hfin0 hh hD hε hε1 hδ hδ1 hm n,
    fun S => selection_infinite hne hU hc hfin0 hh hD hN ε S,
    fun S hS hmS => selection_utility hne hU hc hfin0 hh hD hcm ε S hS hmS⟩

theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  linarith

/-- `ln x ≤ log₂ x` for `x ≥ 1`. -/
theorem log_le_logb_two {x : ℝ} (hx : 1 ≤ x) : Real.log x ≤ Real.logb 2 x := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlx : 0 ≤ Real.log x := Real.log_nonneg hx
  rw [Real.logb, le_div_iff₀ hl2]
  nlinarith [log_two_le_one]

/-- UB10 (Theorem 5.16, "in particular"). -/
theorem threshold_sufficient : ∃ K : ℝ, 0 < K ∧
    ∀ (c h D : ℕ), 1 ≤ D → ∀ ε δ : ℝ, 0 < ε → ε < 1 → 0 < δ → δ < 1 → ∀ m : ℕ,
      (c : ℝ) + K * ((h : ℝ) * 2 ^ D / ε) *
          ((D : ℝ) + Real.logb 2 (1 / ε) + Real.logb 2 (1 / δ)) ≤ m →
      (c : ℝ) + 8 * h * (2 ^ D + 1) / ε *
          max (Real.log (2 * (2 ^ D + 1) / ε)) (Real.log ((2 ^ D + 1) / δ) + ε / 4) ≤ m := by
  refine ⟨48, by norm_num, ?_⟩
  intro c h D hD ε δ hε hε1 hδ hδ1 m hm
  have hP : (1 : ℝ) ≤ 2 ^ D := one_le_pow₀ (by norm_num)
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hl21 := log_two_le_one
  have hDl : (D : ℝ) * Real.log 2 ≤ D := by nlinarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1e : 1 ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
  have h1d : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
  have hLe : 0 ≤ Real.logb 2 (1 / ε) := Real.logb_nonneg (by norm_num) h1e
  have hLd : 0 ≤ Real.logb 2 (1 / δ) := Real.logb_nonneg (by norm_num) h1d
  have hle_e := log_le_logb_two h1e
  have hle_d := log_le_logb_two h1d
  have hlogP : Real.log (2 ^ D) = D * Real.log 2 := Real.log_pow 2 D
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hM1 : Real.log (2 * (2 ^ D + 1) / ε) ≤
      3 * ((D : ℝ) + Real.logb 2 (1 / ε) + Real.logb 2 (1 / δ)) := by
    have e1 : Real.log (2 * (2 ^ D + 1) / ε) =
        Real.log (2 * (2 ^ D + 1)) + Real.log (1 / ε) := by
      rw [div_eq_mul_one_div, Real.log_mul (by positivity) (one_div_pos.2 hε).ne']
    have e2 : Real.log (2 * (2 ^ D + 1)) ≤ Real.log (4 * 2 ^ D) :=
      Real.log_le_log (by positivity) (by linarith)
    have e3 : Real.log (4 * 2 ^ D) = 2 * Real.log 2 + D * Real.log 2 := by
      rw [Real.log_mul (by norm_num) (by positivity), h4, hlogP]
    linarith
  have hM2 : Real.log ((2 ^ D + 1) / δ) + ε / 4 ≤
      3 * ((D : ℝ) + Real.logb 2 (1 / ε) + Real.logb 2 (1 / δ)) := by
    have e1 : Real.log ((2 ^ D + 1) / δ) = Real.log (2 ^ D + 1) + Real.log (1 / δ) := by
      rw [div_eq_mul_one_div, Real.log_mul (by positivity) (one_div_pos.2 hδ).ne']
    have e2 : Real.log (2 ^ D + 1) ≤ Real.log (2 * 2 ^ D) :=
      Real.log_le_log (by positivity) (by linarith)
    have e3 : Real.log (2 * 2 ^ D) = Real.log 2 + D * Real.log 2 := by
      rw [Real.log_mul (by norm_num) (by positivity), hlogP]
    linarith
  have hM := max_le hM1 hM2
  have hMnn : 0 ≤ max (Real.log (2 * (2 ^ D + 1) / ε)) (Real.log ((2 ^ D + 1) / δ) + ε / 4) :=
    le_max_of_le_left (Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith))
  have hA : 8 * (h : ℝ) * (2 ^ D + 1) / ε ≤ 16 * ((h : ℝ) * 2 ^ D / ε) := by
    have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
    have : 8 * (h : ℝ) * (2 ^ D + 1) ≤ 16 * ((h : ℝ) * 2 ^ D) := by nlinarith
    calc 8 * (h : ℝ) * (2 ^ D + 1) / ε ≤ 16 * ((h : ℝ) * 2 ^ D) / ε :=
          (div_le_div_iff_of_pos_right hε).2 this
      _ = 16 * ((h : ℝ) * 2 ^ D / ε) := by ring
  have hprod := mul_le_mul hA hM hMnn (by positivity)
  linarith

/-- UB11. `h_fin(C) ≤ NBDim(C) + 1` (Lemmas 4.7 and 4.8). -/
theorem hfin_le_NBDim_add_one {C : LanguageClass X} (hU : UUS C) : hfin C ≤ NBDim C + 1 := by
  rw [Results.lemma_4_8 hU]
  exact Results.lemma_4_7 C

/-- UB12. The bound of Theorem 1.2 implies the threshold of Theorem 5.16 at
privacy level `δ/2`, for `c' ≤ c`, `1 ≤ D` and `h ≤ D + 1`. -/
theorem threshold_of_theorem_1_2 : ∃ K : ℝ, 0 < K ∧
    ∀ (c c' h D : ℕ), c' ≤ c → 1 ≤ D → h ≤ D + 1 →
    ∀ ε δ : ℝ, 0 < ε → ε < 1 → 0 < δ → δ < 1 → ∀ n : ℕ,
      (c : ℝ) + K * ((D : ℝ) * 2 ^ D / ε) * ((D : ℝ) + Real.logb 2 (1 / (ε * δ))) ≤ n →
      (c' : ℝ) + 8 * h * (2 ^ D + 1) / ε *
          max (Real.log (2 * (2 ^ D + 1) / ε)) (Real.log ((2 ^ D + 1) / (δ / 2)) + ε / 4) ≤ n := by
  refine ⟨96, by norm_num, ?_⟩
  intro c c' h D hcc hD hhD ε δ hε hε1 hδ hδ1 n hn
  have hP : (1 : ℝ) ≤ 2 ^ D := one_le_pow₀ (by norm_num)
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hl7 : Real.log 2 ≤ 0.7 := by have := Real.log_two_lt_d9; linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hDl : (D : ℝ) * Real.log 2 ≤ 0.7 * D := by nlinarith
  have hεδ : 0 < ε * δ := mul_pos hε hδ
  have hεδε : ε * δ ≤ ε := mul_le_of_le_one_right hε.le hδ1.le
  have hεδδ : ε * δ ≤ δ := mul_le_of_le_one_left hδ.le hε1.le
  have h1e : 1 ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
  have h1d : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
  have h1ed : 1 ≤ 1 / (ε * δ) := by rw [le_div_iff₀ hεδ]; nlinarith
  have hL : 0 ≤ Real.logb 2 (1 / (ε * δ)) := Real.logb_nonneg (by norm_num) h1ed
  have hLe : Real.log (1 / ε) ≤ Real.logb 2 (1 / (ε * δ)) :=
    (log_le_logb_two h1e).trans (Real.logb_le_logb_of_le (by norm_num) (by linarith)
      (one_div_le_one_div_of_le hεδ hεδε))
  have hLd : Real.log (1 / δ) ≤ Real.logb 2 (1 / (ε * δ)) :=
    (log_le_logb_two h1d).trans (Real.logb_le_logb_of_le (by norm_num) (by linarith)
      (one_div_le_one_div_of_le hεδ hεδδ))
  have hlogP : Real.log (2 ^ D) = D * Real.log 2 := Real.log_pow 2 D
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have e2 : Real.log (2 * (2 ^ D + 1)) ≤ Real.log (4 * 2 ^ D) :=
    Real.log_le_log (by positivity) (by linarith)
  have e3 : Real.log (4 * 2 ^ D) = 2 * Real.log 2 + D * Real.log 2 := by
    rw [Real.log_mul (by norm_num) (by positivity), h4, hlogP]
  have hM1 : Real.log (2 * (2 ^ D + 1) / ε) ≤
      3 * ((D : ℝ) + Real.logb 2 (1 / (ε * δ))) := by
    have e1 : Real.log (2 * (2 ^ D + 1) / ε) =
        Real.log (2 * (2 ^ D + 1)) + Real.log (1 / ε) := by
      rw [div_eq_mul_one_div, Real.log_mul (by positivity) (one_div_pos.2 hε).ne']
    linarith
  have hM2 : Real.log ((2 ^ D + 1) / (δ / 2)) + ε / 4 ≤
      3 * ((D : ℝ) + Real.logb 2 (1 / (ε * δ))) := by
    have e1 : Real.log ((2 ^ D + 1) / (δ / 2)) =
        Real.log (2 * (2 ^ D + 1)) + Real.log (1 / δ) := by
      rw [show ((2 : ℝ) ^ D + 1) / (δ / 2) = 2 * (2 ^ D + 1) * (1 / δ) by
        rw [div_div_eq_mul_div]; ring]
      rw [Real.log_mul (by positivity) (one_div_pos.2 hδ).ne']
    linarith
  have hM := max_le hM1 hM2
  have hMnn : 0 ≤ max (Real.log (2 * (2 ^ D + 1) / ε)) (Real.log ((2 ^ D + 1) / (δ / 2)) + ε / 4) :=
    le_max_of_le_left (Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith))
  have hA : 8 * (h : ℝ) * (2 ^ D + 1) / ε ≤ 32 * ((D : ℝ) * 2 ^ D / ε) := by
    have hh2 : (h : ℝ) ≤ 2 * D := by
      have : (h : ℝ) ≤ D + 1 := by exact_mod_cast hhD
      linarith
    have hp2 : (2 : ℝ) ^ D + 1 ≤ 2 * 2 ^ D := by linarith
    have hmul : (h : ℝ) * (2 ^ D + 1) ≤ (2 * D) * (2 * 2 ^ D) :=
      mul_le_mul hh2 hp2 (by positivity) (by positivity)
    have : 8 * (h : ℝ) * (2 ^ D + 1) ≤ 32 * ((D : ℝ) * 2 ^ D) := by linarith
    calc 8 * (h : ℝ) * (2 ^ D + 1) / ε ≤ 32 * ((D : ℝ) * 2 ^ D) / ε :=
          (div_le_div_iff_of_pos_right hε).2 this
      _ = 32 * ((D : ℝ) * 2 ^ D / ε) := by ring
  have hprod := mul_le_mul hA hM hMnn (by positivity)
  have hc' : (c' : ℝ) ≤ c := by exact_mod_cast hcc
  linarith

/-- UB13 (Theorem 1.2). -/
theorem private_generator_exists : ∃ K : ℝ, 0 < K ∧
    ∀ {X : Type u} [Countable X] (C : LanguageClass X), C.Nonempty → UUS C →
    ∀ (c D : ℕ), CDimLT C c → NBDim C = D →
    ∀ ε δ : ℝ, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
    ∀ n : ℕ, (c : ℝ) + K * ((D : ℝ) * 2 ^ D / ε) * ((D : ℝ) + Real.logb 2 (1 / (ε * δ))) ≤ n →
      ∃ A : SetMechanism X n, IsPrivate ε δ A ∧ IsUniformGenerator C n A := by
  obtain ⟨K, hK, hthr⟩ := threshold_of_theorem_1_2
  refine ⟨K, hK, ?_⟩
  intro X _ C hne hU c D hcC hD ε δ hε hε1 hδ hδ1 n hn
  by_cases hinf : (⋂₀ C).Infinite
  · obtain ⟨A, hp, hA⟩ := Results.private_generator_of_infinite_intersection hne hU hinf n hδ
    exact ⟨A, hp.mono hε.le le_rfl, hA⟩
  have hfin0 : (⋂₀ C).Finite := Set.not_infinite.1 hinf
  obtain ⟨c', hc'⟩ := hasFiniteClosureDimension_iff_exists_cdimLT'.2 ⟨c, hcC⟩
  have hcc : c' ≤ c := by
    rcases hc'.2 with h0 | ⟨T, hT, hTV, hTfin⟩
    · omega
    · by_contra hlt
      exact hcC T (by omega) hTV hTfin
  have hhD : hfin C ≤ NBDim C + 1 := hfin_le_NBDim_add_one hU
  rw [hD] at hhD
  have hhtop : hfin C ≠ ⊤ :=
    ne_top_of_le_ne_top (by exact_mod_cast ENat.coe_ne_top (D + 1)) hhD
  obtain ⟨h, hh⟩ := ENat.ne_top_iff_exists.1 hhtop
  have hhD' : h ≤ D + 1 := by
    rw [← hh] at hhD
    exact_mod_cast hhD
  have hD1 : 1 ≤ D := by
    have := one_le_NBDimK hne hU ⊤
    change 1 ≤ NBDim C at this
    rw [hD] at this
    exact_mod_cast this
  have hm := hthr c c' h D hcc hD1 hhD' ε δ hε hε1 hδ hδ1 n hn
  obtain ⟨A₀, hp₀, hinf₀, hutil⟩ := selection_exists hne hU hc' hfin0 hh.symm hD hε hε1
    (by positivity) (by linarith) n hm n
  obtain ⟨κ, B, hκ, hBlaw, hgood, hpB⟩ :=
    exclusion_exists A₀ (by positivity) hp₀ hinf₀ (η := δ / 2) (by positivity)
  refine ⟨B, by rwa [add_halves] at hpB, ?_⟩
  intro L hL S hinj hSL
  have hcard : n ≤ (sequenceSample S).card := (sequenceSample_card_of_injective S hinj).ge
  have hG1 := hutil S ⟨L, hL, hSL⟩ hcard
  have hcoreL : commonCore C (sequenceSample S) ⊆ L :=
    commonCore_subset_of_mem_versionSpace (show L ∈ versionSpace C (sequenceSample S) from
      ⟨hL, by rw [coe_sequenceSample]; exact hSL⟩)
  haveI := A₀.prob S
  have hGc : A₀.law S {Z | Z.Infinite ∧ Z ⊆ commonCore C (sequenceSample S)}ᶜ = 0 :=
    (prob_compl_eq_zero_iff (measurableSet_infinite_subset _)).2 hG1
  have hae : {Z : Set X | Z.Infinite ∧ Z ⊆ commonCore C (sequenceSample S)} ∈
      ae (A₀.law S) := mem_ae_iff.2 hGc
  rw [hBlaw S, Measure.bind_apply (measurableSet_infinite_subset _)
    (κ S).measurable.aemeasurable]
  have heq : ∫⁻ K, κ S K {Z | Z.Infinite ∧ Z ⊆ L \ Set.range S} ∂(A₀.law S) =
      ∫⁻ _, 1 ∂(A₀.law S) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with K hK
    haveI := hκ S
    apply le_antisymm prob_le_one
    calc (1 : ℝ≥0∞) = κ S K {Z | Z.Infinite ∧ Z ⊆ K \ Set.range S} := (hgood S K hK.1).symm
      _ ≤ κ S K {Z | Z.Infinite ∧ Z ⊆ L \ Set.range S} := by
          refine measure_mono fun Z hZ => ?_
          exact ⟨hZ.1, hZ.2.trans (Set.diff_subset_diff_left (hK.2.trans hcoreL))⟩
  rw [heq, lintegral_const, measure_univ, one_mul]

/-- UB14. For fixed `a, b`, `a + b log₂(2n²) ≤ n` for all large `n`. -/
theorem eventually_add_mul_logb_le (a b : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → a + b * Real.logb 2 (2 * (n : ℝ) ^ 2) ≤ n := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set K : ℝ := 2 * |b| / Real.log 2 with hK
  have hK0 : 0 ≤ K := by positivity
  have hK1 : 0 < K + 1 := by linarith
  have h1 : ∀ᶠ x : ℝ in atTop, ‖Real.log x‖ ≤ (1 / (2 * (K + 1))) * ‖x‖ :=
    Real.isLittleO_log_id_atTop.bound (by positivity)
  have h2 : ∀ᶠ n : ℕ in atTop, ‖Real.log n‖ ≤ (1 / (2 * (K + 1))) * ‖(n : ℝ)‖ :=
    tendsto_natCast_atTop_atTop.eventually h1
  have h3 : ∀ᶠ n : ℕ in atTop, 2 * (|a| + |b| + 1) ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h2.and h3)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hlog, hbig⟩ := hN n hn
  have hnpos : (0 : ℝ) < n := by linarith [abs_nonneg a, abs_nonneg b]
  have hlogb : Real.logb 2 (2 * (n : ℝ) ^ 2) = 1 + 2 * Real.log n / Real.log 2 := by
    rw [Real.logb, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    field_simp
    push_cast
    ring
  rw [hlogb]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hnpos] at hlog
  have e1 : b * (1 + 2 * Real.log n / Real.log 2) ≤ |b| + K * |Real.log n| := by
    have : b * (2 * Real.log n / Real.log 2) ≤ K * |Real.log n| := by
      calc b * (2 * Real.log n / Real.log 2) ≤ |b * (2 * Real.log n / Real.log 2)| :=
            le_abs_self _
        _ = K * |Real.log n| := by
          rw [hK, abs_mul, abs_div, abs_mul, abs_of_pos hl2, abs_two]
          ring
    nlinarith [le_abs_self b]
  have e2 : K * |Real.log n| ≤ n / 2 := by
    calc K * |Real.log n| ≤ K * (1 / (2 * (K + 1)) * n) := mul_le_mul_of_nonneg_left hlog hK0
      _ = n / 2 * (K / (K + 1)) := by field_simp
      _ ≤ n / 2 * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one hK1).2 (by linarith)) (by positivity)
      _ = n / 2 := mul_one _
  linarith [le_abs_self a]

/-- UB15 (Theorem 1.1, ⇐). -/
theorem privatelyUniformlyGeneratable_of_finite_dims [Countable X] {C : LanguageClass X}
    (hne : C.Nonempty) (hU : UUS C) (hCD : HasFiniteClosureDimension C) (hD : NBDim C ≠ ⊤) :
    PrivatelyUniformlyGeneratable C := by
  classical
  obtain ⟨K, hK, hgen⟩ := private_generator_exists.{u}
  obtain ⟨c, hc⟩ := hasFiniteClosureDimension_iff_exists_cdimLT'.1 hCD
  obtain ⟨D, hDD⟩ := ENat.ne_top_iff_exists.1 hD
  obtain ⟨N, hN⟩ := eventually_add_mul_logb_le
    ((c : ℝ) + K * ((D : ℝ) * 2 ^ D / (1 / 2)) * D) (K * ((D : ℝ) * 2 ^ D / (1 / 2)))
  have hex : ∀ n : ℕ, max N 2 ≤ n → ∃ A : SetMechanism X n,
      IsPrivate (1 / 2) (1 / (n : ℝ) ^ 2) A ∧ IsUniformGenerator C n A := by
    intro n hn
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    refine hgen C hne hU c D hc hDD.symm (1 / 2) (1 / (n : ℝ) ^ 2) (by norm_num) (by norm_num)
      (by positivity) ?_ n ?_
    · rw [div_lt_one (by positivity)]
      nlinarith
    · have h1 := hN n (le_of_max_le_left hn)
      have he : 1 / (1 / 2 * (1 / (n : ℝ) ^ 2)) = 2 * (n : ℝ) ^ 2 := by
        field_simp
      rw [he]
      calc _ = (c : ℝ) + K * ((D : ℝ) * 2 ^ D / (1 / 2)) * D +
            K * ((D : ℝ) * 2 ^ D / (1 / 2)) * Real.logb 2 (2 * (n : ℝ) ^ 2) := by ring
        _ ≤ n := h1
  let A : (n : ℕ) → SetMechanism X n := fun n =>
    if h : max N 2 ≤ n then Classical.choose (hex n h)
    else ⟨fun _ => Measure.dirac Set.univ, fun _ => inferInstance⟩
  have hAeq : ∀ n (hn : max N 2 ≤ n), A n = Classical.choose (hex n hn) :=
    fun n hn => dif_pos hn
  refine ⟨max N 2, le_trans (by norm_num) (le_max_right _ _), A, fun n => 1 / (n : ℝ) ^ 2,
    fun n => by positivity, ?_, fun n hn => ?_⟩
  · have : (fun n : ℕ => (n : ℝ) * (1 / (n : ℝ) ^ 2)) =ᶠ[atTop] fun n : ℕ => 1 / (n : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      field_simp
    rw [tendsto_congr' this]
    exact tendsto_one_div_atTop_nhds_zero_nat
  · obtain ⟨hp, hg⟩ := Classical.choose_spec (hex n hn)
    rw [hAeq n hn]
    exact ⟨hp.mono (by norm_num) le_rfl, hg⟩

end GenLimit.PrivateUniformGeneration
