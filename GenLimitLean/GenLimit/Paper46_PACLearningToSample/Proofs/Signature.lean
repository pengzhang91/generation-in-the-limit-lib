import GenLimit.Paper46_PACLearningToSample.Proofs.Uniform

/-!
# P46 proofs: Lemma 6.21 and the cores of Theorem 6.20 (blueprint SG1–SG12)
-/

namespace GenLimit.PACLearningToSample.Proofs

open GenLimit.DiscreteIID GenLimit.PACLearningToSample
open scoped ENNReal NNReal

noncomputable section

variable {k ℓ d r : ℕ}

/-- SG1. -/
theorem card_sigPoint : Fintype.card (SigPoint k ℓ d r) = 2 ^ (k + ℓ + d + (r + 1)) := by
  simp [SigPoint, Fintype.card_prod, pow_add, mul_assoc]

/-- SG2 (`lemma_6_21_valid`). -/
theorem lemma_6_21_valid' (S : UniqueSignatureScheme k ℓ d r) (p : Bits k) (s : Bits r)
    (h : S.pk s = p) :
    sigLang S p s = sigV S p ∧
      Set.BijOn (fun m => (p, m, S.sign m s, zeroTag r)) Set.univ ↑(sigLang S p s) ∧
      (sigLang S p s).card = 2 ^ ℓ := by
  classical
  subst h
  have hlang : sigLang S (S.pk s) s = sigV S (S.pk s) := by
    ext x
    simp [sigLang, lang, sigConcept, sigV, inV, inW]
  have hinj : Function.Injective (fun m : Bits ℓ => (S.pk s, m, S.sign m s, zeroTag r)) := by
    intro m m' hm
    simp only [Prod.mk.injEq] at hm
    exact hm.2.1
  have hbij : Set.BijOn (fun m => (S.pk s, m, S.sign m s, zeroTag r)) Set.univ
      ↑(sigLang S (S.pk s) s) := by
    refine ⟨?_, hinj.injOn, ?_⟩
    · intro m _
      rw [hlang]
      simp [sigV, inV, S.correct]
    · rintro ⟨a, m, σ, t⟩ hx
      rw [hlang] at hx
      simp only [sigV, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx
      obtain ⟨h1, h2, h3⟩ := hx
      simp only at h1 h2 h3
      subst h1
      have hσ := S.unique s m σ h2
      subst hσ
      subst h3
      exact ⟨m, Set.mem_univ _, rfl⟩
  have himg : sigLang S (S.pk s) s =
      Finset.univ.image (fun m : Bits ℓ => (S.pk s, m, S.sign m s, zeroTag r)) := by
    apply Finset.coe_injective
    rw [Finset.coe_image, Finset.coe_univ, hbij.image_eq]
  refine ⟨hlang, hbij, ?_⟩
  rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  simp

/-- SG3 (`lemma_6_21_invalid`). -/
theorem lemma_6_21_invalid' (S : UniqueSignatureScheme k ℓ d r) (p : Bits k) (s : Bits r)
    (h : S.pk s ≠ p) :
    Set.BijOn
        (fun md : Bits ℓ × Bits d =>
          if S.vrfy md.1 p md.2 then (p, md.1, md.2, zeroTag r) else (p, md.1, md.2, oneTag s))
        Set.univ ↑(sigLang S p s) ∧
      (sigLang S p s).card = 2 ^ (ℓ + d) := by
  classical
  set f := fun md : Bits ℓ × Bits d =>
    if S.vrfy md.1 p md.2 then (p, md.1, md.2, zeroTag r) else (p, md.1, md.2, oneTag s) with hf
  have hinj : Function.Injective f := by
    rintro ⟨m, σ⟩ ⟨m', σ'⟩ hmd
    have h1 := congrArg (fun x : SigPoint k ℓ d r => (x.2.1, x.2.2.1)) hmd
    by_cases hv : S.vrfy m p σ <;> by_cases hv' : S.vrfy m' p σ' <;>
      simp [f, hv, hv'] at h1 <;> simp [h1]
  have hbij : Set.BijOn f Set.univ ↑(sigLang S p s) := by
    refine ⟨?_, hinj.injOn, ?_⟩
    · rintro ⟨m, σ⟩ _
      by_cases hv : S.vrfy m p σ
      · simp [f, hv, sigLang, lang, sigConcept, inV]
      · simp [f, hv, sigLang, lang, sigConcept, inW, h]
    · rintro ⟨a, m, σ, t⟩ hx
      simp only [sigLang, lang, sigConcept, Finset.coe_filter, Finset.mem_univ, true_and,
        Set.mem_setOf_eq, decide_eq_true_eq] at hx
      refine ⟨(m, σ), Set.mem_univ _, ?_⟩
      rcases hx with ⟨h1, h2, h3⟩ | ⟨-, h1, h2, h3⟩
      · simp only at h1 h2 h3
        subst h1 h3
        simp [f, h2]
      · simp only at h1 h2 h3
        subst h1 h3
        simp [f, h2]
  have himg : sigLang S p s = Finset.univ.image f := by
    apply Finset.coe_injective
    rw [Finset.coe_image, Finset.coe_univ, hbij.image_eq]
  refine ⟨hbij, ?_⟩
  rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  simp [pow_add]

/-- SG4 (`sigLang_inter`). -/
theorem sigLang_inter' (S : UniqueSignatureScheme k ℓ d r) (p : Bits k) (s s' : Bits r)
    (h : s ≠ s') : sigLang S p s ∩ sigLang S p s' = sigV S p := by
  classical
  ext x
  simp only [sigLang, lang, sigConcept, sigV, Finset.mem_inter, Finset.mem_filter,
    Finset.mem_univ, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨h1 | h1, h2 | h2⟩
    · exact h1
    · exact h1
    · exact h2
    · exfalso
      apply h
      have e := congrArg Fin.tail (h1.2.2.2.symm.trans h2.2.2.2)
      simpa [oneTag] using e
  · intro hv
    exact ⟨Or.inl hv, Or.inl hv⟩

/-- SG5 (`theorem_6_20_sampling_core`). -/
theorem theorem_6_20_sampling_core' (S : UniqueSignatureScheme k ℓ d r) (p : Bits k)
    (s : Bits r) :
    sigSampler S p s = uniformOn (sigLang S p s) ∧
      mass (sigLang S p s) =
        (if S.pk s = p then (2 : ℝ) ^ ℓ else 2 ^ (ℓ + d)) / 2 ^ (k + ℓ + d + (r + 1)) := by
  classical
  by_cases h : S.pk s = p
  · obtain ⟨-, hbij, hcard⟩ := lemma_6_21_valid' S p s h
    refine ⟨?_, ?_⟩
    · rw [sigSampler, if_pos h]
      apply map_uniformOfFintype_eq_uniformOn _ (Set.injective_iff_injOn_univ.mpr hbij.injOn)
      rw [← Set.image_univ, hbij.image_eq]
    · rw [if_pos h]
      unfold mass
      rw [hcard, card_sigPoint]
      push_cast
      ring
  · obtain ⟨hbij, hcard⟩ := lemma_6_21_invalid' S p s h
    refine ⟨?_, ?_⟩
    · rw [sigSampler, if_neg h]
      apply map_uniformOfFintype_eq_uniformOn _ (Set.injective_iff_injOn_univ.mpr hbij.injOn)
      rw [← Set.image_univ, hbij.image_eq]
    · rw [if_neg h]
      unfold mass
      rw [hcard, card_sigPoint]
      push_cast
      ring

/-- The labeling pattern of `f_{p,s}` on the data. -/
def sigPattern (S : UniqueSignatureScheme k ℓ d r) (data : List (SigPoint k ℓ d r × Bool))
    (q : Bits k × Bits r) : List Bool :=
  data.map fun e => sigConcept S q.1 q.2 e.1

/-- SG6: every pattern is all-zero, a `V_{p_i}` pattern or the pattern of
`(p_i, tail t_i)` for a data point `i`. -/
theorem sigPattern_mem (S : UniqueSignatureScheme k ℓ d r)
    (data : List (SigPoint k ℓ d r × Bool)) (q : Bits k × Bits r) :
    sigPattern S data q = data.map (fun _ => false) ∨
      (∃ e ∈ data, sigPattern S data q = data.map fun e' => decide (inV S e.1.1 e'.1)) ∨
      (∃ e ∈ data, sigPattern S data q = sigPattern S data (e.1.1, Fin.tail e.1.2.2.2)) := by
  sorry

/-- SG7 (`theorem_6_20_erm_core`). -/
theorem theorem_6_20_erm_core' (S : UniqueSignatureScheme k ℓ d r)
    (data : List (SigPoint k ℓ d r × Bool)) :
    ∃ cands : Finset (Bits k × Bits r), cands.card ≤ 2 * data.length + 1 ∧
      ∀ p s, ∃ q ∈ cands, ∀ e ∈ data, sigConcept S p s e.1 = sigConcept S q.1 q.2 e.1 := by
  sorry

/-- SG8: query bounds for `queryAll`. -/
theorem queryAll_uses {β : Type*} (qs : List (SQuery β)) (τ τ₀ : ℝ) (hτ : τ₀ ≤ τ)
    (hq : ∀ q ∈ qs, ∀ x b, |q x b| ≤ 1) (m : ℕ) (hm : qs.length ≤ m)
    (cont : List ℝ → SQProgram β) (hcont : ∀ vs, (cont vs).Uses (m - qs.length) τ₀) :
    (SQProgram.queryAll qs τ cont).Uses m τ₀ := by
  induction qs generalizing m cont with
  | nil => simpa [SQProgram.queryAll] using hcont []
  | cons q qs ih =>
    simp only [SQProgram.queryAll, SQProgram.Uses]
    simp only [List.length_cons] at hm
    refine ⟨by omega, hτ, hq q List.mem_cons_self, fun v => ?_⟩
    apply ih (fun q' hq' => hq q' (List.mem_cons_of_mem _ hq')) (m - 1) (by omega)
    intro vs
    have := hcont (v :: vs)
    simp only [List.length_cons] at this
    rwa [show m - 1 - qs.length = m - (qs.length + 1) by omega]

/-- SG9: running `queryAll`. -/
theorem queryAll_run {β : Type*} (qs : List (SQuery β)) (τ : ℝ) (cont : List ℝ → SQProgram β)
    (O : SQuery β → ℝ → ℝ) :
    (SQProgram.queryAll qs τ cont).run O = (cont (qs.map fun q => O q τ)).run O := by
  induction qs generalizing cont with
  | nil => rfl
  | cons q qs ih =>
    simp only [SQProgram.queryAll, SQProgram.run, List.map_cons]
    exact ih (fun vs => cont (O q τ :: vs))

/-- SG10: the expectations of the queries under a target `f_{p,s}`. -/
theorem expect_sq_queries (S : UniqueSignatureScheme k ℓ d r) (D : PMF (SigPoint k ℓ d r))
    (p : Bits k) (s : Bits r) :
    (∀ j : Fin k, expect D (fun x => sqQ j x (sigConcept S p s x)) =
        expect D (fun x => sqQ0 x (sigConcept S p s x)) * ind (p j)) ∧
      expect D (fun x => sqQ0 x (sigConcept S p s x)) =
        LiRamanTewari.predictionRisk D (sigConcept S p s) (fun _ => false) ∧
      expect D (fun x => sqQ0' x (sigConcept S p s x)) =
        LiRamanTewari.predictionRisk D (sigConcept S p s) (vConcept S p) ∧
      ∀ j : Fin r, expect D (fun x => sqQ' j x (sigConcept S p s x)) =
        expect D (fun x => sqQ0' x (sigConcept S p s x)) * ind (s j) := by
  sorry

/-- SG11 (`theorem_6_20_sq_core`). -/
theorem theorem_6_20_sq_core' (S : UniqueSignatureScheme k ℓ d r) (ε : ℝ) (hε : 0 < ε) :
    (sigSQProgram S ε).Uses (k + r + 2) (ε / 10) ∧
      ∀ (D : PMF (SigPoint k ℓ d r)) (p : Bits k) (s : Bits r)
        (O : SQuery (SigPoint k ℓ d r) → ℝ → ℝ), IsSTATOracle D (sigConcept S p s) O →
          LiRamanTewari.predictionRisk D (sigConcept S p s) ((sigSQProgram S ε).run O) ≤ ε := by
  sorry

/-- SG12 (`theorem_6_20_forger_core`). -/
theorem theorem_6_20_forger_core' (S : UniqueSignatureScheme k ℓ d r) (s : Bits r)
    (ms : List (Bits ℓ)) (μ : PMF (SigPoint k ℓ d r))
    (hμ : tvDist μ (uniformOn (sigLang S (S.pk s) s)) ≤ 1 / 4) :
    3 / 4 - (ms.length : ℝ) / 2 ^ ℓ ≤
      probability μ {z | ∃ m, m ∉ ms ∧ z = (S.pk s, m, S.sign m s, zeroTag r)} := by
  classical
  obtain ⟨hsamp, -⟩ := theorem_6_20_sampling_core' S (S.pk s) s
  set E := {z : SigPoint k ℓ d r | ∃ m, m ∉ ms ∧ z = (S.pk s, m, S.sign m s, zeroTag r)} with hE
  have h1 := abs_probability_sub_le_tvDist' μ (uniformOn (sigLang S (S.pk s) s)) E
  have hμ' := h1.trans hμ
  rw [← hsamp, sigSampler, if_pos rfl] at hμ'
  have hpre : (fun m : Bits ℓ => (S.pk s, m, S.sign m s, zeroTag r)) ⁻¹' E =
      ↑(Finset.univ \ ms.toFinset) := by
    ext m
    simp only [Set.mem_preimage, hE, Set.mem_setOf_eq, Finset.coe_sdiff, Finset.coe_univ,
      List.coe_toFinset, Set.mem_diff, Set.mem_univ, true_and]
    constructor
    · rintro ⟨m', hm', heq⟩
      simp only [Prod.mk.injEq] at heq
      rw [heq.2.1]
      exact hm'
    · intro hm
      exact ⟨m, hm, rfl⟩
  have hU : 1 - (ms.length : ℝ) / 2 ^ ℓ ≤ probability
      ((PMF.uniformOfFintype (Bits ℓ)).map fun m => (S.pk s, m, S.sign m s, zeroTag r)) E := by
    rw [LiRamanTewari.probability_map_preimage, hpre, ← mass_eq_probability']
    unfold mass
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Nat.cast_sub (Finset.card_le_univ _)]
    have hcard : (Fintype.card (Bits ℓ) : ℝ) = 2 ^ ℓ := by simp
    rw [hcard]
    have hlen : (ms.toFinset.card : ℝ) ≤ ms.length := by exact_mod_cast List.toFinset_card_le ms
    have hpos : (0 : ℝ) < 2 ^ ℓ := by positivity
    rw [sub_div, div_self hpos.ne']
    have : (ms.toFinset.card : ℝ) / 2 ^ ℓ ≤ ms.length / 2 ^ ℓ :=
      div_le_div_of_nonneg_right hlen hpos.le
    linarith
  linarith [(abs_le.mp hμ').1]

end

end GenLimit.PACLearningToSample.Proofs
