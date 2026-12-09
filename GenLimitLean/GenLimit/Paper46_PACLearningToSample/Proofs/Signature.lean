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

theorem sig_pos_fst (S : UniqueSignatureScheme k ℓ d r) (p : Bits k) (s : Bits r)
    (x : SigPoint k ℓ d r) (hx : sigConcept S p s x = true) : x.1 = p := by
  simp only [sigConcept, decide_eq_true_eq] at hx
  rcases hx with h | h
  · exact h.1
  · exact h.2.1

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
  classical
  obtain ⟨p, s⟩ := q
  by_cases hp : ∃ e ∈ data, e.1.1 = p
  · by_cases hW : ∃ e ∈ data, inW S p s e.1
    · obtain ⟨e, he, hWe⟩ := hW
      right; right
      refine ⟨e, he, ?_⟩
      have h1 : e.1.1 = p := hWe.2.1
      have h2 : Fin.tail e.1.2.2.2 = s := by rw [hWe.2.2.2]; simp [oneTag]
      rw [h1, h2]
    · push_neg at hW
      obtain ⟨e, he, hep⟩ := hp
      right; left
      refine ⟨e, he, ?_⟩
      unfold sigPattern
      apply List.map_congr_left
      intro e' he'
      simp only [sigConcept]
      rw [hep]
      exact decide_eq_decide.mpr (or_iff_left (hW e' he'))
  · push_neg at hp
    left
    unfold sigPattern
    apply List.map_congr_left
    intro e' he'
    cases h : sigConcept S p s e'.1
    · rfl
    · exact absurd (sig_pos_fst S p s e'.1 h) (hp e' he')

/-- SG7 (`theorem_6_20_erm_core`). -/
theorem theorem_6_20_erm_core' (S : UniqueSignatureScheme k ℓ d r)
    (data : List (SigPoint k ℓ d r × Bool)) :
    ∃ cands : Finset (Bits k × Bits r), cands.card ≤ 2 * data.length + 1 ∧
      ∀ p s, ∃ q ∈ cands, ∀ e ∈ data, sigConcept S p s e.1 = sigConcept S q.1 q.2 e.1 := by
  classical
  set pat := sigPattern S data with hpat
  set Z : Finset (List Bool) := ({data.map (fun _ => false)} ∪
      data.toFinset.image (fun e => data.map fun e' => decide (inV S e.1.1 e'.1))) ∪
      data.toFinset.image (fun e => sigPattern S data (e.1.1, Fin.tail e.1.2.2.2)) with hZdef
  have hZ : ∀ q, pat q ∈ Z := by
    intro q
    rcases sigPattern_mem S data q with h | ⟨e, he, h⟩ | ⟨e, he, h⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton.mpr h))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨e, List.mem_toFinset.mpr he, h.symm⟩))
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, List.mem_toFinset.mpr he, h.symm⟩)
  have hZcard : Z.card ≤ 2 * data.length + 1 := by
    have h1 := Finset.card_union_le ({data.map (fun _ => false)} ∪
      data.toFinset.image (fun e => data.map fun e' => decide (inV S e.1.1 e'.1)))
      (data.toFinset.image (fun e => sigPattern S data (e.1.1, Fin.tail e.1.2.2.2)))
    have h2 := Finset.card_union_le ({data.map (fun _ => false)} : Finset (List Bool))
      (data.toFinset.image (fun e => data.map fun e' => decide (inV S e.1.1 e'.1)))
    have h3 := (Finset.card_image_le (s := data.toFinset)
      (f := fun e => data.map fun e' => decide (inV S e.1.1 e'.1))).trans
      (List.toFinset_card_le data)
    have h4 := (Finset.card_image_le (s := data.toFinset)
      (f := fun e => sigPattern S data (e.1.1, Fin.tail e.1.2.2.2))).trans
      (List.toFinset_card_le data)
    rw [Finset.card_singleton] at h2
    rw [hZdef]
    omega
  let rep : List Bool → Bits k × Bits r := fun P =>
    if h : ∃ q, pat q = P then h.choose else default
  refine ⟨(Finset.univ.image pat).image rep, ?_, ?_⟩
  · calc ((Finset.univ.image pat).image rep).card ≤ (Finset.univ.image pat).card :=
          Finset.card_image_le
      _ ≤ Z.card := Finset.card_le_card (Finset.image_subset_iff.mpr fun q _ => hZ q)
      _ ≤ 2 * data.length + 1 := hZcard
  · intro p s
    refine ⟨rep (pat (p, s)),
      Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)), ?_⟩
    have hex : ∃ q, pat q = pat (p, s) := ⟨(p, s), rfl⟩
    have hrep : pat (rep (pat (p, s))) = pat (p, s) := by
      simp only [rep, dif_pos hex]
      exact hex.choose_spec
    intro e he
    exact (List.map_eq_map_iff.mp hrep e he).symm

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

theorem abs_ind_le (b : Bool) : |ind b| ≤ 1 := by
  cases b <;> simp [ind]

theorem expect_ind {β : Type*} (D : PMF β) (P : β → Bool) :
    expect D (fun x => ind (P x)) = probability D {x | P x = true} := by
  unfold expect
  rw [probability_eq_tsum]
  apply tsum_congr
  intro x
  cases h : P x <;> simp [ind, Set.indicator, h]

theorem expect_mul_const {β : Type*} (D : PMF β) (g h : β → ℝ) (c : ℝ)
    (hg : ∀ x, g x = h x * c) : expect D g = expect D h * c := by
  unfold expect
  simp_rw [hg, ← mul_assoc]
  exact tsum_mul_right

theorem sig_tag (S : UniqueSignatureScheme k ℓ d r) (p : Bits k) (s : Bits r)
    (x : SigPoint k ℓ d r) : (sigConcept S p s x && x.2.2.2 0) = decide (inW S p s x) := by
  by_cases hV : inV S p x
  · have hW : ¬ inW S p s x := by
      intro hW
      have h1 := hV.2.1
      have h2 := hW.2.2.1
      rw [h1] at h2
      exact Bool.noConfusion h2
    have hf : sigConcept S p s x = true := by
      simp only [sigConcept, decide_eq_true_eq]; exact Or.inl hV
    have ht : x.2.2.2 0 = false := by rw [hV.2.2]; rfl
    rw [hf, ht, Bool.true_and]
    exact (decide_eq_false hW).symm
  · by_cases hW : inW S p s x
    · have hf : sigConcept S p s x = true := by
        simp only [sigConcept, decide_eq_true_eq]; exact Or.inr hW
      have ht : x.2.2.2 0 = true := by rw [hW.2.2.2]; simp [oneTag]
      rw [hf, ht, Bool.true_and]
      exact (decide_eq_true hW).symm
    · have hf : sigConcept S p s x = false := by
        simp only [sigConcept, decide_eq_false_iff_not, not_or]; exact ⟨hV, hW⟩
      rw [hf, Bool.false_and]
      exact (decide_eq_false hW).symm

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
  refine ⟨fun j => ?_, ?_, ?_, fun j => ?_⟩
  · apply expect_mul_const
    intro x
    unfold sqQ sqQ0
    cases hf : sigConcept S p s x
    · simp [ind]
    · rw [sig_pos_fst S p s x hf]
      cases p j <;> simp [ind]
  · unfold sqQ0 LiRamanTewari.predictionRisk
    rw [expect_ind]
    congr 1
    ext x
    simp
  · unfold sqQ0' LiRamanTewari.predictionRisk
    rw [expect_ind]
    congr 1
    ext x
    simp only [Set.mem_setOf_eq]
    rw [sig_tag]
    simp only [decide_eq_true_eq, vConcept, sigConcept]
    constructor
    · intro hW hEq
      have hV : inV S p x := by
        have := hEq
        simp only [decide_eq_decide] at this
        exact this.mp (Or.inr hW)
      exact Bool.noConfusion (hV.2.1.symm.trans hW.2.2.1)
    · intro hne
      by_contra hW
      apply hne
      simp only [decide_eq_decide]
      constructor
      · rintro (h | h)
        · exact h
        · exact absurd h hW
      · exact Or.inl
  · apply expect_mul_const
    intro x
    unfold sqQ' sqQ0'
    have ht := sig_tag S p s x
    cases hfx : (sigConcept S p s x && x.2.2.2 0)
    · simp [ind]
    · rw [hfx] at ht
      have hW : inW S p s x := of_decide_eq_true ht.symm
      have hts : x.2.2.2 j.succ = s j := by rw [hW.2.2.2]; simp [oneTag]
      rw [hts]
      cases s j <;> simp [ind]

/-- Reading one bit from a tolerance-`ε/10` answer. -/
theorem read_bit (E v ε P : ℝ) (b : Bool) (hε : 0 < ε) (hE : E = P * ind b)
    (hP : 2 * ε / 5 < P) (hv : |E - v| ≤ ε / 10) : decide (ε / 5 ≤ v) = b := by
  have hv' := abs_le.mp hv
  cases b
  · simp [ind] at hE
    rw [hE] at hv'
    simp only [decide_eq_false_iff_not, not_le]
    linarith [hv'.1]
  · simp [ind] at hE
    rw [hE] at hv'
    simp only [decide_eq_true_eq]
    linarith [hv'.2]

theorem bitsOfAnswers_map (m : ℕ) (ε : ℝ) (g : Fin m → ℝ) :
    bitsOfAnswers m ε ((List.finRange m).map g) = fun j => decide (ε / 5 ≤ g j) := by
  funext j
  simp [bitsOfAnswers]

/-- SG11 (`theorem_6_20_sq_core`). -/
theorem theorem_6_20_sq_core' (S : UniqueSignatureScheme k ℓ d r) (ε : ℝ) (hε : 0 < ε) :
    (sigSQProgram S ε).Uses (k + r + 2) (ε / 10) ∧
      ∀ (D : PMF (SigPoint k ℓ d r)) (p : Bits k) (s : Bits r)
        (O : SQuery (SigPoint k ℓ d r) → ℝ → ℝ), IsSTATOracle D (sigConcept S p s) O →
          LiRamanTewari.predictionRisk D (sigConcept S p s) ((sigSQProgram S ε).run O) ≤ ε := by
  have hτ : (0 : ℝ) < ε / 10 := by positivity
  refine ⟨?_, ?_⟩
  · -- query bounds: 1 + k + 1 + r
    unfold sigSQProgram
    refine ⟨by omega, le_rfl, fun x b => abs_ind_le _, fun v => ?_⟩
    dsimp only
    split_ifs
    · trivial
    · apply queryAll_uses _ _ _ le_rfl (by
        intro q hq x b
        simp only [List.mem_map, List.mem_finRange, true_and] at hq
        obtain ⟨j, rfl⟩ := hq
        exact abs_ind_le _) (k + r + 2 - 1) (by simp; omega)
      intro vs
      simp only [List.length_map, List.length_finRange]
      refine ⟨by omega, le_rfl, fun x b => abs_ind_le _, fun v' => ?_⟩
      dsimp only
      split_ifs
      · trivial
      · apply queryAll_uses _ _ _ le_rfl (by
          intro q hq x b
          simp only [List.mem_map, List.mem_finRange, true_and] at hq
          obtain ⟨j, rfl⟩ := hq
          exact abs_ind_le _) (k + r + 2 - 1 - k - 1) (by simp; omega)
        intro ws
        trivial
  · intro D p s O hO
    obtain ⟨hq, h0, h0', hq'⟩ := expect_sq_queries S D p s
    have hO0 := hO sqQ0 (ε / 10) (fun x b => abs_ind_le _) hτ
    unfold sigSQProgram
    simp only [SQProgram.run]
    split_ifs with hv0
    · -- small positive mass: output `−1`
      simp only [SQProgram.run]
      rw [← h0]
      linarith [(abs_le.mp hO0).2]
    · push_neg at hv0
      have hP1 : 2 * ε / 5 < expect D (fun x => sqQ0 x (sigConcept S p s x)) := by
        linarith [(abs_le.mp hO0).1]
      rw [queryAll_run, List.map_map]
      have hp : bitsOfAnswers k ε ((List.finRange k).map ((fun q => O q (ε / 10)) ∘ sqQ)) = p := by
        rw [bitsOfAnswers_map]
        funext j
        exact read_bit _ _ ε _ (p j) hε (hq j) hP1
          (hO (sqQ j) (ε / 10) (fun x b => abs_ind_le _) hτ)
      simp only [SQProgram.run]
      rw [hp]
      have hO0' := hO sqQ0' (ε / 10) (fun x b => abs_ind_le _) hτ
      split_ifs with hv0'
      · simp only [SQProgram.run]
        rw [← h0']
        linarith [(abs_le.mp hO0').2]
      · push_neg at hv0'
        have hP2 : 2 * ε / 5 < expect D (fun x => sqQ0' x (sigConcept S p s x)) := by
          linarith [(abs_le.mp hO0').1]
        rw [queryAll_run, List.map_map]
        have hs : bitsOfAnswers r ε ((List.finRange r).map ((fun q => O q (ε / 10)) ∘ sqQ')) =
            s := by
          rw [bitsOfAnswers_map]
          funext j
          exact read_bit _ _ ε _ (s j) hε (hq' j) hP2
            (hO (sqQ' j) (ε / 10) (fun x b => abs_ind_le _) hτ)
        simp only [SQProgram.run]
        rw [hs]
        unfold LiRamanTewari.predictionRisk
        have : {x | sigConcept S p s x ≠ sigConcept S p s x} = (∅ : Set (SigPoint k ℓ d r)) := by
          ext x; simp
        rw [this]
        unfold probability
        simp
        exact hε.le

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
