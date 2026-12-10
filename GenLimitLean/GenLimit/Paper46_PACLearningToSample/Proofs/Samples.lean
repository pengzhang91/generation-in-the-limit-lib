import GenLimit.Paper46_PACLearningToSample.Proofs.Uniform

/-!
# P46 proofs: i.i.d. samples (blueprint SA1–SA7)

Claim 3.3, Lemmas 6.13 and 6.14, and Remark 1 without conditioning. The
general steps are in the library: subadditivity of total variation over
i.i.d. samples (SA1, `Support.TotalVariation.tvDist_samples_le`, restated as
`tvDist_samples_le'` in `Proofs/TV`), the exponential bound for "all draws in a
set" (SA3) and the expected count of a value in `n` draws (SA6) in
`Support.DiscreteSampleEstimates`.
-/

namespace GenLimit.PACLearningToSample.Proofs

open GenLimit.DiscreteIID GenLimit.PACLearningToSample
open scoped ENNReal NNReal

noncomputable section

universe u

variable {α : Type u}

/-- SA2 (`claim_3_3`). -/
theorem claim_3_3' [DecidableEq α] [Inhabited α] (L g : Finset α) (hg : g.Nonempty) (D : PMF α)
    (η β : ℝ) (hD : tvDist D (uniformOn g) ≤ η) (hβ : ((L ∩ g).card : ℝ) ≤ β * g.card)
    (N : ℕ) : 1 - N * β - N * η ≤ probability (samples D N) {S | ∀ x ∈ S, x ∉ L} := by
  have hc : (0 : ℝ) < g.card := by exact_mod_cast hg.card_pos
  have hDc : 1 - β - η ≤ probability D (↑L)ᶜ := by
    have h1 := probability_sub_le_tvDist (uniformOn g) D (↑L)ᶜ
    rw [tvDist_comm'] at h1
    have h2 : probability (uniformOn g) (↑L)ᶜ = 1 - ((L ∩ g).card : ℝ) / g.card := by
      rw [probability_compl, probability_uniformOn_finset g L hg, Finset.inter_comm]
    have h3 : ((L ∩ g).card : ℝ) / g.card ≤ β := by rw [div_le_iff₀ hc]; exact hβ
    linarith
  have hall : probability (samples D N) {S | ∀ x ∈ S, x ∉ L} = (probability D (↑L)ᶜ) ^ N := by
    unfold probability
    rw [← ENNReal.toReal_pow, ← samples_all]
    rfl
  rw [hall]
  set P := probability D (↑L)ᶜ with hPdef
  have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ P - 1 by linarith [probability_nonneg D (↑L)ᶜ]) N
  rw [add_sub_cancel] at hbern
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have : (N : ℝ) * (-β - η) ≤ N * (P - 1) := mul_le_mul_of_nonneg_left (by linarith) hN0
  nlinarith

/-- Union bound over a finite class: draws all landing in a set of
probability at most `1 − ε` attached to a bad concept. -/
theorem union_bound_exp [Fintype α] (C : Set (Concept α)) (p : PMF α) (bad : Concept α → Prop)
    (A : Concept α → Set α) (ε : ℝ) (hA : ∀ f ∈ C, bad f → probability p (A f) ≤ 1 - ε)
    (N : ℕ) :
    probability (samples p N) {S | ∃ f ∈ C, bad f ∧ ∀ x ∈ S, x ∈ A f} ≤
      C.ncard * Real.exp (-(ε * N)) := by
  classical
  have hCfin : C.Finite := Set.toFinite C
  set T := (hCfin.toFinset.filter fun f => bad f) with hT
  have hsub : {S | ∃ f ∈ C, bad f ∧ ∀ x ∈ S, x ∈ A f} ⊆
      ⋃ f ∈ T, {S : List α | ∀ x ∈ S, x ∈ A f} := by
    rintro S ⟨f, hf, hb, hall⟩
    simp only [Set.mem_iUnion]
    refine ⟨f, ?_, hall⟩
    simp only [T, Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨hf, hb⟩
  have hTcard : (T.card : ℝ) ≤ C.ncard := by
    rw [Set.ncard_eq_toFinset_card C hCfin]
    exact_mod_cast Finset.card_filter_le _ _
  calc _ ≤ probability (samples p N) (⋃ f ∈ T, {S : List α | ∀ x ∈ S, x ∈ A f}) :=
        probability_mono _ hsub
    _ ≤ ∑ f ∈ T, probability (samples p N) {S : List α | ∀ x ∈ S, x ∈ A f} :=
        probability_biUnion_le _ _ _
    _ ≤ ∑ _f ∈ T, Real.exp (-(ε * N)) := by
        apply Finset.sum_le_sum
        intro f hf
        simp only [T, Finset.mem_filter, Set.Finite.mem_toFinset] at hf
        exact probability_all_mem_le_exp p (A f) ε (hA f hf.1 hf.2) N
    _ = T.card * Real.exp (-(ε * N)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ C.ncard * Real.exp (-(ε * N)) :=
        mul_le_mul_of_nonneg_right hTcard (Real.exp_pos _).le

/-- SA4 (`lemma_6_13`). -/
theorem lemma_6_13' [Fintype α] [Inhabited α] (C : Set (Concept α)) (L : Finset α)
    (_hL : L.Nonempty) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (N : ℕ)
    (hN : (1 / ε) * Real.log (C.ncard / δ) ≤ N) :
    probability (samples (uniformOn L) N)
      {S | ∃ f ∈ C, (∀ x ∈ S, f x = true) ∧
        probability (uniformOn L) {x | f x = true} < 1 - ε} ≤ δ := by
  have h := union_bound_exp C (uniformOn L)
    (fun f => probability (uniformOn L) {x | f x = true} < 1 - ε)
    (fun f => {x | f x = true}) ε (fun f _ hb => hb.le) N
  refine le_trans (le_of_eq_of_le ?_ h) (mul_exp_le_of_log_le _ ε δ hε hδ N hN)
  congr 1
  ext S
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨f, hf, hall, hlt⟩; exact ⟨f, hf, hlt, hall⟩
  · rintro ⟨f, hf, hlt, hall⟩; exact ⟨f, hf, hall, hlt⟩

/-- SA5 (`lemma_6_14`). -/
theorem lemma_6_14' [Fintype α] [Inhabited α] (C : Set (Concept α)) (g : Finset α)
    (hg : g.Nonempty) (D : PMF α) (c δ : ℝ) (hc : 0 < c) (hδ : 0 < δ) (N : ℕ)
    (hN : (1 / c) * Real.log (2 * C.ncard / δ) ≤ N) (hD : tvDist D (uniformOn g) ≤ δ / (2 * N)) :
    probability (samples D N)
      {S | ∃ f ∈ C, (∀ x ∈ S, f x = false) ∧
        c * mass g < mass (g.filter fun x => f x = true)} ≤ δ := by
  classical
  have hgc : (0 : ℝ) < g.card := by exact_mod_cast hg.card_pos
  have hα : (0 : ℝ) < Fintype.card α := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨hg.choose⟩
  set B : Set (List α) := {S | ∃ f ∈ C, (∀ x ∈ S, f x = false) ∧
    c * mass g < mass (g.filter fun x => f x = true)} with hB
  -- the event under the ideal law `U_g`
  have hideal : probability (samples (uniformOn g) N) B ≤ C.ncard * Real.exp (-(c * N)) := by
    have h := union_bound_exp C (uniformOn g)
      (fun f => c * mass g < mass (g.filter fun x => f x = true))
      (fun f => {x | f x = false}) c ?_ N
    · refine le_trans (le_of_eq ?_) h
      congr 1
      ext S
      simp only [hB, Set.mem_setOf_eq]
      constructor
      · rintro ⟨f, hf, hall, hlt⟩; exact ⟨f, hf, hlt, hall⟩
      · rintro ⟨f, hf, hlt, hall⟩; exact ⟨f, hf, hall, hlt⟩
    · intro f _ hlt
      have hm : c * (g.card : ℝ) < (g.filter fun x => f x = true).card := by
        unfold mass at hlt
        rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hα] at hlt
        exact hlt
      have hsplit : ((g.filter fun x => f x = false).card : ℝ) =
          g.card - (g.filter fun x => f x = true).card := by
        have := Finset.filter_card_add_filter_neg_card_eq_card (s := g) (fun x => f x = true)
        have e : (g.filter fun x => ¬ f x = true) = g.filter fun x => f x = false := by
          congr 1; ext x; simp
        rw [e] at this
        rw [← this]; push_cast; ring
      rw [probability_uniformOn g hg]
      have e2 : (g.filter (· ∈ {x | f x = false})) = g.filter fun x => f x = false := by
        congr 1
      rw [e2, hsplit, sub_div, div_self hgc.ne']
      have : c < ((g.filter fun x => f x = true).card : ℝ) / g.card := by
        rw [lt_div_iff₀ hgc]; linarith
      linarith
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · -- no draws: the bound forces `δ ≥ 2|C|`
    subst hN0
    rcases Nat.eq_zero_or_pos C.ncard with h0 | hpos
    · have hCe : C = ∅ := (Set.ncard_eq_zero (Set.toFinite C)).mp h0
      have : B = ∅ := by ext S; simp [hB, hCe]
      rw [this]
      unfold probability
      simp
      exact hδ.le
    · have hl : Real.log (2 * C.ncard / δ) ≤ 0 := by
        have := mul_le_mul_of_nonneg_left hN hc.le
        rw [← mul_assoc, mul_one_div_cancel hc.ne', one_mul] at this
        simpa using this
      have hpos' : (0 : ℝ) < 2 * C.ncard / δ := by positivity
      have hle1 : 2 * (C.ncard : ℝ) / δ ≤ 1 := by
        by_contra h
        push_neg at h
        linarith [Real.log_pos h]
      have : (1 : ℝ) ≤ C.ncard := by exact_mod_cast hpos
      rw [div_le_one hδ] at hle1
      linarith [probability_le_one (samples D 0) B]
  · have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
    have htv : tvDist (samples D N) (samples (uniformOn g) N) ≤ δ / 2 := by
      refine (tvDist_samples_le' D (uniformOn g) N).trans ?_
      calc (N : ℝ) * tvDist D (uniformOn g) ≤ N * (δ / (2 * N)) :=
            mul_le_mul_of_nonneg_left hD hNr.le
        _ = δ / 2 := by field_simp
    have h1 := probability_sub_le_tvDist (samples D N) (samples (uniformOn g) N) B
    have h2 : (C.ncard : ℝ) * Real.exp (-(c * N)) ≤ δ / 2 := by
      apply mul_exp_le_of_log_le _ c (δ / 2) hc (by linarith) N
      rw [show (C.ncard : ℝ) / (δ / 2) = 2 * C.ncard / δ by field_simp]
      exact hN
    linarith

/-- The empirical distribution of a nonempty sample (the same function as
`Results.empirical`, which is stated after this file). -/
def empiricalLaw [Inhabited α] : List α → PMF α
  | [] => PMF.pure default
  | x :: xs => PMF.ofMultiset ((x :: xs : List α) : Multiset α) (by simp)

/-- SA7 (`remark_1_unconditional`). -/
theorem remark_1_unconditional' [Inhabited α] (p : PMF α) (N : ℕ) :
    (samples p (N + 1)).bind empiricalLaw = p := by
  classical
  ext y
  rw [PMF.bind_apply]
  have hterm : ∀ xs, samples p (N + 1) xs * empiricalLaw xs y =
      samples p (N + 1) xs * ((xs.count y : ℝ≥0∞) / ((N + 1 : ℕ) : ℝ≥0∞)) := by
    intro xs
    by_cases h : samples p (N + 1) xs = 0
    · simp [h]
    · have hmem : xs ∈ (samples p (N + 1)).support := (PMF.mem_support_iff _ _).mpr h
      have hlen := ((samples_support _ _ _).mp hmem).1
      cases xs with
      | nil => simp at hlen
      | cons x xs =>
        congr 1
        rw [empiricalLaw, PMF.ofMultiset_apply, Multiset.coe_count, Multiset.coe_card, hlen]
  simp_rw [hterm, div_eq_mul_inv, ← mul_assoc]
  rw [ENNReal.tsum_mul_right, tsum_samples_count]
  rw [mul_comm, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

end

end GenLimit.PACLearningToSample.Proofs
