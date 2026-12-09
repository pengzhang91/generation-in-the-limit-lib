import GenLimit.Paper45_PrivateUniformGeneration.Results.Supporting

/-!
# The lower bound (Corollary 6.8, Theorems 6.1, 1.3 and 1.1 (⇒))

Wang and Ye (arXiv:2611.00797v1), Sections 6.2–6.3, pp. 24–26. The
`Results.Overview` statements are wrappers around these. Only the results
that go through Lemmas 6.5 and 6.10 take the cited hypotheses
`Lemma64InteriorPoint` and `BNSV15Lemma69`.
-/

namespace GenLimit.PrivateUniformGeneration

open MeasureTheory Filter Topology GenLimit.Generic
open scoped ENNReal

universe u

variable {X : Type u}

/-- LB1 (Corollary 6.8). -/
theorem nbdim_le_two_pow {C : LanguageClass X} (hne : C.Nonempty) (hU : UUS C)
    (hh : hfin C ≠ ⊤) (h2 : NBDimK C 2 ≠ ⊤) :
    NBDim C ≤ ((2 ^ (NBDimK C 2).toNat - 1 : ℕ) : ℕ∞) := by
  sorry

/-- LB2 (proof of Corollary 6.8, case `h = 1`; proof of Theorem 6.1). With
`h_fin(C) ≤ 1` no node has children, so `NBDim(C) = 1`. -/
theorem nbdim_eq_one_of_hfin_le_one {C : LanguageClass X} (hne : C.Nonempty) (hU : UUS C)
    (h : hfin C ≤ 1) : NBDim C = 1 := by
  sorry

/-- LB3. `log* NBDim(C) ≤ log* NBDim₂(C) + 1` under the hypotheses of
Corollary 6.8. -/
theorem logStar_NBDim_le {C : LanguageClass X} (hne : C.Nonempty) (hU : UUS C)
    (hh : hfin C ≠ ⊤) (h2 : NBDimK C 2 ≠ ⊤) :
    logStar (NBDim C).toNat ≤ logStar (NBDimK C 2).toNat + 1 := by
  have h := nbdim_le_two_pow hne hU hh h2
  have hle : (NBDim C).toNat ≤ 2 ^ (NBDimK C 2).toNat := by
    have := ENat.toNat_le_toNat h (ENat.coe_ne_top _)
    simp only [ENat.toNat_coe] at this
    exact this.trans (Nat.sub_le _ _)
  exact (logStar_mono hle).trans (logStar_two_pow_le _)

/-- LB4 (proof of Theorem 6.1, second paragraph). From Lemma 6.10: a private
uniform generator with `n ≥ 2` makes `NBDim₂(C)` finite with
`c · log* NBDim₂(C) ≤ n`. -/
theorem NBDimK_two_bound (h69 : BNSV15Lemma69) : ∃ c : ℝ, 0 < c ∧
    ∀ {X : Type u} [Countable X] (C : LanguageClass X), C.Nonempty → UUS C →
    ∀ (n : ℕ) (ε δ : ℝ), 2 ≤ n → 0 ≤ ε → ε ≤ 1 → 0 ≤ δ → δ ≤ 1 / (12 * (n : ℝ)) →
    ∀ A : SetMechanism X n, IsPrivate ε δ A → IsUniformGenerator C n A →
      NBDimK C 2 ≠ ⊤ ∧ c * logStar (NBDimK C 2).toNat ≤ n := by
  sorry

/-- LB5 (Theorem 6.1). -/
theorem lower_bound_main (h64 : Lemma64InteriorPoint) (h69 : BNSV15Lemma69) :
    ∃ c : ℝ, 0 < c ∧
    ∀ {X : Type u} [Countable X] (C : LanguageClass X), C.Nonempty → UUS C →
    ∀ (n : ℕ) (ε δ : ℝ), 1 ≤ n → 0 ≤ ε → ε ≤ 1 → 0 < δ → δ ≤ 1 / (12 * (n : ℝ)) →
    ∀ A : SetMechanism X n, IsPrivate ε δ A → IsUniformGenerator C n A →
      CDimLT C n ∧ hfin C ≤ n ∧ NBDim C ≠ ⊤ ∧ c * logStar (NBDim C).toNat ≤ n := by
  sorry

/-- LB6 (Theorem 1.3, from Theorem 6.1: `(ε, δ)`-privacy with
`δ ≤ 1/(12n)` is `(ε, 1/(12n))`-privacy, and `δ = 0` is allowed). -/
theorem lower_bound_intro (h64 : Lemma64InteriorPoint) (h69 : BNSV15Lemma69) :
    ∃ c : ℝ, 0 < c ∧
    ∀ {X : Type u} [Countable X] (C : LanguageClass X), C.Nonempty → UUS C →
    ∀ (n : ℕ) (ε δ : ℝ), 1 ≤ n → 0 < ε → ε ≤ 1 → 0 ≤ δ → δ ≤ 1 / (12 * (n : ℝ)) →
    ∀ A : SetMechanism X n, IsPrivate ε δ A → IsUniformGenerator C n A →
      CDimLT C n ∧ NBDim C ≠ ⊤ ∧ c * logStar (NBDim C).toNat ≤ n := by
  obtain ⟨c, hc, h⟩ := lower_bound_main h64 h69
  refine ⟨c, hc, ?_⟩
  intro X _ C hne hU n ε δ hn hε hε1 hδ hδn A hp hA
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : 0 < 1 / (12 * (n : ℝ)) := by positivity
  obtain ⟨h1, -, h3, h4⟩ := h C hne hU n ε (1 / (12 * n)) hn hε.le hε1 hpos le_rfl A
    (hp.mono le_rfl hδn) hA
  exact ⟨h1, h3, h4⟩

/-- LB7 (Theorem 1.1, ⇒). Pick `n ≥ n₀` with `n δₙ ≤ 1/12` and apply
Theorem 6.1 at `ε = 1`. -/
theorem finite_dims_of_privatelyUniformlyGeneratable (h64 : Lemma64InteriorPoint)
    (h69 : BNSV15Lemma69) [Countable X] {C : LanguageClass X} (hne : C.Nonempty) (hU : UUS C)
    (h : PrivatelyUniformlyGeneratable C) : HasFiniteClosureDimension C ∧ NBDim C ≠ ⊤ := by
  obtain ⟨c, hc, hmain⟩ := lower_bound_main h64 h69
  obtain ⟨n₀, hn₀, A, δ, hδ0, hlim, hA⟩ := h
  have hev : ∀ᶠ n : ℕ in atTop, (n : ℝ) * δ n < 1 / 12 :=
    hlim.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨n, hlt, hge⟩ := (hev.and (eventually_ge_atTop n₀)).exists
  have hn1 : 1 ≤ n := le_trans hn₀ hge
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hδle : δ n ≤ 1 / (12 * (n : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  obtain ⟨hp, hgen⟩ := hA n hge
  obtain ⟨h1, -, h3, -⟩ := hmain C hne hU n 1 (1 / (12 * n)) hn1 zero_le_one le_rfl
    (by positivity) le_rfl (A n) (hp.mono le_rfl hδle) hgen
  exact ⟨hasFiniteClosureDimension_iff_exists_cdimLT'.2 ⟨n, h1⟩, h3⟩

end GenLimit.PrivateUniformGeneration
