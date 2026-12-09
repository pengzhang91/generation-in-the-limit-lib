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

/-- LB2 (proof of Corollary 6.8, case `h = 1`; proof of Theorem 6.1). With
`h_fin(C) ≤ 1` no node has children, so `NBDim(C) = 1`. -/
theorem nbdim_eq_one_of_hfin_le_one {C : LanguageClass X} (hne : C.Nonempty) (hU : UUS C)
    (h : hfin C ≤ 1) : NBDim C = 1 := by
  have h1 : hfin C = ((1 : ℕ) : ℕ∞) := by
    apply le_antisymm (by exact_mod_cast h)
    exact le_iInf₂ fun h' hP => by exact_mod_cast hP.1
  have hH := hellyAtMost_infClosure (hellyAtMost_of_hfin_eq h1).2
  apply le_antisymm
  · rw [NBDim, NBDimK_le_iff]
    intro d T hT
    rcases d with _ | _ | d
    · exact hT.elim
    · simp
    · exfalso
      obtain ⟨-, ⟨i⟩, -, -, hfinT, hch⟩ := hT
      obtain ⟨G, hGF, ⟨L, hL⟩, hGc, hGfin⟩ := hH (Set.range fun i => (T.child i).label)
        (Set.range_subset_iff.2 fun i => (hch i).label_mem) ⟨_, Set.mem_range_self i⟩
        (by rwa [Set.sInter_range])
      have hsub : L ⊆ ⋂₀ G := Set.subset_sInter fun L' hL' => by
        rw [Set.encard_le_one_iff.1 (by exact_mod_cast hGc) L L' hL hL']
      obtain ⟨j, hj⟩ := hGF hL
      have hLfin := hGfin.subset hsub
      rw [← hj] at hLfin
      exact infinite_of_mem_infClosure (hch j).label_mem hLfin
  · exact one_le_NBDimK hne hU ⊤

/-- LB1 (Corollary 6.8). -/
theorem nbdim_le_two_pow {C : LanguageClass X} (hne : C.Nonempty) (hU : UUS C)
    (hh : hfin C ≠ ⊤) (h2 : NBDimK C 2 ≠ ⊤) :
    NBDim C ≤ ((2 ^ (NBDimK C 2).toNat - 1 : ℕ) : ℕ∞) := by
  obtain ⟨h, hh'⟩ := ENat.ne_top_iff_exists.1 hh
  have hD2 : 1 ≤ (NBDimK C 2).toNat := by
    have := one_le_NBDimK (k := 2) hne hU
    rw [← ENat.coe_toNat h2] at this
    exact_mod_cast this
  rcases Nat.lt_or_ge h 2 with hlt | hge
  · rw [nbdim_eq_one_of_hfin_le_one hne hU (by rw [← hh']; exact_mod_cast (by omega : h ≤ 1))]
    have : 1 ≤ 2 ^ (NBDimK C 2).toNat - 1 := by
      have := Nat.one_lt_two_pow (n := (NBDimK C 2).toNat) (by omega)
      omega
    exact_mod_cast this
  · rw [NBDim, NBDimK]
    refine iSup₂_le fun K hK => ?_
    change rank C K ≤ _
    rw [Results.rank_eq_krank_hfin hU hh'.symm hK]
    have hK2 : krank C 2 K ≤ NBDimK C 2 := krank_le_NBDimK hK
    have hK2' : krank C 2 K ≠ ⊤ := ne_top_of_le_ne_top h2 hK2
    refine (Results.lemma_6_7 hge hK hK2').trans ?_
    have h3 : (krank C 2 K).toNat ≤ (NBDimK C 2).toNat := ENat.toNat_le_toNat hK2 h2
    have h4 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h3
    exact_mod_cast Nat.sub_le_sub_right h4 1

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
  obtain ⟨c, hc, h⟩ := Results.lemma_6_10 h69
  refine ⟨c, hc, ?_⟩
  intro X _ C hne hU n ε δ hn hε hε1 hδ hδn A hp hA
  have hT := h C hne hU n ε δ hn hε hε1 hδ hδn A hp hA
  have hfinK : NBDimK C 2 ≠ ⊤ := by
    intro htop
    obtain ⟨d, hd⟩ := exists_lt_logStar ⌈(n : ℝ) / c⌉₊
    have hnot : ¬ NBDimK C 2 ≤ d := by
      rw [htop]
      exact fun hle => ENat.coe_ne_top d (top_le_iff.1 hle)
    rw [NBDimK_le_iff] at hnot
    push_neg at hnot
    obtain ⟨d', T, hT', hlt⟩ := hnot
    have hdd : d ≤ d' := by exact_mod_cast hlt.le
    have h1 := hT d' T hT'
    have h2 : ⌈(n : ℝ) / c⌉₊ < logStar d' := lt_of_lt_of_le hd (logStar_mono hdd)
    have h3 : (n : ℝ) / c < logStar d' := (Nat.le_ceil _).trans_lt (by exact_mod_cast h2)
    rw [div_lt_iff₀ hc] at h3
    nlinarith
  refine ⟨hfinK, ?_⟩
  obtain ⟨D, hD⟩ := ENat.ne_top_iff_exists.1 hfinK
  rw [← hD, ENat.toNat_coe]
  rcases Nat.eq_zero_or_pos D with rfl | hD1
  · have : logStar 0 = 0 := by simp [logStar, logStarAux]
    rw [this]
    simp
  · obtain ⟨T, hT'⟩ := exists_isNBTree_of_NBDimK_eq hD.symm hD1
    exact hT D T hT'

/-- LB5 (Theorem 6.1). -/
theorem lower_bound_main (h64 : Lemma64InteriorPoint) (h69 : BNSV15Lemma69) :
    ∃ c : ℝ, 0 < c ∧
    ∀ {X : Type u} [Countable X] (C : LanguageClass X), C.Nonempty → UUS C →
    ∀ (n : ℕ) (ε δ : ℝ), 1 ≤ n → 0 ≤ ε → ε ≤ 1 → 0 < δ → δ ≤ 1 / (12 * (n : ℝ)) →
    ∀ A : SetMechanism X n, IsPrivate ε δ A → IsUniformGenerator C n A →
      CDimLT C n ∧ hfin C ≤ n ∧ NBDim C ≠ ⊤ ∧ c * logStar (NBDim C).toNat ≤ n := by
  obtain ⟨c₂, hc₂, hb⟩ := NBDimK_two_bound h69
  refine ⟨min (c₂ / 2) 1, lt_min (by positivity) one_pos, ?_⟩
  intro X _ C hne hU n ε δ hn hε hε1 hδ hδn A hp hA
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hδlt : δ < 1 / n := by
    calc δ ≤ 1 / (12 * (n : ℝ)) := hδn
      _ < 1 / n := one_div_lt_one_div_of_lt hnpos (by linarith)
  have hhn : hfin C ≤ n := Results.lemma_6_5 h64 hne hU hn hδ.le hδlt hp hA
  refine ⟨cdimLT_of_uniformGenerator hA, hhn, ?_⟩
  have hm0 : 0 < min (c₂ / 2) 1 := lt_min (by positivity) one_pos
  rcases Nat.lt_or_ge n 2 with h1 | h2
  · obtain rfl : n = 1 := by omega
    have hD := nbdim_eq_one_of_hfin_le_one hne hU (by exact_mod_cast hhn)
    rw [hD]
    refine ⟨ENat.one_ne_top, ?_⟩
    have : logStar (1 : ℕ∞).toNat = 0 := by simp [logStar, logStarAux]
    rw [this]
    simp
  · obtain ⟨hK2, hbound⟩ := hb C hne hU n ε δ h2 hε hε1 hδ.le hδn A hp hA
    have hhtop : hfin C ≠ ⊤ := ne_top_of_le_ne_top (ENat.coe_ne_top _) hhn
    refine ⟨ne_top_of_le_ne_top (ENat.coe_ne_top _) (nbdim_le_two_pow hne hU hhtop hK2), ?_⟩
    have hL := logStar_NBDim_le hne hU hhtop hK2
    have hL' : (logStar (NBDim C).toNat : ℝ) ≤ logStar (NBDimK C 2).toNat + 1 := by
      exact_mod_cast hL
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast h2
    have hm1 : min (c₂ / 2) 1 ≤ c₂ / 2 := min_le_left _ _
    have hm2 : min (c₂ / 2) 1 ≤ 1 := min_le_right _ _
    have hLnn : (0 : ℝ) ≤ logStar (NBDimK C 2).toNat := Nat.cast_nonneg _
    calc min (c₂ / 2) 1 * (logStar (NBDim C).toNat : ℝ)
        ≤ min (c₂ / 2) 1 * (logStar (NBDimK C 2).toNat + 1) :=
          mul_le_mul_of_nonneg_left hL' hm0.le
      _ = min (c₂ / 2) 1 * logStar (NBDimK C 2).toNat + min (c₂ / 2) 1 := by ring
      _ ≤ c₂ / 2 * logStar (NBDimK C 2).toNat + 1 :=
          add_le_add (mul_le_mul_of_nonneg_right hm1 hLnn) hm2
      _ ≤ n := by linarith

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
