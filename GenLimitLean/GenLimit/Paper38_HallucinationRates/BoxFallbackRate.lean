import GenLimit.Paper38_HallucinationRates.BoxFallbackPolicy

/-! # Safe suggestions preserve the fallback generator's rate -/

namespace GenLimit.HallucinationRates

open Filter GenLimit.Generic GenLimit.Support GenLimit.KleinbergWei
open scoped Classical BigOperators Topology

def sumLanguage (K : Set α) (L : Set γ) : Set (α ⊕ γ) :=
  {w | w.elim (· ∈ K) (· ∈ L)}

@[simp] theorem inl_mem_sumLanguage (K : Set α) (L : Set γ) (a : α) :
    Sum.inl a ∈ sumLanguage K L ↔ a ∈ K := Iff.rfl

@[simp] theorem inr_mem_sumLanguage (K : Set α) (L : Set γ) (a : γ) :
    Sum.inr a ∈ sumLanguage K L ↔ a ∈ L := Iff.rfl

def sumLanguageClass (C : LanguageClass α) (D : LanguageClass γ) : LanguageClass (α ⊕ γ) :=
  {A | ∃ K ∈ C, ∃ L ∈ D, sumLanguage K L = A}

theorem boxFallback_right_correct (Q : BoxBudget) (R : FreshSuggestion α)
    (D : LanguageClass α) (hR : SuggestionCorrect R D)
    (K : Set (BoxWord Q)) (L : Set α) (hL : L ∈ D)
    (h : List (BoxWord Q ⊕ α)) (hh : ∀ w ∈ h, w ∈ sumLanguage K L)
    (n : ℕ) (hn : n ≤ h.length) :
    ∀ w ∈ rightHistory (policyOutputs (boxFallbackPolicy Q R) h n), w ∈ L := by
  induction n with
  | zero => simp [policyOutputs]
  | succ n ih =>
    have H := ih (by omega)
    have hn' : n < h.length := by omega
    rw [policyOutputs, List.take_succ_eq_append_getElem hn']
    have haK := hh h[n] (List.getElem_mem hn')
    cases ha : h[n] with
    | inl a =>
      simpa only [boxFallbackPolicy_append_inl, rightHistory_append,
        rightHistory_singleton_inl, List.append_nil] using H
    | inr a =>
      rw [boxFallbackPolicy_append_inr]
      cases hs : R.choose a (rightHistory (h.take n) ++ [a])
          (rightHistory (policyOutputs (boxFallbackPolicy Q R) h n)) with
      | none =>
        simpa only [rightHistory_append, rightHistory_singleton_inl, List.append_nil] using H
      | some w =>
        have hw : w ∈ L := hR L hL a (by simpa only [ha, inr_mem_sumLanguage] using haK) _ _ w hs
        simp only [rightHistory_append, rightHistory_singleton_inr, List.mem_append, List.mem_singleton]
        intro v hv
        rcases hv with hv | rfl
        · exact H v hv
        · exact hw

theorem sumLanguage_wrong_length (K : Set α) (L : Set γ) (z : List (α ⊕ γ))
    (hz : ∀ w ∈ rightHistory z, w ∈ L) :
    (z.filter (fun w => w ∉ sumLanguage K L)).length =
      ((leftHistory z).filter (fun w => w ∉ K)).length := by
  induction z with
  | nil => simp
  | cons a z ih =>
    cases a with
    | inl a =>
      have hz' : ∀ w ∈ rightHistory z, w ∈ L := by
        intro w hw
        exact hz w (by simpa [rightHistory] using hw)
      simp only [List.filter_cons, inl_mem_sumLanguage, leftHistory, List.filterMap_cons,
        Sum.getLeft?_inl]
      split_ifs <;> simp_all [leftHistory]
    | inr a =>
      have haL : a ∈ L := hz a (by simp [rightHistory])
      have hz' : ∀ w ∈ rightHistory z, w ∈ L := by
        intro w hw
        exact hz w (by simpa [rightHistory] using Or.inr hw)
      simpa [haL, leftHistory] using ih hz'

theorem boxFallback_prefix_bound (β : ℝ) (hβ₁ : β ≤ 1)
    (R : FreshSuggestion α) (D : LanguageClass α) (hR : SuggestionCorrect R D)
    {K : Set (BoxWord (slowBoxBudget β hβ₁))} (hK : K ∈ boxClass (slowBoxBudget β hβ₁))
    {L : Set α} (hL : L ∈ D) (x : Stream (BoxWord (slowBoxBudget β hβ₁) ⊕ α))
    (hx : Enumeration x (sumLanguage K L)) (r : ℝ) (hr : 0 ≤ r) (N : ℕ)
    (htail : ∀ i, N ≤ i → ((slowBoxBudget β hβ₁).errors i : ℝ) ≤ r * slowBoxSize i) (n : ℕ) :
    (timeOrder.prefixCount (wrongTimes (policyGenerator (boxFallbackPolicy (slowBoxBudget β hβ₁) R))
      (sumLanguage K L) x) n : ℝ) ≤
      (∑ i ∈ Finset.range N, (2 * slowBoxSize i : ℝ)) + r * n + slowBoxSize (2 * n + 2) := by
  let Q := slowBoxBudget β hβ₁
  let h := List.ofFn (fun i : Fin n => x i)
  let z := policyOutputs (boxFallbackPolicy Q R) h n
  have hlen : h.length = n := List.length_ofFn
  have zlen : z.length = n := policyOutputs_length _ _ n
  have H : BoxRunInvariant Q (leftHistory h) (leftHistory z) := by
    have H := boxFallbackPolicy_invariant Q R h n hlen.ge
    have ht : h.take n = h := by rw [← hlen, List.take_length]
    rwa [ht] at H
  have hleft := leftHistory_length_le h
  have zleft := leftHistory_length_le z
  rw [hlen] at hleft
  rw [zlen] at zleft
  have hb := box_prefix_bound Q hK (leftHistory h) (leftHistory z)
    (leftHistory_nodup (policyOutputs_nodup _ _ _)) H r hr N htail
    (slowBoxSize (2 * n + 2)) (Nat.cast_nonneg _) (by
      intro i hi
      have hidx := H.active_bound i hi
      exact_mod_cast slowBoxSize_mono (by omega : i ≤ 2 * n + 2))
  have hm : r * (leftHistory z).length ≤ r * (n : ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast zleft) hr
  have hzR : ∀ w ∈ rightHistory z, w ∈ L := by
    apply boxFallback_right_correct Q R D hR K L hL h _ n hlen.ge
    intro w hw
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    rw [← hx.2]
    exact ⟨i, rfl⟩
  have he := sumLanguage_wrong_length K L z hzR
  rw [← he] at hb
  have herr : (z.filter (fun w => w ∉ sumLanguage K L)).length =
      timeOrder.prefixCount (wrongTimes (policyGenerator (boxFallbackPolicy Q R)) (sumLanguage K L) x) n :=
    policyOutputs_error_count _ _ _ _
  rw [herr] at hb
  exact hb.trans (add_le_add_right (add_le_add_left hm _) _)

theorem boxFallback_rate_generates (β : ℝ) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (R : FreshSuggestion α) (D : LanguageClass α) (hR : SuggestionCorrect R D) :
    RateGenerates (policyGenerator (boxFallbackPolicy (slowBoxBudget β hβ₁) R))
      (sumLanguageClass (boxClass (slowBoxBudget β hβ₁)) D) β := by
  rintro A ⟨K, hK, L, hL, rfl⟩ x hx
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (slowBoxSize_tendsto.eventually (eventually_ge_atTop M))
  have htail : ∀ i, N ≤ i → ((slowBoxBudget β hβ₁).errors i : ℝ) ≤ (β + ε) * slowBoxSize i := by
    intro i hi
    have hsize : (M : ℝ) ≤ slowBoxSize i := by exact_mod_cast hN i hi
    have hm := (div_lt_iff₀ hε).mp hM
    have he := slowBoxBudget_upper β hβ₀ hβ₁ i
    have hg := mul_le_mul_of_nonneg_left hsize hε.le
    nlinarith
  let C : ℝ := ∑ i ∈ Finset.range N, (2 * slowBoxSize i : ℝ)
  have ht : Tendsto (fun n : ℕ => C / n + (β + ε) + (slowBoxSize (2 * n + 2) : ℝ) / n)
      atTop (nhds (β + ε)) := by
    simpa using ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop (a := C)).add_const
      (β + ε)).add slowBoxSize_sublinear
  have hbound : ∀ᶠ n : ℕ in atTop,
      timeOrder.prefixRatio (wrongTimes (policyGenerator (boxFallbackPolicy (slowBoxBudget β hβ₁) R))
        (sumLanguage K L) x) n ≤ C / n + (β + ε) + (slowBoxSize (2 * n + 2) : ℝ) / n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [OrderedLanguage.prefixRatio, if_neg (by omega)]
    have hb := boxFallback_prefix_bound β hβ₁ R D hR hK hL x hx (β + ε) (by linarith) N htail n
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    apply (div_le_iff₀ hnR).mpr
    have heq : (C / n + (β + ε) + (slowBoxSize (2 * n + 2) : ℝ) / n) * n =
        C + (β + ε) * n + slowBoxSize (2 * n + 2) := by field_simp
    rw [heq]
    exact hb
  exact (limsup_le_limsup hbound (isCoboundedUnder_le_of_le atTop (timeOrder.prefixRatio_nonneg _))
    ht.isBoundedUnder_le).trans_eq ht.limsup_eq

end GenLimit.HallucinationRates
