import GenLimit.Paper39_DenseGeneration.Patient.Batch

/-!
# The q/(q+1) lower-density guarantee in Remark 3.16

Every nonexceptional adversary-owned point is charged to all q outputs in
the preceding batch. Output novelty makes these charges disjoint. The
single-output machine's logarithmic switch budget still applies because its
output history is contained in the batch history.
-/

namespace GenLimit.PatientMachine.Batch

open PatientScope Filter
open scoped Topology

/-- All batch announcements. Every such value is first announced by the
generator, since each batch avoids the adversary's sample through its round. -/
def wins (O : OracleFamily) (stream : ℕ → ℕ) (q : ℕ) : Language :=
  {x | ∃ t j, j < q ∧ output O stream q t j = x}

theorem mem_wins_of_mem_used {O : OracleFamily} {stream : ℕ → ℕ} {q t x : ℕ}
    (hx : x ∈ used O stream q t) : x ∈ wins O stream q := by
  obtain ⟨s, _, j, hj, heq⟩ := (mem_used_iff O stream q t x).mp hx
  exact ⟨s, j, hj, heq⟩

theorem single_output_mem_wins (O : OracleFamily) (stream : ℕ → ℕ)
    {q : ℕ} (hq : 0 < q) (t : ℕ) : PatientMachine.output O stream t ∈ wins O stream q :=
  mem_wins_of_mem_used (single_used_subset O stream hq (t + 1)
    (output_mem_run_used O stream (Nat.lt_succ_self t)))

theorem mem_wins_iff_generator_first (O : OracleFamily) (stream : ℕ → ℕ) (q x : ℕ) :
    x ∈ wins O stream q ↔ ∃ t j, j < q ∧ output O stream q t j = x ∧
      ∀ s, s ≤ t → stream s ≠ x := by
  constructor
  · rintro ⟨t, j, hj, rfl⟩
    refine ⟨t, j, hj, rfl, fun s hs heq => ?_⟩
    exact (output_available O stream q t j).2.1
      (heq ▸ value_mem_sample (Nat.lt_succ_of_le hs))
  · rintro ⟨t, j, hj, heq, _⟩
    exact ⟨t, j, hj, heq⟩

noncomputable def lowerDensity (O : OracleFamily) (stream : ℕ → ℕ) (q z : ℕ) : ℝ :=
  relativeLowerDensity (wins O stream q ∩ O.language z) (O.language z) (O.infinite' z)

section Exact

variable (O : OracleFamily) (stream : ℕ → ℕ) {z q : ℕ}
    (hP : Presents stream (O.language z)) (hq : 0 < q)

local notation "T" => settledThreshold O stream z hP
local notation "W" => wins O stream q
local notation "K" => O.language z
local notation "S" => settledSwitchLoss O stream z hP
local notation "E" => sample stream (T + 1)

/-- Unwon target points outside the finite early sample and settled switches. -/
noncomputable def ordinary : Language :=
  (K \ W) \ ((E : Set ℕ) ∪ S)

include hq in
theorem ordinary_data {x : ℕ} (hx : x ∈ ordinary O stream hP (q := q)) :
    x ∈ K ∧ x ∉ W ∧ T < firstAnnouncementTime stream x ∧
      x ∈ O.language (run O stream (firstAnnouncementTime stream x)).focus := by
  have hxK := hx.1.1
  have hxW := hx.1.2
  have hxE : x ∉ E := fun hmem => hx.2 (Or.inl hmem)
  have hxS : x ∉ S := fun hmem => hx.2 (Or.inr hmem)
  have hrange : x ∈ Set.range stream := by rwa [hP]
  have htime := firstAnnouncementTime_spec hrange
  have hfresh := firstAnnouncementTime_not_mem_sample hrange
  have ht : T < firstAnnouncementTime stream x := by
    by_contra hn
    exact hxE (mem_sample_iff.mpr ⟨firstAnnouncementTime stream x, by omega, htime⟩)
  have hfirst : x ∈ AdversaryFirst stream (PatientMachine.output O stream) := by
    refine ⟨firstAnnouncementTime stream x, htime, fun s _ heq => ?_⟩
    exact hxW (heq ▸ single_output_mem_wins O stream hq s)
  have hfocus : x ∈ O.language (run O stream (firstAnnouncementTime stream x)).focus := by
    by_contra hn
    exact hxS ⟨hfirst, firstAnnouncementTime stream x, ht, htime, hfresh,
      by simpa only [SwitchRound, htime] using hn⟩
  exact ⟨hxK, hxW, ht, hfocus⟩

noncomputable def batchPartner (x j : ℕ) : ℕ :=
  output O stream q (firstAnnouncementTime stream x - 1) j

include hq in
theorem batchPartner_mem_lt {x j : ℕ}
    (hx : x ∈ ordinary O stream hP (q := q)) (hj : j < q) :
    batchPartner O stream (q := q) x j ∈ W ∩ K ∧ batchPartner O stream (q := q) x j < x := by
  obtain ⟨hxK, hxW, ht, hfocus⟩ := ordinary_data O stream hP hq hx
  let t := firstAnnouncementTime stream x
  have htpos : 0 < t := by dsimp [t]; omega
  have hpred : t - 1 + 1 = t := by omega
  have hwin : batchPartner O stream (q := q) x j ∈ W := ⟨t - 1, j, hj, rfl⟩
  have htarget : batchPartner O stream (q := q) x j ∈ K := by
    apply focus_subset_target (run_focus_isFocus O hP t)
      (settled_target_in_scope O stream z hP (by dsimp [t]; omega))
      (settled_target_critical O stream z hP (by dsimp [t]; omega))
    simpa only [batchPartner, hpred] using (output_available O stream q (t - 1) j).1
  have hxUsed : x ∉ used O stream q t := fun hxU => hxW (mem_wins_of_mem_used hxU)
  have hxFill : x ∉ fill O stream t (run O stream t).focus (used O stream q (t - 1)) j := by
    intro hxF
    apply hxUsed
    have hsub := fill_mono O stream t (run O stream t).focus (used O stream q (t - 1))
      (Nat.le_of_lt hj) hxF
    have hmem : x ∈ used O stream q (t - 1 + 1) := by
      change x ∈ fill O stream (t - 1 + 1) (run O stream (t - 1 + 1)).focus
        (used O stream q (t - 1)) q
      simpa only [hpred] using hsub
    simpa only [hpred] using hmem
  have hfresh : x ∉ sample stream t :=
    firstAnnouncementTime_not_mem_sample (by rwa [hP])
  have hle : batchPartner O stream (q := q) x j ≤ x := by
    change output O stream q (t - 1) j ≤ x
    apply leastAvailable_minimal O.language O.infinite' stream (t - 1 + 1) _ _ x
    simpa only [hpred] using (show Available O.language stream t
      (fill O stream t (run O stream t).focus (used O stream q (t - 1)) j)
      (run O stream t).focus x from ⟨hfocus, hfresh, hxFill⟩)
  exact ⟨⟨hwin, htarget⟩, lt_of_le_of_ne hle (fun heq => hxW (heq ▸ hwin))⟩

include hq in
theorem batchPartner_injective : Set.InjOn
    (fun p : ℕ × ℕ => batchPartner O stream (q := q) p.1 p.2)
    {p | p.1 ∈ ordinary O stream hP (q := q) ∧ p.2 < q} := by
  intro a ha b hb heq
  change output O stream q (firstAnnouncementTime stream a.1 - 1) a.2 =
    output O stream q (firstAnnouncementTime stream b.1 - 1) b.2 at heq
  have hainfo := ordinary_data O stream hP hq ha.1
  have hbinfo := ordinary_data O stream hP hq hb.1
  have houtput :
      (firstAnnouncementTime stream a.1 - 1, a.2) =
        (firstAnnouncementTime stream b.1 - 1, b.2) :=
    @output_injective O stream q (firstAnnouncementTime stream a.1 - 1, a.2) ha.2
      (firstAnnouncementTime stream b.1 - 1, b.2) hb.2 heq
  have htime : firstAnnouncementTime stream a.1 = firstAnnouncementTime stream b.1 := by
    have := congrArg Prod.fst houtput
    omega
  have hab : a.1 = b.1 := by
    have haRange : a.1 ∈ Set.range stream := by rw [hP]; exact hainfo.1
    have hbRange : b.1 ∈ Set.range stream := by rw [hP]; exact hbinfo.1
    exact (firstAnnouncementTime_spec haRange).symm.trans
      ((congrArg stream htime).trans (firstAnnouncementTime_spec hbRange))
  have hj := congrArg (fun p : ℕ × ℕ => p.2) houtput
  exact Prod.ext hab hj

include hq in
/-- The q predecessor outputs belonging to distinct ordinary losses are
disjoint and lie in the same target prefix. -/
theorem ordinary_prefix_count (n : ℕ) :
    q * prefixCount (ordinary O stream hP (q := q)) n ≤ prefixCount (W ∩ K) n := by
  classical
  let domain := (prefixFinset (ordinary O stream hP (q := q)) n).product (Finset.range q)
  have hmap : Set.MapsTo (fun p : ℕ × ℕ => batchPartner O stream (q := q) p.1 p.2)
      domain (prefixFinset (W ∩ K) n) := by
    intro p hp
    obtain ⟨hx, hj⟩ := Finset.mem_product.mp hp
    have hxdata := mem_prefixFinset.mp hx
    have hdata := batchPartner_mem_lt O stream hP hq hxdata.2 (Finset.mem_range.mp hj)
    exact mem_prefixFinset.mpr ⟨lt_trans hdata.2 hxdata.1, hdata.1⟩
  have hinj : Set.InjOn (fun p : ℕ × ℕ => batchPartner O stream (q := q) p.1 p.2)
      domain := by
    apply (batchPartner_injective O stream hP hq).mono
    intro p hp
    obtain ⟨hx, hj⟩ := Finset.mem_product.mp hp
    exact ⟨(mem_prefixFinset.mp hx).2, Finset.mem_range.mp hj⟩
  have hc := Finset.card_le_card_of_injOn _ hmap hinj
  change ((prefixFinset (ordinary O stream hP (q := q)) n).product (Finset.range q)).card ≤
    (prefixFinset (W ∩ K) n).card at hc
  simp only [Finset.product_eq_sprod, Finset.card_product, Finset.card_range] at hc
  simpa only [prefixCount, mul_comm] using hc

/-- Prefix partition into batch-owned target points and the remaining
adversary-owned points. -/
theorem prefix_partition (n : ℕ) :
    prefixCount (W ∩ K) n + prefixCount (K \ W) n = prefixCount K n := by
  classical
  have hunion : prefixFinset (W ∩ K) n ∪ prefixFinset (K \ W) n = prefixFinset K n := by
    ext x
    simp only [Finset.mem_union, mem_prefixFinset, Set.mem_inter_iff, Set.mem_diff]
    tauto
  have hdisj : Disjoint (prefixFinset (W ∩ K) n) (prefixFinset (K \ W) n) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (mem_prefixFinset.mp hy).2.2 (mem_prefixFinset.mp hx).2.1
  simpa only [prefixCount, Finset.card_union_of_disjoint hdisj] using
    congrArg Finset.card hunion

theorem unwon_prefix_count (n : ℕ) :
    prefixCount (K \ W) n ≤ prefixCount (ordinary O stream hP (q := q)) n +
      (E).card + Nat.log2 (prefixCount K n) := by
  classical
  have hsub : prefixFinset (K \ W) n ⊆
      (prefixFinset (ordinary O stream hP (q := q)) n ∪ E) ∪ prefixFinset S n := by
    intro x hx
    have hxdata := mem_prefixFinset.mp hx
    by_cases hxE : x ∈ E
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hxE)
    · by_cases hxS : x ∈ S
      · exact Finset.mem_union_right _ (mem_prefixFinset.mpr ⟨hxdata.1, hxS⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (mem_prefixFinset.mpr ⟨hxdata.1, hxdata.2, by
            rintro (hxE' | hxS')
            · exact hxE hxE'
            · exact hxS hxS'⟩))
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hcard' := Finset.card_union_le (prefixFinset (ordinary O stream hP (q := q)) n) E
  have hswitch := lemma_3_14 O stream z hP n
  change (prefixFinset S n).card ≤ _ at hswitch
  unfold prefixCount at hswitch ⊢
  omega

include hq in
/-- The full batch counting inequality, with a vanishing logarithmic error. -/
theorem batch_counting (n : ℕ) :
    q * prefixCount K n ≤ (q + 1) * prefixCount (W ∩ K) n +
      q * ((E).card + Nat.log2 (prefixCount K n)) := by
  have hcharge := ordinary_prefix_count O stream hP hq n
  have hremain := Nat.mul_le_mul_left q (unwon_prefix_count O stream hP (q := q) n)
  have hpartition := prefix_partition O stream (z := z) (q := q) n
  calc
    q * prefixCount K n = q * (prefixCount (W ∩ K) n + prefixCount (K \ W) n) := by
      rw [hpartition]
    _ = q * prefixCount (W ∩ K) n + q * prefixCount (K \ W) n := Nat.mul_add _ _ _
    _ ≤ q * prefixCount (W ∩ K) n +
        (prefixCount (W ∩ K) n + q * ((E).card + Nat.log2 (prefixCount K n))) := by
      apply Nat.add_le_add_left
      calc
        _ ≤ q * (prefixCount (ordinary O stream hP (q := q)) n +
            (E).card + Nat.log2 (prefixCount K n)) := hremain
        _ = q * prefixCount (ordinary O stream hP (q := q)) n +
            q * ((E).card + Nat.log2 (prefixCount K n)) := by ring
        _ ≤ _ := Nat.add_le_add_right hcharge _
    _ = _ := by ring

include hP hq in
/-- Remark 3.16: the q smallest fresh values in the patient-scope focus
achieve lower density at least `q/(q+1)` on every exact presentation. -/
theorem remark_3_16 : (q : ℝ) / ((q : ℝ) + 1) ≤ lowerDensity O stream q z := by
  rw [lowerDensity, relativeLowerDensity_eq_liminf _ _ _ Set.inter_subset_right]
  let N := prefixCount K
  let D := prefixCount (W ∩ K)
  let error := fun n => (E).card + Nat.log2 (N n)
  have hN : Tendsto N atTop atTop := tendsto_prefixCount_atTop (O.infinite' z)
  have herr : Tendsto (fun n => (error n : ℝ) / (N n : ℝ)) atTop (𝓝 0) :=
    (GenLimit.tendsto_countingError_div (E).card).comp hN
  let lower := fun n => (q : ℝ) / ((q : ℝ) + 1) -
    (q : ℝ) * ((error n : ℝ) / (N n : ℝ)) / ((q : ℝ) + 1)
  have hlower : Tendsto lower atTop (𝓝 ((q : ℝ) / ((q : ℝ) + 1))) := by
    simpa only [lower, mul_zero, zero_div, sub_zero] using
      tendsto_const_nhds.sub ((tendsto_const_nhds.mul herr).div_const ((q : ℝ) + 1))
  have hcompare : ∀ᶠ n in atTop, lower n ≤ (D n : ℝ) / (N n : ℝ) := by
    filter_upwards [hN.eventually (eventually_gt_atTop 0)] with n hn
    have hnR : (0 : ℝ) < N n := by exact_mod_cast hn
    have hqR : (0 : ℝ) < (q : ℝ) + 1 := by positivity
    have hc : (q : ℝ) * (N n : ℝ) ≤ ((q : ℝ) + 1) * (D n : ℝ) +
        (q : ℝ) * (error n : ℝ) := by
      exact_mod_cast batch_counting O stream hP hq n
    dsimp only [lower]
    rw [le_div_iff₀ hnR]
    field_simp
    nlinarith
  have hDle : ∀ n, (D n : ℝ) / (N n : ℝ) ≤ 1 := by
    intro n
    by_cases hn : N n = 0
    · simp [hn]
    · rw [div_le_one (show (0 : ℝ) < N n by exact_mod_cast Nat.pos_of_ne_zero hn)]
      exact_mod_cast prefixCount_mono Set.inter_subset_right n
  calc
    _ = liminf lower atTop := hlower.liminf_eq.symm
    _ ≤ liminf (fun n => (D n : ℝ) / (N n : ℝ)) atTop :=
      liminf_le_liminf hcompare hlower.isBoundedUnder_ge
        (isCoboundedUnder_ge_of_le atTop hDle)

end Exact

end GenLimit.PatientMachine.Batch
