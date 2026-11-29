import GenLimit.Paper38_HallucinationRates.BoxInputStep
import GenLimit.Paper38_HallucinationRates.BoxCounting
import GenLimit.Paper38_HallucinationRates.BinnedAdversary

/-! # The exact finite-box adversarial presentation -/

namespace GenLimit.HallucinationRates

open GenLimit.Generic GenLimit.Support
open scoped Classical

noncomputable def boxHistory (Q : BoxBudget) (G : FreshGenerator (BoxWord Q)) : ℕ → List (BoxWord Q)
  | 0 => []
  | n + 1 => boxHistory Q G n ++ [(boxInputStep Q G (boxHistory Q G n)).word]

@[simp] theorem boxHistory_length (Q : BoxBudget) (G : FreshGenerator (BoxWord Q)) (n : ℕ) :
    (boxHistory Q G n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [boxHistory, ih]

noncomputable def boxChain (Q : BoxBudget) (G : FreshGenerator (BoxWord Q)) : HistoryChain (BoxWord Q) where
  history := boxHistory Q G
  prefix_succ := fun _ => List.prefix_append _ _
  le_length := fun n => (boxHistory_length Q G n).ge

noncomputable def boxStream (Q : BoxBudget) (G : FreshGenerator (BoxWord Q)) : Stream (BoxWord Q) :=
  (boxChain Q G).stream

theorem boxHistory_nodup (Q : BoxBudget) (G : FreshGenerator (BoxWord Q)) (n : ℕ) :
    (boxHistory Q G n).Nodup := by
  induction n with
  | zero => simp [boxHistory]
  | succ n ih =>
    rw [boxHistory, List.nodup_append]
    refine ⟨ih, by simp, ?_⟩
    intro a ha b hb hab
    have hb' : b = (boxInputStep Q G (boxHistory Q G n)).word := by simpa using hb
    exact (boxInputStep Q G (boxHistory Q G n)).fresh ((hab.trans hb') ▸ ha)

theorem boxHistory_quota (Q : BoxBudget) (G : FreshGenerator (BoxWord Q)) (n i : ℕ) :
    boxListCount Q i (boxHistory Q G n) ≤ boxQuota Q i := by
  induction n with
  | zero => simp [boxHistory, boxListCount]
  | succ n ih =>
    rw [boxHistory, boxListCount_append, boxListCount_singleton]
    split_ifs with hi
    · have hroom := (boxInputStep Q G (boxHistory Q G n)).room
      rw [hi] at hroom
      omega
    · omega

theorem boxHistory_avoids_forbidden (Q : BoxBudget) (G : FreshGenerator (BoxWord Q))
    (n i : ℕ) {w : BoxWord Q} (hw : w ∈ boxForbidden Q G (boxHistory Q G n) i) :
    w ∉ boxHistory Q G n := by
  induction n with
  | zero => simp [boxHistory]
  | succ n ih =>
    have hs := boxForbidden_append_subset Q G (boxHistory Q G n)
      (boxInputStep Q G (boxHistory Q G n)).word i hw
    rcases Finset.mem_insert.mp hs with hwnew | hwold
    · rw [hwnew]
      exact evalList_fresh G _
    · intro hm
      rcases List.mem_append.mp hm with hm | hm
      · exact ih hwold hm
      · have heq : w = (boxInputStep Q G (boxHistory Q G n)).word := by simpa using hm
        exact (boxInputStep Q G (boxHistory Q G n)).forbidden i (heq ▸ hwold)

theorem boxStream_injective (Q : BoxBudget) (G : FreshGenerator (BoxWord Q)) :
    Function.Injective (boxStream Q G) := by
  intro a b hab
  let n := max a b + 1
  have ha : a < (boxHistory Q G n).length := by simp only [boxHistory_length]; dsimp [n]; omega
  have hb : b < (boxHistory Q G n).length := by simp only [boxHistory_length]; dsimp [n]; omega
  change (boxChain Q G).stream a = (boxChain Q G).stream b at hab
  rw [(boxChain Q G).stream_eq_get n a ha, (boxChain Q G).stream_eq_get n b hb] at hab
  exact congrArg Fin.val ((boxHistory_nodup Q G n).get_inj_iff.mp hab)

theorem boxStream_eq_step (Q : BoxBudget) (G : FreshGenerator (BoxWord Q)) (n : ℕ) :
    boxStream Q G n = (boxInputStep Q G (boxHistory Q G n)).word := by
  have hn : n < ((boxChain Q G).history (n + 1)).length := by
    change n < (boxHistory Q G (n + 1)).length
    simp
  rw [boxStream, (boxChain Q G).stream_eq_get (n + 1) n hn]
  change (boxHistory Q G (n + 1)).get ⟨n, hn⟩ = _
  simp only [List.get_eq_getElem, boxHistory]
  rw [List.getElem_append_right (by simp)]
  simp

theorem boxStream_sample (Q : BoxBudget) (G : FreshGenerator (BoxWord Q)) (n : ℕ) :
    Generic.sample (boxStream Q G) n = (boxHistory Q G n).toFinset := by
  have h := (boxChain Q G).sample_stream_at_history n
  change Generic.sample (boxStream Q G) (boxHistory Q G n).length = _ at h
  simpa only [boxHistory_length] using h

theorem boxStream_history (Q : BoxBudget) (G : FreshGenerator (BoxWord Q)) (n : ℕ) :
    List.ofFn (fun i : Fin n => boxStream Q G i) = boxHistory Q G n := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp only [List.getElem_ofFn]
    exact (boxChain Q G).stream_eq_get n i hi'

theorem boxHistory_eventually_full (Q : BoxBudget) (G : FreshGenerator (BoxWord Q)) (i : ℕ) :
    ∃ n, boxListCount Q i (boxHistory Q G n) = boxQuota Q i := by
  by_contra h
  have hroom : ∀ n, boxListCount Q i (boxHistory Q G n) < boxQuota Q i := by
    intro n
    have hn : boxListCount Q i (boxHistory Q G n) ≠ boxQuota Q i := fun heq => h ⟨n, heq⟩
    exact lt_of_le_of_ne (boxHistory_quota Q G n i) hn
  let F := (Finset.range (i + 1)).biUnion (box Q)
  have hmem : ∀ n, boxStream Q G (n * n) ∈ F := by
    intro n
    rw [boxStream_eq_step]
    have hc : BoxCleanup (boxHistory Q G (n * n)).length := by
      rw [boxHistory_length]
      exact ⟨n, rfl⟩
    have hl := (boxInputStep Q G (boxHistory Q G (n * n))).cleanup hc
    apply Finset.mem_biUnion.mpr
    refine ⟨leastIncompleteBox Q (boxHistory Q G (n * n)), ?_, (mem_box Q _ _).mpr hl⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (leastIncompleteBox_le Q _ i (hroom _)))
  have hinf : (Set.range (fun n => boxStream Q G (n * n))).Infinite := by
    apply Set.infinite_range_of_injective
    intro a b hab
    have hs := boxStream_injective Q G hab
    nlinarith
  exact hinf (F.finite_toSet.subset (by rintro _ ⟨n, rfl⟩; exact hmem n))

theorem boxStream_target_class (Q : BoxBudget) (G : FreshGenerator (BoxWord Q)) :
    Set.range (boxStream Q G) ∈ boxClass Q := by
  intro i
  let S := (box Q i).filter (· ∈ Set.range (boxStream Q G))
  obtain ⟨T, hT⟩ := Generic.finset_eventually_subset_sample (stream := boxStream Q G) rfl S
    (fun w hw => (Finset.mem_filter.mp hw).2)
  rw [boxStream_sample] at hT
  have hsub : S ⊆ boxSeen Q i (boxHistory Q G T) := by
    intro w hw
    exact (mem_boxSeen Q i _ w).mpr ⟨List.mem_toFinset.mp (hT hw),
      (mem_box Q i w).mp (Finset.mem_filter.mp hw).1⟩
  have hupper : S.card ≤ boxQuota Q i := by
    have h := Finset.card_le_card hsub
    rw [boxSeen_card_eq Q i _ (boxHistory_nodup Q G T)] at h
    exact h.trans (boxHistory_quota Q G T i)
  obtain ⟨U, hU⟩ := boxHistory_eventually_full Q G i
  have hsub' : boxSeen Q i (boxHistory Q G U) ⊆ S := by
    intro w hw
    have hm := (mem_boxSeen Q i _ w).mp hw
    refine Finset.mem_filter.mpr ⟨(mem_box Q i w).mpr hm.2, ?_⟩
    exact (boxChain Q G).history_toFinset_subset_stream_range U (List.mem_toFinset.mpr hm.1)
  have hlower := Finset.card_le_card hsub'
  rw [boxSeen_card_eq Q i _ (boxHistory_nodup Q G U), hU] at hlower
  exact Nat.le_antisymm hupper hlower

theorem boxStream_enumeration (Q : BoxBudget) (G : FreshGenerator (BoxWord Q)) :
    Enumeration (boxStream Q G) (Set.range (boxStream Q G)) := ⟨boxStream_injective Q G, rfl⟩

theorem boxForbidden_not_target (Q : BoxBudget) (G : FreshGenerator (BoxWord Q))
    (n i : ℕ) {w : BoxWord Q} (hw : w ∈ boxForbidden Q G (boxHistory Q G n) i) :
    w ∉ Set.range (boxStream Q G) := by
  rintro ⟨t, ht⟩
  let m := max n (t + 1)
  have hp := (boxChain Q G).toPrefixChain.prefix_of_le (show n ≤ m from Nat.le_max_left _ _)
  have hw' := boxForbidden_mono Q G hp i hw
  have hm : w ∈ boxHistory Q G m := by
    have hs : w ∈ Generic.sample (boxStream Q G) m :=
      Generic.mem_sample_iff.mpr ⟨t, by dsimp [m]; omega, ht⟩
    rwa [boxStream_sample, List.mem_toFinset] at hs
  exact boxHistory_avoids_forbidden Q G m i hw' hm

theorem boxStream_ordinary_not_output (Q : BoxBudget) (G : FreshGenerator (BoxWord Q))
    (n : ℕ) (hn : ¬BoxCleanup n) : boxStream Q G n ∉ outputSet G (boxStream Q G) := by
  rw [boxStream_eq_step]
  let h := boxHistory Q G n
  let w := (boxInputStep Q G h).word
  have ho : w ∉ listOutputs G h := (boxInputStep Q G h).ordinary (by simpa [h] using hn)
  apply chain_not_output_of_prefix G (boxChain Q G) (n + 1) (h ++ [w])
    (by exact ⟨[], by simp [h, w, boxChain, boxHistory]⟩) w (by simp)
  exact not_output_append G h w w (by simp) ho

end GenLimit.HallucinationRates
