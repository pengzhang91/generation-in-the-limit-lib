import GenLimit.Paper38_HallucinationRates.InterleavedBaseInvariant

/-! # The limit binned target of coherent adaptive choices

Once the local input count is unbounded, the finite prefixes determine a
single binned language. Each layer's data is read after that layer has been
completed. Prefix coherence proves independence from all later choices.
-/

namespace GenLimit.HallucinationRates.JointAdversary

open GenLimit.Generic GenLimit.Support
open scoped Classical

theorem state_input_agree_of_le (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (R : BaseRule Q G) (s t n : ℕ) (hst : s ≤ t) (hn : n < (state Q G R s).localInputs) :
    activeInput (state Q G R s).data n = activeInput (state Q G R t).data n := by
  have hp := rightHistory_prefix ((chain Q G R).toPrefixChain.prefix_of_le hst)
  change rightHistory (state Q G R s).history <+: rightHistory (state Q G R t).history at hp
  rw [(state Q G R s).input_eq, (state Q G R t).input_eq] at hp
  have he := (List.prefix_iff_getElem.mp hp).2 n (by simpa only [activeInputHistory_length] using hn)
  simpa only [activeInputHistory, List.getElem_ofFn] using he

theorem state_input_agree (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (R : BaseRule Q G) (s t n : ℕ) (hs : n < (state Q G R s).localInputs)
    (ht : n < (state Q G R t).localInputs) :
    activeInput (state Q G R s).data n = activeInput (state Q G R t).data n := by
  rcases le_total s t with hst | hts
  · exact state_input_agree_of_le Q G R s t n hst hs
  · exact (state_input_agree_of_le Q G R t s n hts ht).symm

def BinnedUnbounded (Q : BoxBudget) (G : FreshGenerator (Word Q)) (R : BaseRule Q G) : Prop :=
  ∀ m, ∃ t, m ≤ (state Q G R t).localInputs

noncomputable def completionTime (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (R : BaseRule Q G) (H : BinnedUnbounded Q G R) (i : ℕ) : ℕ :=
  Classical.choose (H (activeBoundary (i + 1)))

theorem completionTime_bound (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (R : BaseRule Q G) (H : BinnedUnbounded Q G R) (i : ℕ) :
    activeBoundary (i + 1) ≤ (state Q G R (completionTime Q G R H i)).localInputs :=
  Classical.choose_spec (H (activeBoundary (i + 1)))

noncomputable def layerData (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (R : BaseRule Q G) (H : BinnedUnbounded Q G R) (j : ℕ) : BinnedData (breadthBudget 1) :=
  if h : ∃ i, activeLayer i = j then (state Q G R (completionTime Q G R H (Classical.choose h))).data
  else ActiveBinnedProtocol.initialData

theorem layerData_active (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (R : BaseRule Q G) (H : BinnedUnbounded Q G R) (i : ℕ) :
    layerData Q G R H (activeLayer i) = (state Q G R (completionTime Q G R H i)).data := by
  unfold layerData
  rw [dif_pos (show ∃ k, activeLayer k = activeLayer i from ⟨i, rfl⟩)]
  rw [activeLayer_injective (Classical.choose_spec
    (show ∃ k, activeLayer k = activeLayer i from ⟨i, rfl⟩))]

noncomputable def finalData (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (R : BaseRule Q G) (H : BinnedUnbounded Q G R) : BinnedData (breadthBudget 1) where
  label := fun j => (layerData Q G R H j).label j
  label_lt := fun j => (layerData Q G R H j).label_lt j
  choice := fun j => (layerData Q G R H j).choice j
  choice_lt := fun j k hk => (layerData Q G R H j).choice_lt j k hk

theorem finalData_word (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (R : BaseRule Q G) (H : BinnedUnbounded Q G R) (v : ActivePosition) :
    activeWord (finalData Q G R H) v =
      activeWord (state Q G R (completionTime Q G R H v.1)).data v := by
  simp only [activeWord, activeToken, BinnedData.optionalToken, finalData, layerData_active]

theorem finalData_input (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (R : BaseRule Q G) (H : BinnedUnbounded Q G R) (t n : ℕ)
    (hn : n < (state Q G R t).localInputs) :
    activeInput (finalData Q G R H) n = activeInput (state Q G R t).data n := by
  let v := activePositionOrder.symm n
  have he : n = activeBoundary v.1 + v.2.val := (activePositionOrder.apply_symm_apply n).symm
  have hc := completionTime_bound Q G R H v.1
  have hv := v.2.isLt
  have hb : activeBoundary (v.1 + 1) = activeBoundary v.1 + (activeLayer v.1 + 1) :=
    FiniteBlocks.offset_succ _ _
  have hnc : n < (state Q G R (completionTime Q G R H v.1)).localInputs := by omega
  change activeWord (finalData Q G R H) v = _
  rw [finalData_word]
  exact state_input_agree Q G R (completionTime Q G R H v.1) t n hnc hn

theorem mem_binnedTarget_iff (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (R : BaseRule Q G) (w : BlockWord) :
    w ∈ binnedTarget Q G R ↔ ∃ t, w ∈ rightHistory (state Q G R t).history := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, (mem_rightHistory _ _).mpr ?_⟩
    apply List.mem_toFinset.mp
    rw [← state_sample]
    exact Generic.mem_sample_iff.mpr ⟨t, Nat.lt_succ_self t, ht⟩
  · rintro ⟨t, ht⟩
    exact (chain Q G R).history_toFinset_subset_stream_range t
      (List.mem_toFinset.mpr ((mem_rightHistory _ _).mp ht))

theorem binnedTarget_eq (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (R : BaseRule Q G) (H : BinnedUnbounded Q G R) :
    binnedTarget Q G R = activeBinnedLanguage (finalData Q G R H) := by
  rw [← activeInput_range]
  ext w
  constructor
  · intro hw
    obtain ⟨t, ht⟩ := (mem_binnedTarget_iff Q G R w).mp hw
    rw [(state Q G R t).input_eq] at ht
    obtain ⟨n, hn⟩ := List.mem_ofFn.mp ht
    refine ⟨n, ?_⟩
    rw [finalData_input Q G R H t n n.isLt]
    exact hn
  · rintro ⟨n, rfl⟩
    obtain ⟨t, ht⟩ := H (n + 1)
    have hn : n < (state Q G R t).localInputs := by omega
    apply (mem_binnedTarget_iff Q G R _).mpr
    refine ⟨t, ?_⟩
    rw [(state Q G R t).input_eq]
    exact List.mem_ofFn.mpr ⟨⟨n, hn⟩, (finalData_input Q G R H t n hn).symm⟩

theorem binnedTarget_class (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (R : BaseRule Q G) (H : BinnedUnbounded Q G R) : binnedTarget Q G R ∈ activeBinnedClass :=
  ⟨finalData Q G R H, (binnedTarget_eq Q G R H).symm⟩

end GenLimit.HallucinationRates.JointAdversary
