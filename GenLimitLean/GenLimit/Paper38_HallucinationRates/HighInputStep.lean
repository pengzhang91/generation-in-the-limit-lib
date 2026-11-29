import GenLimit.Paper38_HallucinationRates.HighBoxes
import GenLimit.Paper38_HallucinationRates.FirstBoxVisits

/-! # A causal step of the zero-breadth box adversary -/

namespace GenLimit.HallucinationRates

open scoped Classical

noncomputable section

def HighIncomplete (Q : BoxBudget) (h : List (BoxWord Q)) (i : ℕ) : Prop :=
  (highSeen Q i h).card < Q.errors i ∨ (lowBox Q i \ h.toFinset).Nonempty

theorem highSeen_untouched (Q : BoxBudget) (h z : List (BoxWord Q)) :
    highSeen Q (untouchedBox Q h z) h = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  obtain ⟨hh, hm⟩ := Finset.mem_filter.mp hw
  exact (untouchedBox_avoids Q h z w ((mem_highBox Q _ _).mp hh).1).1 hm

theorem exists_highIncomplete (Q : BoxBudget) (h : List (BoxWord Q)) :
    ∃ i, HighIncomplete Q h i := by
  refine ⟨untouchedBox Q h [], Or.inl ?_⟩
  rw [highSeen_untouched]
  exact Q.errors_pos _

noncomputable def leastHighIncomplete (Q : BoxBudget) (h : List (BoxWord Q)) : ℕ :=
  Nat.find (exists_highIncomplete Q h)

theorem leastHighIncomplete_spec (Q : BoxBudget) (h : List (BoxWord Q)) :
    HighIncomplete Q h (leastHighIncomplete Q h) := Nat.find_spec (exists_highIncomplete Q h)

theorem leastHighIncomplete_le (Q : BoxBudget) (h : List (BoxWord Q)) (i : ℕ)
    (hi : HighIncomplete Q h i) : leastHighIncomplete Q h ≤ i :=
  Nat.find_min' (exists_highIncomplete Q h) hi

structure HighChoice (Q : BoxBudget) (G : FreshGenerator (BoxWord Q)) (h : List (BoxWord Q)) where
  word : BoxWord Q
  fresh : word ∉ h
  forbidden : ∀ i, word ∉ highForbidden Q G h i
  room : IsHighBoxWord Q word → (highSeen Q word.1 h).card < Q.errors word.1

noncomputable def highCompletionChoice (Q : BoxBudget) (G : FreshGenerator (BoxWord Q))
    (h : List (BoxWord Q)) (i : ℕ) (hi : HighIncomplete Q h i) :
    {c : HighChoice Q G h // c.word.1 = i} := by
  by_cases hl : (lowBox Q i \ h.toFinset).Nonempty
  · let w := hl.choose
    have hw := Finset.mem_sdiff.mp hl.choose_spec
    have hwi := (mem_lowBox Q i w).mp hw.1
    exact ⟨{
      word := w
      fresh := by simpa only [List.mem_toFinset] using hw.2
      forbidden := by
        intro j hj
        exact hwi.2 ((mem_highBox Q j w).mp (highForbidden_subset Q G h j hj)).2
      room := fun hh => False.elim (hwi.2 hh) }, hwi.1⟩
  · have hr : (highSeen Q i h).card < Q.errors i := hi.resolve_right hl
    let hex := highAllowed_nonempty Q G h i hr
    let w := hex.choose
    have hw := Finset.mem_sdiff.mp hex.choose_spec
    have hwi := (mem_highBox Q i w).mp hw.1
    have hn := not_or.mp (fun hh => hw.2 (Finset.mem_union.mpr hh))
    exact ⟨{
      word := w
      fresh := fun hm => hn.1 (Finset.mem_filter.mpr ⟨hw.1, hm⟩)
      forbidden := by
        intro j hj
        have hji := (mem_highBox Q j w).mp (highForbidden_subset Q G h j hj) |>.1
        have heq : j = i := hji.symm.trans hwi.1
        apply hn.2
        simpa only [heq] using hj
      room := by intro _; rw [hwi.1]; exact hr }, hwi.1⟩

def highAvailable (Q : BoxBudget) (G : FreshGenerator (BoxWord Q))
    (h : List (BoxWord Q)) (i : ℕ) : Finset (BoxWord Q) :=
  highBox Q i \ (h.toFinset ∪ listOutputs G h)

theorem mem_highAvailable (Q : BoxBudget) (G : FreshGenerator (BoxWord Q))
    (h : List (BoxWord Q)) (i : ℕ) (w : BoxWord Q) :
    w ∈ highAvailable Q G h i ↔ w ∈ highBox Q i ∧ w ∉ h ∧ w ∉ listOutputs G h := by
  simp only [highAvailable, Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset]
  tauto

noncomputable def highAvailableChoice (Q : BoxBudget) (G : FreshGenerator (BoxWord Q))
    (h : List (BoxWord Q)) (i : ℕ) (hr : (highSeen Q i h).card < Q.errors i)
    (ha : (highAvailable Q G h i).Nonempty) :
    {c : HighChoice Q G h // c.word ∈ highBox Q i ∧ c.word ∉ listOutputs G h} := by
  let w := ha.choose
  have hw := (mem_highAvailable Q G h i w).mp ha.choose_spec
  exact ⟨{
    word := w
    fresh := hw.2.1
    forbidden := fun j hj => hw.2.2 (highForbidden_subset_outputs Q G h j hj)
    room := by intro _; rw [((mem_highBox Q i w).mp hw.1).1]; exact hr }, hw.1, hw.2.2⟩

theorem highAvailable_untouched (Q : BoxBudget) (G : FreshGenerator (BoxWord Q))
    (h : List (BoxWord Q)) :
    (highAvailable Q G h (untouchedBox Q h (historyPredictionList G h))).Nonempty := by
  let i := untouchedBox Q h (historyPredictionList G h)
  let w : BoxWord Q := ⟨i, ⟨0, by have := Q.positive i; omega⟩⟩
  have ha := untouchedBox_avoids Q h (historyPredictionList G h) w rfl
  refine ⟨w, (mem_highAvailable Q G h i w).mpr ⟨?_, ha.1, ?_⟩⟩
  · exact (mem_highBox Q i w).mpr ⟨rfl, by have := Q.errors_pos i; dsimp [IsHighBoxWord, w]; omega⟩
  · rw [← historyPredictionList_toFinset]
    simpa only [List.mem_toFinset] using ha.2

structure HighInputStep (Q : BoxBudget) (G : FreshGenerator (BoxWord Q)) (h : List (BoxWord Q))
    extends HighChoice Q G h where
  cleanup : NewOutputBox Q G h → word.1 = leastHighIncomplete Q h
  ordinary : ¬NewOutputBox Q G h → word ∉ listOutputs G h
  mirror : ¬NewOutputBox Q G h →
    (highSeen Q (evalList G h).1 h).card < Q.errors (evalList G h).1 →
    (highAvailable Q G h (evalList G h).1).Nonempty → word ∈ highBox Q (evalList G h).1

noncomputable def highInputStep (Q : BoxBudget) (G : FreshGenerator (BoxWord Q))
    (h : List (BoxWord Q)) : HighInputStep Q G h := by
  by_cases hc : NewOutputBox Q G h
  · let c := highCompletionChoice Q G h (leastHighIncomplete Q h) (leastHighIncomplete_spec Q h)
    exact {
      toHighChoice := c.val
      cleanup := fun _ => c.property
      ordinary := fun hn => False.elim (hn hc)
      mirror := fun hn => False.elim (hn hc) }
  · let i := (evalList G h).1
    by_cases hm : (highSeen Q i h).card < Q.errors i ∧ (highAvailable Q G h i).Nonempty
    · let c := highAvailableChoice Q G h i hm.1 hm.2
      exact {
        toHighChoice := c.val
        cleanup := fun hh => False.elim (hc hh)
        ordinary := fun _ => c.property.2
        mirror := fun _ _ _ => c.property.1 }
    · let j := untouchedBox Q h (historyPredictionList G h)
      have hr : (highSeen Q j h).card < Q.errors j := by
        rw [highSeen_untouched]
        exact Q.errors_pos j
      let c := highAvailableChoice Q G h j hr (highAvailable_untouched Q G h)
      exact {
        toHighChoice := c.val
        cleanup := fun hh => False.elim (hc hh)
        ordinary := fun _ => c.property.2
        mirror := fun _ hroom hav => False.elim (hm ⟨hroom, hav⟩) }

end

end GenLimit.HallucinationRates
