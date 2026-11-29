import GenLimit.Paper38_HallucinationRates.BoxPolicy

/-! # Every completed generator box contributes at least half its words -/

namespace GenLimit.HallucinationRates

open scoped Classical

theorem boxListCount_zero_iff (Q : BoxBudget) (i : ℕ) (h : List (BoxWord Q)) :
    boxListCount Q i h = 0 ↔ ∀ w ∈ h, w.1 ≠ i := by
  simp [boxListCount, List.filter_eq_nil_iff]

theorem boxListCount_append_le (Q : BoxBudget) (i : ℕ) (h : List (BoxWord Q)) (w : BoxWord Q) :
    boxListCount Q i (h ++ [w]) ≤ boxListCount Q i h + 1 := by
  rw [boxListCount_append, boxListCount_singleton]
  split_ifs <;> omega

theorem untouchedBox_counts_zero (Q : BoxBudget) (h z : List (BoxWord Q)) :
    boxListCount Q (untouchedBox Q h z) h = 0 ∧ boxListCount Q (untouchedBox Q h z) z = 0 := by
  constructor <;> rw [boxListCount_zero_iff]
  · intro w hw heq
    exact (untouchedBox_avoids Q h z w heq).1 hw
  · intro w hw heq
    exact (untouchedBox_avoids Q h z w heq).2 hw

structure BoxRunInvariant (Q : BoxBudget) (h z : List (BoxWord Q)) : Prop where
  active : ∀ i, lastBox Q z = some i → boxListCount Q i h < boxListCount Q i z
  completed : ∀ i, 0 < boxListCount Q i z → lastBox Q z ≠ some i → Q.halfSize i ≤ boxListCount Q i z
  active_bound : ∀ i, lastBox Q z = some i → i ≤ h.length + z.length

theorem BoxRunInvariant.step (Q : BoxBudget) (h z : List (BoxWord Q))
    (H : BoxRunInvariant Q h z) (a : BoxWord Q) :
    BoxRunInvariant Q (h ++ [a]) (z ++ [(boxPolicy Q).choose (h ++ [a]) z]) := by
  let w := (boxPolicy Q).choose (h ++ [a]) z
  let i := boxToUse Q (h ++ [a]) z
  have hwi : w.1 = i := boxPolicy_layer Q _ _
  have hlast : lastBox Q (z ++ [w]) = some i := by simp [hwi]
  rcases boxToUse_cases Q (h ++ [a]) z with ⟨hcur, hav⟩ | ⟨hnew, hempty⟩
  · have hactive := H.active i hcur
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      have hji : j = i := Option.some.inj (hj.symm.trans hlast)
      subst j
      have hle := boxListCount_append_le Q i h a
      have hc : boxListCount Q i (z ++ [w]) = boxListCount Q i z + 1 := by simp [hwi]
      change boxListCount Q i (h ++ [a]) < boxListCount Q i (z ++ [w])
      omega
    · intro j hj hne
      have hji : i ≠ j := fun heq => hne (hlast.trans (congrArg some heq))
      have hc : boxListCount Q j (z ++ [w]) = boxListCount Q j z := by simp [hwi, hji]
      change 0 < boxListCount Q j (z ++ [w]) at hj
      rw [hc] at hj ⊢
      exact H.completed j hj (fun hh => hji (Option.some.inj (hcur.symm.trans hh)))
    · intro j hj
      have hji : j = i := Option.some.inj (hj.symm.trans hlast)
      have hb := H.active_bound i hcur
      subst j
      simp only [List.length_append, List.length_singleton]
      omega
  · have hz := untouchedBox_counts_zero Q (h ++ [a]) z
    change i = untouchedBox Q (h ++ [a]) z at hnew
    rw [← hnew] at hz
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      have hji : j = i := Option.some.inj (hj.symm.trans hlast)
      subst j
      change boxListCount Q i (h ++ [a]) < boxListCount Q i (z ++ [w])
      simp [hz.1, hwi, hz.2]
    · intro j hj hne
      have hji : i ≠ j := fun heq => hne (hlast.trans (congrArg some heq))
      have hc : boxListCount Q j (z ++ [w]) = boxListCount Q j z := by simp [hwi, hji]
      change 0 < boxListCount Q j (z ++ [w]) at hj
      rw [hc] at hj ⊢
      by_cases hcur : lastBox Q z = some j
      · have he := hempty j hcur
        have hb := boxAvailable_empty_bound Q (h ++ [a]) z j he
        have ha := H.active j hcur
        have hin := boxListCount_append_le Q j h a
        omega
      · exact H.completed j hj hcur
    · intro j hj
      have hji : j = i := Option.some.inj (hj.symm.trans hlast)
      have hb := untouchedBox_bound Q (h ++ [a]) z
      rw [← hnew] at hb
      subst j
      simp only [List.length_append, List.length_singleton] at hb ⊢
      omega

theorem boxPolicy_invariant (Q : BoxBudget) (h : List (BoxWord Q)) (n : ℕ) (hn : n ≤ h.length) :
    BoxRunInvariant Q (h.take n) (policyOutputs (boxPolicy Q) h n) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩ <;> simp [policyOutputs, lastBox, boxListCount]
  | succ n ih =>
    have hprev := ih (by omega)
    have hn' : n < h.length := by omega
    have hs := hprev.step Q (h.take n) (policyOutputs (boxPolicy Q) h n) h[n]
    simpa only [policyOutputs, List.take_succ_eq_append_getElem hn'] using hs

/-- An additional prediction without a new input preserves the invariant.
This supports generators for disjoint unions of language classes. -/
theorem BoxRunInvariant.idle (Q : BoxBudget) (h z : List (BoxWord Q))
    (H : BoxRunInvariant Q h z) :
    BoxRunInvariant Q h (z ++ [(boxPolicy Q).choose h z]) := by
  let w := (boxPolicy Q).choose h z
  let i := boxToUse Q h z
  have hwi : w.1 = i := boxPolicy_layer Q _ _
  have hlast : lastBox Q (z ++ [w]) = some i := by simp [hwi]
  rcases boxToUse_cases Q h z with ⟨hcur, _⟩ | ⟨hnew, hempty⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro j hj
      have hji : j = i := Option.some.inj (hj.symm.trans hlast)
      subst j
      have ha := H.active i hcur
      change boxListCount Q i h < boxListCount Q i (z ++ [w])
      simp only [boxListCount_append, boxListCount_singleton, hwi]
      omega
    · intro j hj hne
      have hji : i ≠ j := fun heq => hne (hlast.trans (congrArg some heq))
      have hc : boxListCount Q j (z ++ [w]) = boxListCount Q j z := by simp [hwi, hji]
      change 0 < boxListCount Q j (z ++ [w]) at hj
      rw [hc] at hj ⊢
      exact H.completed j hj (fun hh => hji (Option.some.inj (hcur.symm.trans hh)))
    · intro j hj
      have hji : j = i := Option.some.inj (hj.symm.trans hlast)
      have hb := H.active_bound i hcur
      subst j
      simp only [List.length_append, List.length_singleton]
      omega
  · have hz := untouchedBox_counts_zero Q h z
    change i = untouchedBox Q h z at hnew
    rw [← hnew] at hz
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      have hji : j = i := Option.some.inj (hj.symm.trans hlast)
      subst j
      change boxListCount Q i h < boxListCount Q i (z ++ [w])
      simp [hz.1, hwi, hz.2]
    · intro j hj hne
      have hji : i ≠ j := fun heq => hne (hlast.trans (congrArg some heq))
      have hc : boxListCount Q j (z ++ [w]) = boxListCount Q j z := by simp [hwi, hji]
      change 0 < boxListCount Q j (z ++ [w]) at hj
      rw [hc] at hj ⊢
      by_cases hcur : lastBox Q z = some j
      · have hb := boxAvailable_empty_bound Q h z j (hempty j hcur)
        have ha := H.active j hcur
        omega
      · exact H.completed j hj hcur
    · intro j hj
      have hji : j = i := Option.some.inj (hj.symm.trans hlast)
      have hb := untouchedBox_bound Q h z
      rw [← hnew] at hb
      subst j
      simp only [List.length_append, List.length_singleton]
      omega

end GenLimit.HallucinationRates
