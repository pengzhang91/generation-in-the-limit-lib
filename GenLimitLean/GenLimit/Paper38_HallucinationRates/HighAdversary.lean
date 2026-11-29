import GenLimit.Paper38_HallucinationRates.HighInputStep
import GenLimit.Paper38_HallucinationRates.BinnedAdversary

/-! # The high-word adversary and its injective limit stream -/

namespace GenLimit.HallucinationRates

open GenLimit.Generic GenLimit.Support
open scoped Classical

noncomputable def highHistory (Q : BoxBudget) (G : FreshGenerator (BoxWord Q)) : ℕ → List (BoxWord Q)
  | 0 => []
  | n + 1 => highHistory Q G n ++ [(highInputStep Q G (highHistory Q G n)).word]

@[simp] theorem highHistory_length (Q : BoxBudget) (G : FreshGenerator (BoxWord Q)) (n : ℕ) :
    (highHistory Q G n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [highHistory, ih]

noncomputable def highChain (Q : BoxBudget) (G : FreshGenerator (BoxWord Q)) : HistoryChain (BoxWord Q) where
  history := highHistory Q G
  prefix_succ := fun _ => List.prefix_append _ _
  le_length := fun n => (highHistory_length Q G n).ge

noncomputable def highStream (Q : BoxBudget) (G : FreshGenerator (BoxWord Q)) : Stream (BoxWord Q) :=
  (highChain Q G).stream

theorem highHistory_nodup (Q : BoxBudget) (G : FreshGenerator (BoxWord Q)) (n : ℕ) :
    (highHistory Q G n).Nodup := by
  induction n with
  | zero => simp [highHistory]
  | succ n ih =>
    rw [highHistory, List.nodup_append]
    refine ⟨ih, by simp, ?_⟩
    intro a ha b hb hab
    have hb' : b = (highInputStep Q G (highHistory Q G n)).word := by simpa using hb
    exact (highInputStep Q G (highHistory Q G n)).fresh ((hab.trans hb') ▸ ha)


theorem highHistory_avoids_forbidden (Q : BoxBudget) (G : FreshGenerator (BoxWord Q))
    (n i : ℕ) {w : BoxWord Q} (hw : w ∈ highForbidden Q G (highHistory Q G n) i) :
    w ∉ highHistory Q G n := by
  induction n with
  | zero => simp [highHistory]
  | succ n ih =>
    have hs := highForbidden_append_subset Q G (highHistory Q G n)
      (highInputStep Q G (highHistory Q G n)).word i hw
    rcases Finset.mem_insert.mp hs with hwnew | hwold
    · rw [hwnew]
      exact evalList_fresh G _
    · intro hm
      rcases List.mem_append.mp hm with hm | hm
      · exact ih hwold hm
      · have heq : w = (highInputStep Q G (highHistory Q G n)).word := by simpa using hm
        exact (highInputStep Q G (highHistory Q G n)).forbidden i (heq ▸ hwold)

theorem highStream_injective (Q : BoxBudget) (G : FreshGenerator (BoxWord Q)) :
    Function.Injective (highStream Q G) := by
  intro a b hab
  let n := max a b + 1
  have ha : a < (highHistory Q G n).length := by simp only [highHistory_length]; dsimp [n]; omega
  have hb : b < (highHistory Q G n).length := by simp only [highHistory_length]; dsimp [n]; omega
  change (highChain Q G).stream a = (highChain Q G).stream b at hab
  rw [(highChain Q G).stream_eq_get n a ha, (highChain Q G).stream_eq_get n b hb] at hab
  exact congrArg Fin.val ((highHistory_nodup Q G n).get_inj_iff.mp hab)

theorem highStream_eq_step (Q : BoxBudget) (G : FreshGenerator (BoxWord Q)) (n : ℕ) :
    highStream Q G n = (highInputStep Q G (highHistory Q G n)).word := by
  have hn : n < ((highChain Q G).history (n + 1)).length := by
    change n < (highHistory Q G (n + 1)).length
    simp
  rw [highStream, (highChain Q G).stream_eq_get (n + 1) n hn]
  change (highHistory Q G (n + 1)).get ⟨n, hn⟩ = _
  simp only [List.get_eq_getElem, highHistory]
  rw [List.getElem_append_right (by simp)]
  simp

theorem highStream_sample (Q : BoxBudget) (G : FreshGenerator (BoxWord Q)) (n : ℕ) :
    Generic.sample (highStream Q G) n = (highHistory Q G n).toFinset := by
  have h := (highChain Q G).sample_stream_at_history n
  change Generic.sample (highStream Q G) (highHistory Q G n).length = _ at h
  simpa only [highHistory_length] using h

theorem highStream_history (Q : BoxBudget) (G : FreshGenerator (BoxWord Q)) (n : ℕ) :
    List.ofFn (fun i : Fin n => highStream Q G i) = highHistory Q G n := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp only [List.getElem_ofFn]
    exact (highChain Q G).stream_eq_get n i hi'


theorem highStream_enumeration (Q : BoxBudget) (G : FreshGenerator (BoxWord Q)) :
    Enumeration (highStream Q G) (Set.range (highStream Q G)) := ⟨highStream_injective Q G, rfl⟩

theorem highForbidden_not_target (Q : BoxBudget) (G : FreshGenerator (BoxWord Q))
    (n i : ℕ) {w : BoxWord Q} (hw : w ∈ highForbidden Q G (highHistory Q G n) i) :
    w ∉ Set.range (highStream Q G) := by
  rintro ⟨t, ht⟩
  let m := max n (t + 1)
  have hp := (highChain Q G).toPrefixChain.prefix_of_le (show n ≤ m from Nat.le_max_left _ _)
  have hw' := highForbidden_mono Q G hp i hw
  have hm : w ∈ highHistory Q G m := by
    have hs : w ∈ Generic.sample (highStream Q G) m :=
      Generic.mem_sample_iff.mpr ⟨t, by dsimp [m]; omega, ht⟩
    rwa [highStream_sample, List.mem_toFinset] at hs
  exact highHistory_avoids_forbidden Q G m i hw' hm


theorem highStream_ordinary_not_output (Q : BoxBudget) (G : FreshGenerator (BoxWord Q))
    (n : ℕ) (hn : ¬NewOutputBox Q G (highHistory Q G n)) : highStream Q G n ∉ outputSet G (highStream Q G) := by
  rw [highStream_eq_step]
  let h := highHistory Q G n
  let w := (highInputStep Q G h).word
  have ho : w ∉ listOutputs G h := (highInputStep Q G h).ordinary hn
  apply chain_not_output_of_prefix G (highChain Q G) (n + 1) (h ++ [w])
    (by exact ⟨[], by simp [h, w, highChain, highHistory]⟩) w (by simp)
  exact not_output_append G h w w (by simp) ho


end GenLimit.HallucinationRates
