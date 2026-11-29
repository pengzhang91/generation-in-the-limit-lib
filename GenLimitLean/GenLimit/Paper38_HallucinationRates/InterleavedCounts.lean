import GenLimit.Paper38_HallucinationRates.InterleavedBinnedTarget
import GenLimit.Support.SumStreamCounts

/-! # Component output counts and local input progress -/

namespace GenLimit.HallucinationRates.JointAdversary

open GenLimit.Generic GenLimit.Support InterleavingSchedule
open scoped Classical

theorem state_processed (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (R : BaseRule Q G) (n : ℕ) :
    (state Q G R n).processed = List.ofFn (fun i : Fin n => prediction G (stream Q G R) i) := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [state, next_processed, ← stream_history, historyPredictionList_stream]

theorem state_left_count (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (R : BaseRule Q G) (n : ℕ) :
    (leftHistory (state Q G R n).processed).length =
      Nat.count (fun t => (prediction G (stream Q G R) t).isLeft) n := by
  rw [state_processed, leftHistory_ofFn_length]

theorem state_right_count (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (R : BaseRule Q G) (n : ℕ) :
    (rightHistory (state Q G R n).processed).length =
      Nat.count (fun t => (prediction G (stream Q G R) t).isRight) n := by
  rw [state_processed, rightHistory_ofFn_length]

theorem next_localInputs_le {Q : BoxBudget} {G : FreshGenerator (Word Q)}
    (R : BaseRule Q G) (S : State Q G) : S.localInputs ≤ (next R S).localInputs := by
  unfold next
  split
  · split
    · exact le_rfl
    · exact le_rfl
    · exact Nat.le_succ _
  · split
    · exact le_rfl
    · exact Nat.le_succ _

theorem state_localInputs_mono (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (R : BaseRule Q G) : Monotone (fun n => (state Q G R n).localInputs) :=
  monotone_nat_of_le_succ (fun n => next_localInputs_le R (state Q G R n))

theorem binnedUnbounded_of_right_infinite (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (R : BaseRule Q G)
    (hR : {t | (prediction G (stream Q G R) t).isRight}.Infinite) : BinnedUnbounded Q G R := by
  intro m
  obtain ⟨t, ht⟩ := Nat.surjective_count_of_infinite_setOf hR (2 * m + 2)
  refine ⟨t, ?_⟩
  have hp := (state Q G R t).progress
  rw [state_right_count, ht] at hp
  have hb := binnedProgress_bound (2 * m + 2)
  omega

theorem output_component_infinite (Q : BoxBudget) (G : FreshGenerator (Word Q)) (R : BaseRule Q G) :
    {t | (prediction G (stream Q G R) t).isLeft}.Infinite ∨
      {t | (prediction G (stream Q G R) t).isRight}.Infinite := by
  by_contra h
  have hL := Set.not_infinite.mp (not_or.mp h).1
  have hR := Set.not_infinite.mp (not_or.mp h).2
  have hu : (Set.univ : Set ℕ) ⊆
      {t | (prediction G (stream Q G R) t).isLeft} ∪
        {t | (prediction G (stream Q G R) t).isRight} := by
    intro t _
    change (prediction G (stream Q G R) t).isLeft = true ∨
      (prediction G (stream Q G R) t).isRight = true
    cases prediction G (stream Q G R) t <;> simp
  exact Set.infinite_univ ((hL.union hR).subset hu)

theorem binnedUnbounded_of_infinite_advances (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (R : BaseRule Q G)
    (hA : {t | (state Q G R t).localInputs < (state Q G R (t + 1)).localInputs}.Infinite) :
    BinnedUnbounded Q G R := by
  intro m
  by_contra h
  have hlt : ∀ t, (state Q G R t).localInputs < m := by
    intro t
    exact Nat.lt_of_not_ge (fun ht => h ⟨t, ht⟩)
  have hm := state_localInputs_mono Q G R
  have hinj : Set.InjOn (fun t => (state Q G R t).localInputs)
      {t | (state Q G R t).localInputs < (state Q G R (t + 1)).localInputs} := by
    intro a ha b hb hab
    rcases lt_trichotomy a b with hab' | hab' | hab'
    · have hh := hm (show a + 1 ≤ b by omega)
      dsimp only at hh hab
      change (state Q G R a).localInputs < (state Q G R (a + 1)).localInputs at ha
      omega
    · exact hab'
    · have hh := hm (show b + 1 ≤ a by omega)
      dsimp only at hh hab
      change (state Q G R b).localInputs < (state Q G R (b + 1)).localInputs at hb
      omega
  have hi := hA.image hinj
  apply hi
  apply (Finset.range m).finite_toSet.subset
  rintro _ ⟨t, _, rfl⟩
  exact Finset.mem_range.mpr (hlt t)

end GenLimit.HallucinationRates.JointAdversary
