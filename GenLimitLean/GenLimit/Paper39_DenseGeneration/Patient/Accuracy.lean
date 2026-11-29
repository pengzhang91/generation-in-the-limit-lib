import GenLimit.Paper39_DenseGeneration.Patient.Validity
import Mathlib.Order.Preorder.Finite

/-!
# Infinitely often accurate focus (Remark 3.17)

Accuracy concerns equality of languages, rather than equality of indices:
an indexed family may list the target more than once. We prove that every
tail of an exact-presentation run contains an accurate focus. The argument
uses the least focus index attained in that tail. If its critical language
were ever falsified, backtracking would produce a smaller index, contradicting
minimality. It therefore contains the presented target; eventual validity of
the focus gives the reverse inclusion.
-/

namespace GenLimit.PatientMachine

/-- When an old critical language is lost, backtracking below it is forced
provided another old critical language in scope survives. -/
theorem processRound_focus_lt_of_lost_critical
    {O : OracleFamily} {stream : ℕ → ℕ} {t i z : ℕ} {old : State}
    (hfocus : IsFocus O.language stream t old.scope old.focus)
    (hi : RecursiveCritical O.language stream t i)
    (hiscope : i < old.scope)
    (hlost : ¬ RecursiveCritical O.language stream (t + 1) i)
    (hzscope : z < old.scope)
    (hzold : RecursiveCritical O.language stream t z)
    (hznew : RecursiveCritical O.language stream (t + 1) z) :
    (processRound O stream t old).focus < i := by
  classical
  have hif : i ≤ old.focus := hfocus.2.2 i hiscope hi
  have hfnew : ¬ Consistent O.language stream (t + 1) old.focus := by
    intro hcon
    apply lost_recursiveCritical_suffix (Nat.le_succ t) hif hi hfocus.2.1 hlost
    exact (recursiveCritical_persists_iff_consistent
      (Nat.le_succ t) hfocus.2.1).2 hcon
  have hcon : (consistentIndices O.language stream (t + 1) old.scope).Nonempty :=
    ⟨z, mem_consistentIndices.mpr ⟨hzscope, recursiveCritical_consistent hznew⟩⟩
  have hsurv : (survivingCriticalIndices O.language stream t old.scope).Nonempty :=
    ⟨z, mem_survivingCriticalIndices.mpr ⟨hzscope, hzold, hznew⟩⟩
  have hs := highestSurvivor_spec (fallback := old.focus) hsurv
  have hlt : highestSurvivor O.language stream t old.scope old.focus < i := by
    by_contra hn
    exact lost_recursiveCritical_suffix (Nat.le_succ t) (Nat.le_of_not_gt hn)
      hi hs.2.1 hlost hs.2.2.1
  simpa only [processRound, decide, if_neg hfnew,
    backtrackDecision_of_survivor hcon hsurv] using hlt

/-- A lower bound on all future focus indices prevents an already critical
language at that index from being falsified. -/
theorem critical_persistent_of_focus_lower_bound
    {O : OracleFamily} {stream : ℕ → ℕ} {z i T : ℕ}
    (hP : Presents stream (O.language z))
    (hzcrit : ∀ t, T ≤ t → RecursiveCritical O.language stream t z)
    (hzscope : ∀ t, T ≤ t → z < (run O stream t).scope)
    (hi : RecursiveCritical O.language stream T i)
    (hlower : ∀ t, T ≤ t → i ≤ (run O stream t).focus) :
    ∀ t, T ≤ t → RecursiveCritical O.language stream t i := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact hi
  | succ t ht ih =>
    by_contra hlost
    have hf := run_focus_isFocus O hP t
    have hiscope : i < (run O stream t).scope := lt_of_le_of_lt (hlower t ht) hf.1
    have hlt := processRound_focus_lt_of_lost_critical hf ih hiscope hlost
      (hzscope t ht) (hzcrit t ht) (hzcrit (t + 1) (by omega))
    have hle := hlower (t + 1) (by omega)
    rw [run_succ] at hle
    omega

/-- Remark 3.17: every tail contains a time when the focus language equals
the target, for the same patient-scope machine as Theorem 3.15. -/
theorem remark_3_17
    (O : OracleFamily) {stream : ℕ → ℕ} {z : ℕ}
    (hP : Presents stream (O.language z)) :
    ∀ N, ∃ t, N ≤ t ∧ O.language (run O stream t).focus = O.language z := by
  classical
  obtain ⟨Tc, hcrit⟩ := target_eventually_recursiveCritical hP
  obtain ⟨Ts, hscope⟩ := target_eventually_in_scope O stream hP
  intro N
  let T := max N (max Tc Ts)
  have hNT : N ≤ T := le_max_left _ _
  have hcT : Tc ≤ T := le_trans (le_max_left _ _) (le_max_right _ _)
  have hsT : Ts ≤ T := le_trans (le_max_right _ _) (le_max_right _ _)
  have hex : ∃ i, ∃ t, T ≤ t ∧ (run O stream t).focus = i :=
    ⟨(run O stream T).focus, T, le_rfl, rfl⟩
  let i := Nat.find hex
  obtain ⟨u, hTu, hui⟩ := Nat.find_spec hex
  change (run O stream u).focus = i at hui
  have hlower : ∀ t, T ≤ t → i ≤ (run O stream t).focus := by
    intro t ht
    exact Nat.find_min' hex ⟨t, ht, rfl⟩
  have hf := run_focus_isFocus O hP u
  have hi : RecursiveCritical O.language stream u i := by
    simpa only [hui] using hf.2.1
  have hpersist := critical_persistent_of_focus_lower_bound hP
    (fun t ht => hcrit t (by omega))
    (fun t ht => hscope t (by omega)) hi
    (fun t ht => hlower t (le_trans hTu ht))
  have hsub : O.language i ⊆ O.language z := by
    rw [← hui]
    exact focus_subset_target hf (hscope u (by omega)) (hcrit u (by omega))
  have hsup : O.language z ⊆ O.language i := by
    intro x hx
    obtain ⟨Tx, hTx⟩ := eventually_mem_sample_of_presents hP hx
    exact recursiveCritical_consistent (hpersist (max u Tx) (le_max_left _ _))
      (hTx (max u Tx) (le_max_right _ _))
  exact ⟨u, le_trans hNT hTu, by rw [hui]; exact Set.Subset.antisymm hsub hsup⟩

/-- The accuracy times form an infinite set, in the literal sense used by
Remark 3.17. -/
theorem accurate_times_infinite
    (O : OracleFamily) {stream : ℕ → ℕ} {z : ℕ}
    (hP : Presents stream (O.language z)) :
    Set.Infinite {t | O.language (run O stream t).focus = O.language z} := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  obtain ⟨t, ht, heq⟩ := remark_3_17 O hP (n + 1)
  exact ⟨t, heq, by omega⟩

end GenLimit.PatientMachine
