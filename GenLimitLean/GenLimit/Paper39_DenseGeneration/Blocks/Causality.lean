import GenLimit.Paper39_DenseGeneration.Blocks.Machine

import GenLimit.Core.GenericGeneration

/-! # Finite-history realization of the patient block machine

Both the focus decision and the book of reservations are determined by the
observed prefix. This gives a single finite-history operator for all streams.
-/

namespace GenLimit.DenseGeneration.Blocks

open PatientMachine
open scoped Classical

private theorem critical_eq {C : LanguageFamily} {a a' : ℕ → ℕ} {n : ℕ}
    (h : sample a n = sample a' n) : RecursiveCritical C a n = RecursiveCritical C a' n := by
  have hc : Consistent C a n = Consistent C a' n := by funext j; simp only [Consistent,h]
  funext i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => simp only [RecursiveCritical,hc]
    | succ i =>
      rw [RecursiveCritical,RecursiveCritical,hc]
      congr 1
      apply propext
      constructor
      · intro hh j hj
        rw [← ih j (by omega)]
        exact hh j hj
      · intro hh j hj
        rw [ih j (by omega)]
        exact hh j hj

theorem decision_prefix (C : LanguageFamily) {a a' : ℕ → ℕ} {t : ℕ} (old : State)
    (h : ∀ u ≤ t, a u = a' u) :
    PatientMachine.decide C a t old = PatientMachine.decide C a' t old := by
  have hnow := sample_eq_of_eq_on_prefix (stream₁ := a) (stream₂ := a') (t := t+1)
    (fun n hn => h n (by omega))
  have hold := sample_eq_of_eq_on_prefix (stream₁ := a) (stream₂ := a') (t := t)
    (fun n hn => h n (by omega))
  have hcon : Consistent C a (t+1) = Consistent C a' (t+1) := by funext j; simp only [Consistent,hnow]
  simp only [PatientMachine.decide,stableDecision,backtrackDecision,highestCritical,
    highestSurvivor,lowestConsistent,lowestConsistentInScope,survivingCriticalIndices,
    consistentIndices,criticalIndices,hcon,critical_eq (C := C) hnow,critical_eq (C := C) hold]

theorem move_prefix {O : OracleFamily} (rule : Rule O) {a a' : ℕ → ℕ} (t : ℕ)
    (old : Book) (d : Decision) (h : ∀ u ≤ t, a u = a' u) :
    move rule a t old d = move rule a' t old d := by
  unfold move
  rw [sample_eq_of_eq_on_prefix (t := t+1) (fun u hu => h u (by omega)),h t le_rfl]

theorem run_eq_of_input_prefix {O : OracleFamily} (rule : Rule O) {a a' : ℕ → ℕ} (t : ℕ)
    (h : ∀ u < t, a u = a' u) : run rule a t = run rule a' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hpre := ih (fun u hu => h u (by omega))
    have hle (u : ℕ) (hu : u ≤ t) := h u (Nat.lt_succ_of_le hu)
    simp only [run]
    rw [hpre,decision_prefix O.language _ hle,move_prefix rule t _ _ hle]

theorem output_eq_of_input_prefix {O : OracleFamily} (rule : Rule O) {a a' : ℕ → ℕ} (t : ℕ)
    (h : ∀ u ≤ t, a u = a' u) : output rule a t = output rule a' t := by
  have hpre := run_eq_of_input_prefix rule t (fun u hu => h u (Nat.le_of_lt hu))
  unfold output play decision
  rw [hpre,decision_prefix O.language _ h,move_prefix rule t _ _ h]

/-- Run a block rule from the finite tuple observed through the current round.
The initial value at the empty tuple is unused by the game. -/
noncomputable def historyOperator {O : OracleFamily} (rule : Rule O) : Generic.Generator ℕ
  | 0, _ => 0
  | t+1, hist => output rule (fun j => if h : j < t+1 then hist ⟨j,h⟩ else 0) t

theorem historyOutput_eq {O : OracleFamily} (rule : Rule O) (a : ℕ → ℕ) (t : ℕ) :
    Generic.historyOutput (historyOperator rule) a (t+1) = output rule a t := by
  apply output_eq_of_input_prefix
  intro u hu
  simp [Nat.lt_succ_of_le hu]

end GenLimit.DenseGeneration.Blocks
