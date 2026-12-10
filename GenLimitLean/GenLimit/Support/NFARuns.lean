import Mathlib.Computability.NFA

/-!
# Runs of a nondeterministic finite automaton

Membership in Mathlib's `NFA.evalFrom` written as the existence of a run,
a sequence of states indexed by `ℕ` (`mem_evalFrom_iff_run`), and the
composition of runs (`mem_evalFrom_append`). Mathlib has
`NFA.evalFrom_append_singleton` and the type-valued `NFA.Path`, but no
run with indexed positions.

Paper-independent; first used for P47 (Alexandra Butoi and Ryan
Cotterell), in the proof of Theorem 2 on partially-ordered automata.
-/

namespace GenLimit.Support

variable {σ : Type*}

/-- Membership in `evalFrom` is the existence of a run: a sequence of states
starting in `S`, following `M.step` on each letter of `w`, and ending at `q`. -/
theorem mem_evalFrom_iff_run {Q : Type*} (M : NFA σ Q) (w : List σ) :
    ∀ (S : Set Q) (q : Q), q ∈ M.evalFrom S w ↔
      ∃ run : ℕ → Q, run 0 ∈ S ∧
        (∀ i (h : i < w.length), run (i + 1) ∈ M.step (run i) w[i]) ∧ run w.length = q := by
  induction w with
  | nil =>
    intro S q
    simp only [NFA.evalFrom_nil, List.length_nil, Nat.not_lt_zero, IsEmpty.forall_iff,
      implies_true, true_and]
    constructor
    · intro h
      exact ⟨fun _ => q, h, rfl⟩
    · rintro ⟨run, h0, rfl⟩
      exact h0
  | cons a w ih =>
    intro S q
    rw [NFA.evalFrom_cons, ih]
    constructor
    · rintro ⟨run, h0, hstep, hend⟩
      obtain ⟨p, hp, hpa⟩ := NFA.mem_stepSet.mp h0
      refine ⟨fun i => Nat.casesOn i p run, hp, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero => exact hpa
        | succ i => exact hstep i (by simp at hi; omega)
      · exact hend
    · rintro ⟨run, h0, hstep, hend⟩
      refine ⟨fun i => run (i + 1), NFA.mem_stepSet.mpr ⟨run 0, h0, hstep 0 (by simp)⟩, ?_,
        hend⟩
      intro i hi
      exact hstep (i + 1) (by simp; omega)

/-- Composing runs: a state reached from `S` on `u`, followed by a run from
it on `v`, is reached from `S` on `u ++ v`. -/
theorem mem_evalFrom_append {Q : Type*} (M : NFA σ Q) {S : Set Q} {q r : Q} {u v : List σ}
    (hq : q ∈ M.evalFrom S u) (hr : r ∈ M.evalFrom {q} v) : r ∈ M.evalFrom S (u ++ v) := by
  have e : M.evalFrom S (u ++ v) = M.evalFrom (M.evalFrom S u) v := by
    simp only [NFA.evalFrom, List.foldl_append]
  rw [e]
  obtain ⟨run, h0, hstep, hend⟩ := (mem_evalFrom_iff_run M v {q} r).mp hr
  rw [Set.mem_singleton_iff] at h0
  exact (mem_evalFrom_iff_run M v _ r).mpr ⟨run, h0 ▸ hq, hstep, hend⟩

end GenLimit.Support
