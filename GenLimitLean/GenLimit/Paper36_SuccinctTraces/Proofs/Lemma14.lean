import GenLimit.Paper36_SuccinctTraces.Proofs.Basic

/-!
# P36 proofs: Lemma 14 (more live and reachable states)

Lowest priority: since the Level 1 decision of 9 Dec 2026, Theorem 5 is
proved by the length code and no main result uses Lemma 14.

Proof (pp. 20–21). Take `x ∈ L(M)` with `|x| ≥ n`, the number of live and
reachable states. Its run `q₀, …, q_t` visits only live and reachable states,
so some state repeats; let `s` be the first repetition, `q_s = q_i`, `i < s`,
so `q₀, …, q_{s-1}` are distinct. Split the transition
`q_{s-1} --x_s--> q_s`: add a state `q_new` with the transitions of `q_s` and
redirect that one transition to `q_new`. Here the new automaton has states
`Option Q` (`none` is `q_new`), and the projection `none ↦ q_s` is a
homomorphism onto `M`, so the language and liveness are unchanged. The prefix
`x_1 … x_i` still reaches the copy of `q_s` (its run never leaves
`q_{s-1}`), and `x_1 … x_s` reaches `q_new`. So the count grows by exactly
one. Iterate `k` times.
-/

namespace GenLimit.SuccinctTraces

variable {σ : Type}

namespace FinDFA

/-- The run of `u` does not visit the state `p` before its end. -/
def AvoidsBefore (M : FinDFA σ) (p : M.State) (u : List σ) : Prop :=
  ∀ m, m < u.length → M.dfa.eval (u.take m) ≠ p

/-- The first repetition on the run of a long accepted string: a reachable
state `p` (reached by `up`) and a letter `a` such that `r = δ(p, a)` is live
and reached by `ur`, and neither run visits `p` before its end. -/
theorem exists_split_data (M : FinDFA σ) {x : List σ} (hx : x ∈ M.language)
    (hlen : M.liveReachableCount ≤ x.length) :
    ∃ (up ur : List σ) (a : σ), M.AvoidsBefore (M.dfa.eval up) up ∧
      M.AvoidsBefore (M.dfa.eval up) ur ∧ M.dfa.eval ur = M.dfa.step (M.dfa.eval up) a ∧
      M.IsLive (M.dfa.step (M.dfa.eval up) a) := by
  sorry

open Classical in
/-- Split the transition `p --a--> δ(p, a)`: the new state `none` copies the
transitions of `δ(p, a)` and receives that one transition. -/
noncomputable def split (M : FinDFA σ) (p : M.State) (a : σ) : FinDFA σ where
  State := Option M.State
  dfa :=
    { step := fun s b =>
        match s with
        | none => some (M.dfa.step (M.dfa.step p a) b)
        | some q => if q = p ∧ b = a then none else some (M.dfa.step q b)
      start := some M.dfa.start
      accept := {s | s.getD (M.dfa.step p a) ∈ M.dfa.accept} }

/-- The projection `none ↦ δ(p, a)` of the split automaton onto `M`. -/
def splitProj (M : FinDFA σ) (p : M.State) (a : σ) (s : (M.split p a).State) : M.State :=
  Option.getD s (M.dfa.step p a)

theorem splitProj_step (M : FinDFA σ) (p : M.State) (a : σ) (s : (M.split p a).State)
    (b : σ) : M.splitProj p a ((M.split p a).dfa.step s b) = M.dfa.step (M.splitProj p a s) b := by
  classical
  cases s with
  | none => rfl
  | some q =>
    show Option.getD (if q = p ∧ b = a then none else some (M.dfa.step q b)) _ = _
    by_cases h : q = p ∧ b = a
    · obtain ⟨rfl, rfl⟩ := h
      simp [splitProj]
    · rw [if_neg h]
      rfl

theorem splitProj_evalFrom (M : FinDFA σ) (p : M.State) (a : σ) (s : (M.split p a).State)
    (y : List σ) :
    M.splitProj p a ((M.split p a).dfa.evalFrom s y) = M.dfa.evalFrom (M.splitProj p a s) y := by
  induction y generalizing s with
  | nil => rfl
  | cons b y ih =>
    show M.splitProj p a ((M.split p a).dfa.evalFrom ((M.split p a).dfa.step s b) y) =
      M.dfa.evalFrom (M.dfa.step (M.splitProj p a s) b) y
    rw [ih, splitProj_step]

theorem splitProj_eval (M : FinDFA σ) (p : M.State) (a : σ) (w : List σ) :
    M.splitProj p a ((M.split p a).dfa.eval w) = M.dfa.eval w :=
  splitProj_evalFrom M p a _ w

theorem split_language (M : FinDFA σ) (p : M.State) (a : σ) :
    (M.split p a).language = M.language := by
  ext x
  show M.splitProj p a ((M.split p a).dfa.eval x) ∈ M.dfa.accept ↔ M.dfa.eval x ∈ M.dfa.accept
  rw [splitProj_eval]

theorem split_isLive_iff (M : FinDFA σ) (p : M.State) (a : σ) (s : (M.split p a).State) :
    (M.split p a).IsLive s ↔ M.IsLive (M.splitProj p a s) := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, (splitProj_evalFrom M p a s y) ▸ hy⟩
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    show M.splitProj p a ((M.split p a).dfa.evalFrom s y) ∈ M.dfa.accept
    rw [splitProj_evalFrom]
    exact hy

/-- A run that does not visit `p` before its end is copied unchanged. -/
theorem split_eval_of_avoids (M : FinDFA σ) (p : M.State) (a : σ) {u : List σ}
    (hu : M.AvoidsBefore p u) : (M.split p a).dfa.eval u = some (M.dfa.eval u) := by
  classical
  induction u using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b ih =>
    have hw : M.AvoidsBefore p w := by
      intro m hm
      have := hu m (by simp; omega)
      rwa [List.take_append_of_le_length (by omega)] at this
    have hwp : M.dfa.eval w ≠ p := by
      have := hu w.length (by simp)
      rwa [List.take_left'] at this
      rfl
    rw [DFA.eval_append_singleton, DFA.eval_append_singleton, ih hw]
    show (if M.dfa.eval w = p ∧ b = a then none else some (M.dfa.step (M.dfa.eval w) b)) = _
    rw [if_neg fun h => hwp h.1]

/-- Splitting at the first repetition adds exactly one live and reachable
state. -/
theorem split_liveReachableCount (M : FinDFA σ) {up ur : List σ} {a : σ}
    (hup : M.AvoidsBefore (M.dfa.eval up) up) (hur : M.AvoidsBefore (M.dfa.eval up) ur)
    (hr : M.dfa.eval ur = M.dfa.step (M.dfa.eval up) a)
    (hlive : M.IsLive (M.dfa.step (M.dfa.eval up) a)) :
    (M.split (M.dfa.eval up) a).liveReachableCount = M.liveReachableCount + 1 := by
  sorry

end FinDFA

/-- Lemma 14 (pp. 20–21), by `k` splits. -/
theorem exists_finDFA_liveReachableCount_add [Finite σ] (M : FinDFA σ)
    (hinf : M.language.Infinite) (k : ℕ) :
    ∃ M' : FinDFA σ, M'.language = M.language ∧
      M'.liveReachableCount = M.liveReachableCount + k := by
  induction k with
  | zero => exact ⟨M, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨M', hlang, hcount⟩ := ih
    obtain ⟨x, hx, hlen⟩ := exists_mem_length_ge (hlang ▸ hinf) M'.liveReachableCount
    obtain ⟨up, ur, a, hup, hur, hr, hlive⟩ := M'.exists_split_data hx hlen
    refine ⟨M'.split (M'.dfa.eval up) a, (M'.split_language _ a).trans hlang, ?_⟩
    rw [M'.split_liveReachableCount hup hur hr hlive, hcount, Nat.add_assoc]

end GenLimit.SuccinctTraces
