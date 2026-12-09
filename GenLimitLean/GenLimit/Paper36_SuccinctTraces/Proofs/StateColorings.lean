import GenLimit.Paper36_SuccinctTraces.Proofs.Basic

/-!
# P36 proofs: state colorings (Lemma 4, Appendix B.1)

* The state colorings (7) and (20), evaluated at the state reached by `w`,
  are the trace colorings (6) and (13) of `L(M)` at `w`: liveness of
  `δ(q₀, w)` is `w ∈ Pref(L(M))`, and `δ(δ(q₀, w), y) = δ(q₀, wy)`.
* Lemma 4's lower bound (p. 12): `L(M₀) ⊊ ⋯ ⊊ L(M_k)`, and every string of
  `L(M_i)` stays in the initial state of `M_i` and of every `M_j`, `j > i`;
  so the initial-state colors are pairwise distinct (pigeonhole).
-/

namespace GenLimit.SuccinctTraces

variable {σ P : Type}

/-! ## Reached states and prefix sets -/

theorem FinDFA.evalFrom_eval (M : FinDFA σ) (w y : List σ) :
    M.dfa.evalFrom (M.dfa.eval w) y = M.dfa.eval (w ++ y) :=
  (M.dfa.evalFrom_of_append M.dfa.start w y).symm

theorem FinDFA.eval_mem_accept_iff (M : FinDFA σ) (w : List σ) :
    M.dfa.eval w ∈ M.dfa.accept ↔ w ∈ M.language :=
  Iff.rfl

theorem FinDFA.isLive_eval_iff (M : FinDFA σ) (w : List σ) :
    M.IsLive (M.dfa.eval w) ↔ w ∈ Pref M.language := by
  simp only [FinDFA.IsLive, FinDFA.evalFrom_eval, Pref, FinDFA.language, Set.mem_setOf_eq]

/-! ## The colorings (7) and (20) along a string -/

/-- The value (7) at `δ(q₀, w)` is the value (6) of `L(M)` at `w`. -/
theorem paperStateColorValue_eval (M : FinDFA σ) (w : List σ) :
    paperStateColorValue M (M.dfa.eval w) = paperColorValue M.language w := by
  classical
  have hset : {a : σ | M.IsLive (M.dfa.step (M.dfa.eval w) a)} =
      {a | w ++ [a] ∈ Pref M.language} := by
    ext a
    simp only [Set.mem_setOf_eq, ← DFA.eval_append_singleton, FinDFA.isLive_eval_iff]
  unfold paperStateColorValue paperColorValue isAccept nextLive
  rw [hset]
  by_cases h : w ∈ Pref M.language
  · rw [if_pos ((FinDFA.isLive_eval_iff M w).mpr h), if_pos h]
    rfl
  · rw [if_neg (mt (FinDFA.isLive_eval_iff M w).mp h), if_neg h]

theorem paperStateColoring_eval' [Fintype σ] (M : FinDFA σ) (w : List σ) :
    paperStateColoring M (M.dfa.eval w) = paperColoring M.language w := by
  simp only [paperStateColoring, paperColoring, paperStateColorValue_eval]

/-- The value (20) at `δ(q₀, w)` is the value (13) of `L(M)` at `w`. -/
theorem robustStateColorValue_eval (ℓ : ℕ) (M : FinDFA σ) (w : List σ) :
    robustStateColorValue ℓ M (M.dfa.eval w) = robustColorValue ℓ M.language w := by
  classical
  unfold robustStateColorValue robustColorValue robustIsAccept robustNextLive shortAccept
    shortPrefix
  simp only [FinDFA.evalFrom_eval, FinDFA.isLive_eval_iff]
  rfl

theorem robustStateColoring_eval' [Fintype σ] (ℓ : ℕ) (M : FinDFA σ) (w : List σ) :
    robustStateColoring ℓ M (M.dfa.eval w) = robustColoring ℓ M.language w := by
  simp only [robustStateColoring, robustColoring, robustStateColorValue_eval]

/-! ## Lemma 4's lower bound -/

theorem lowerBoundDFA_evalFrom_true (k i : ℕ) (x : List (Fin k)) :
    (lowerBoundDFA k i).evalFrom true x = true := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    show (lowerBoundDFA k i).evalFrom ((lowerBoundDFA k i).step true a) x = true
    simpa [lowerBoundDFA] using ih

theorem lowerBoundDFA_evalFrom_false (k i : ℕ) (x : List (Fin k)) :
    (lowerBoundDFA k i).evalFrom false x = false ↔ ∀ a ∈ x, a.val < i := by
  induction x with
  | nil => simp [DFA.evalFrom]
  | cons a x ih =>
    show (lowerBoundDFA k i).evalFrom ((lowerBoundDFA k i).step false a) x = false ↔ _
    by_cases ha : a.val < i
    · have e : (lowerBoundDFA k i).step false a = false := by simp [lowerBoundDFA, ha]
      rw [e, ih]
      simp [ha]
    · have e : (lowerBoundDFA k i).step false a = true := by simp [lowerBoundDFA, ha]
      rw [e, lowerBoundDFA_evalFrom_true]
      simp [ha]

theorem lowerBoundFinDFA_language' (k : ℕ) (i : Fin (k + 1)) :
    (lowerBoundFinDFA k i).language = {x | ∀ a ∈ x, a.val < i.val} := by
  ext x
  show (lowerBoundDFA k i).evalFrom false x ∈ ({false} : Set Bool) ↔ ∀ a ∈ x, a.val < i.val
  rw [Set.mem_singleton_iff, lowerBoundDFA_evalFrom_false]

/-- `L(M_i) ⊊ L(M_j)` for `i < j`: the letter `i + 1` (Lean `⟨i, _⟩`) is in
`L(M_j)` only. -/
theorem lowerBoundFinDFA_ssubset (k : ℕ) {i j : Fin (k + 1)} (hij : i < j) :
    (lowerBoundFinDFA k i).language ⊂ (lowerBoundFinDFA k j).language := by
  rw [lowerBoundFinDFA_language', lowerBoundFinDFA_language']
  have hij' : i.val < j.val := hij
  refine ⟨fun x hx a ha => lt_trans (hx a ha) hij', fun hsub => ?_⟩
  have hik : i.val < k := lt_of_lt_of_le hij' (Nat.lt_succ_iff.mp j.isLt)
  have hmem : [(⟨i.val, hik⟩ : Fin k)] ∈ {x : List (Fin k) | ∀ a ∈ x, a.val < j.val} := by
    simpa using hij'
  have := hsub hmem
  simp at this

/-- A string of `L(M_i)` stays in the initial state of `M_j` for `j ≥ i`, so its
state trace is constant. -/
theorem lowerBoundFinDFA_stateTrace (k : ℕ) {i j : Fin (k + 1)} (hij : i ≤ j)
    (c : (lowerBoundFinDFA k j).State → P) {x : List (Fin k)}
    (hx : x ∈ (lowerBoundFinDFA k i).language) :
    (lowerBoundFinDFA k j).stateTrace c x = List.replicate (x.length + 1) (c false) := by
  rw [lowerBoundFinDFA_language'] at hx
  simp only [FinDFA.stateTrace, dfaStateTrace]
  apply List.eq_replicate_iff.mpr
  refine ⟨by simp [List.length_inits], fun b hb => ?_⟩
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hb
  have hpre : w <+: x := (List.mem_inits w x).mp hw
  have hij' : i.val ≤ j.val := hij
  have e : (lowerBoundDFA k j).evalFrom false w = false :=
    (lowerBoundDFA_evalFrom_false k j w).mpr fun a ha =>
      lt_of_lt_of_le (hx a (hpre.subset ha)) hij'
  exact congrArg c e

/-- Lemma 4's lower bound (p. 12): the initial-state colors of `M₀, …, M_k` are
pairwise distinct. -/
theorem lowerBound_card (k : ℕ) (P : Type) [Fintype P]
    (c : ∀ i, (lowerBoundFinDFA k i).State → P)
    (h : StateDistinguishable (lowerBoundFinDFA k) c) : k + 1 ≤ Fintype.card P := by
  have key : ∀ i j : Fin (k + 1), i < j → c i false ≠ c j false := by
    intro i j hlt he
    obtain ⟨x, hx, hne⟩ := h i j (lowerBoundFinDFA_ssubset k hlt)
    apply hne
    rw [lowerBoundFinDFA_stateTrace k le_rfl (c i) hx,
      lowerBoundFinDFA_stateTrace k hlt.le (c j) hx, he]
  have hf : Function.Injective (fun i : Fin (k + 1) => c i false) := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact key i j hlt hij
    · exact key j i hlt hij.symm
  simpa using Fintype.card_le_of_injective _ hf

end GenLimit.SuccinctTraces
