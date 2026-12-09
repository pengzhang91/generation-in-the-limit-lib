import GenLimit.Paper36_SuccinctTraces.Proofs.Basic

/-!
# P36 proofs: the length code (Theorem 5 as printed)

The printed Theorem 5 does not need regularity. Let `m(L)` be the least index
of `L` in the family. The two-color coloring `c_L(w) = [|w| = m(L)]` puts its
only `1` at position `m(K)` of the trace of any string of length at least
`m(K)`. The learner outputs the position of the first `1` it sees. An
infinite target over a finite alphabet has a string of length at least `m(K)`,
so from the time it appears the guess is `m(K)`, and `F (m(K)) = K`.
-/

namespace GenLimit.SuccinctTraces

open GenLimit.Generic

variable {σ : Type}

open Classical in
/-- The least index of `L` in `F`, or `0` if `L` is not in the family. -/
noncomputable def leastIndexOf (F : Generic.LanguageFamily (List σ)) (L : Set (List σ)) : ℕ :=
  if h : ∃ j, F j = L then Nat.find h else 0

theorem leastIndexOf_spec (F : Generic.LanguageFamily (List σ)) (i : ℕ) :
    F (leastIndexOf F (F i)) = F i := by
  classical
  have h : ∃ j, F j = F i := ⟨i, rfl⟩
  simp only [leastIndexOf, dif_pos h]
  exact Nat.find_spec h

/-- The length code `c_L(w) = [|w| = m(L)]`, a two-color trace coloring
scheme. It depends on the language only. -/
noncomputable def lengthCode (F : Generic.LanguageFamily (List σ)) : ColoringScheme σ Bool :=
  fun L w => decide (w.length = leastIndexOf F L)

/-- The length-code trace of `x` contains a `1` iff `|x| ≥ m`. -/
theorem true_mem_lengthTrace (m : ℕ) (x : List σ) :
    true ∈ x.inits.map (fun w => decide (w.length = m)) ↔ m ≤ x.length := by
  induction x generalizing m with
  | nil => simp [eq_comm]
  | cons a l ih =>
    cases m with
    | zero => simp
    | succ m =>
      simp only [List.inits_cons, List.map_cons, List.map_map, Function.comp_def,
        List.length_cons, List.mem_cons, List.length_nil]
      have := ih m
      simp only [Nat.add_right_cancel_iff] at *
      constructor
      · rintro (h | h)
        · simp at h
        · exact Nat.succ_le_succ (this.mp h)
      · intro h
        exact Or.inr (this.mpr (Nat.le_of_succ_le_succ h))

/-- In the length-code trace of `x` with `|x| ≥ m`, the first `1` is at
position `m`. -/
theorem idxOf_lengthTrace (m : ℕ) (x : List σ) (h : m ≤ x.length) :
    (x.inits.map (fun w => decide (w.length = m))).idxOf true = m := by
  induction x generalizing m with
  | nil =>
    simp only [List.length_nil, Nat.le_zero] at h
    subst h
    simp
  | cons a l ih =>
    cases m with
    | zero => simp
    | succ m =>
      simp only [List.inits_cons, List.map_cons, List.map_map, Function.comp_def,
        List.length_cons, List.length_nil]
      rw [List.idxOf_cons]
      simp only [Nat.add_right_cancel_iff]
      have h' : m ≤ l.length := by simpa using h
      simp [ih m h']

/-- The learner for the length code: the position of the first `1` in some
observed trace, or `0` before any `1` has been seen. -/
noncomputable def lengthCodeLearner : TraceLearner σ Bool := fun h => by
  classical
  exact if hh : ∃ p ∈ h, true ∈ p.2 then (Classical.choose hh).2.idxOf true else 0

/-- Theorem 5 as printed, without regularity: the length code identifies every
countable family of infinite languages over a finite alphabet. -/
theorem lengthCode_identifiable [Finite σ] (F : Generic.LanguageFamily (List σ))
    (hinf : ∀ i, (F i).Infinite) : IdentifiableWithTraces F (lengthCode F) := by
  classical
  refine ⟨lengthCodeLearner, fun z x hx => ?_⟩
  obtain ⟨y, hy, hlen⟩ :=
    GenLimit.Support.StringLanguages.exists_mem_length_ge (hinf z) (leastIndexOf F (F z))
  obtain ⟨n, rfl⟩ := exists_eq_of_presents hx hy
  refine ⟨n + 1, fun t ht => ?_⟩
  have key : lengthCodeLearner (textPrefix (annotatedStream (lengthCode F (F z)) x) t) =
      leastIndexOf F (F z) := by
    have hex : ∃ p ∈ textPrefix (annotatedStream (lengthCode F (F z)) x) t, true ∈ p.2 :=
      ⟨annotate (lengthCode F (F z)) (x n), mem_textPrefix_iff.mpr ⟨n, by omega, rfl⟩,
        (true_mem_lengthTrace _ (x n)).mpr hlen⟩
    unfold lengthCodeLearner
    rw [dif_pos hex]
    obtain ⟨hmem, htrue⟩ := Classical.choose_spec hex
    obtain ⟨s, -, hs⟩ := mem_textPrefix_iff.mp hmem
    rw [← hs] at htrue ⊢
    exact idxOf_lengthTrace _ (x s) ((true_mem_lengthTrace _ (x s)).mp htrue)
  rw [key]
  exact leastIndexOf_spec F z

end GenLimit.SuccinctTraces
