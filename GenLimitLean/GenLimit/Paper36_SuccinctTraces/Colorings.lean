import GenLimit.Paper36_SuccinctTraces.Definitions

/-!
# The paper's explicit trace and state colorings

* Equations (4)–(6): `IsAccept_L`, `NextLive_L` and the trace coloring of the
  Coloring Lemma (Lemma 2), with values in `{1, …, k + 1}`.
* Equation (7): the state coloring of Lemma 4.
* Equations (8)–(13): the robust trace coloring of Lemma 9.
* Equations (16)–(20): the robust state coloring of Appendix B.1.

All counts are `Set.ncard` of finite sets (finite because the alphabet is
finite). The paper's color `v ∈ {1, …, m}` is stored as `v - 1 : Fin m`; the
`min` with `m - 1` never changes a value in range (bounds are stated in
`Results.Supporting`), it only makes the definitions total.
-/

namespace GenLimit.SuccinctTraces

variable {σ : Type}

/-! ## The Coloring Lemma's trace coloring (equations (4)–(6)) -/

open Classical in
/-- Equation (4): `IsAccept_L(x) = 1[x ∈ L]`. -/
noncomputable def isAccept (L : Set (List σ)) (x : List σ) : ℕ :=
  if x ∈ L then 1 else 0

/-- Equation (5): `NextLive_L(x) = |{a ∈ Σ : xa ∈ Pref(L)}|`. -/
noncomputable def nextLive (L : Set (List σ)) (x : List σ) : ℕ :=
  Set.ncard {a : σ | x ++ [a] ∈ Pref L}

open Classical in
/-- Equation (6) as a natural number in `{1, …, k + 1}`:
`IsAccept_L(x) + NextLive_L(x)` on `Pref(L)`, and `1` off it. -/
noncomputable def paperColorValue (L : Set (List σ)) (x : List σ) : ℕ :=
  if x ∈ Pref L then isAccept L x + nextLive L x else 1

/-- The trace coloring of Lemma 2 with palette `Fin (k + 1)`, `k = |Σ|`
(the paper's color `v` is `v - 1`). It depends on the language only, not on
the collection. -/
noncomputable def paperColoring [Fintype σ] :
    ColoringScheme σ (Fin (Fintype.card σ + 1)) :=
  fun L x => ⟨min (paperColorValue L x - 1) (Fintype.card σ),
    Nat.lt_succ_of_le (min_le_right _ _)⟩

/-! ## The state coloring of Lemma 4 (equation (7)) -/

open Classical in
/-- Equation (7) as a natural number: `IsAccept_M(q) + NextLive_M(q)` on live
states, `1` on dead states. -/
noncomputable def paperStateColorValue (M : FinDFA σ) (q : M.State) : ℕ :=
  if M.IsLive q then
    (if q ∈ M.dfa.accept then 1 else 0) + Set.ncard {a : σ | M.IsLive (M.dfa.step q a)}
  else 1

/-- The state coloring of Lemma 4 with palette `Fin (k + 1)`. -/
noncomputable def paperStateColoring [Fintype σ] (M : FinDFA σ) :
    M.State → Fin (Fintype.card σ + 1) :=
  fun q => ⟨min (paperStateColorValue M q - 1) (Fintype.card σ),
    Nat.lt_succ_of_le (min_le_right _ _)⟩

/-! ## The robust trace coloring of Lemma 9 (equations (8)–(13)) -/

/-- Equation (8): the number of suffixes `y` with `|y| ≤ 2ℓ` and `xy ∈ L`. -/
noncomputable def robustIsAccept (ℓ : ℕ) (L : Set (List σ)) (x : List σ) : ℕ :=
  Set.ncard {y : List σ | y.length ≤ 2 * ℓ ∧ x ++ y ∈ L}

/-- Equation (9): the number of suffixes `y` with `1 ≤ |y| ≤ 2ℓ + 1` and
`xy ∈ Pref(L)`. -/
noncomputable def robustNextLive (ℓ : ℕ) (L : Set (List σ)) (x : List σ) : ℕ :=
  Set.ncard {y : List σ | 1 ≤ y.length ∧ y.length ≤ 2 * ℓ + 1 ∧ x ++ y ∈ Pref L}

/-- Equation (10): the number of strings of `L` of length at most `2ℓ - 1`. -/
noncomputable def shortAccept (ℓ : ℕ) (L : Set (List σ)) : ℕ :=
  Set.ncard {y : List σ | y.length < 2 * ℓ ∧ y ∈ L}

/-- Equation (11): the number of strings of `Pref(L)` of length at most `2ℓ`. -/
noncomputable def shortPrefix (ℓ : ℕ) (L : Set (List σ)) : ℕ :=
  Set.ncard {y : List σ | y.length ≤ 2 * ℓ ∧ y ∈ Pref L}

open Classical in
/-- Equation (13) as a natural number in `{1, …, B}`. -/
noncomputable def robustColorValue (ℓ : ℕ) (L : Set (List σ)) (x : List σ) : ℕ :=
  if x ∈ Pref L then
    robustIsAccept ℓ L x + robustNextLive ℓ L x + shortAccept ℓ L + shortPrefix ℓ L
  else 1

/-- The robust trace coloring of Lemma 9 with palette `Fin B`,
`B = max(8ℓ + 4, 8k^{2ℓ+1})`. -/
noncomputable def robustColoring [Fintype σ] (ℓ : ℕ) :
    ColoringScheme σ (Fin (robustPaletteSize ℓ (Fintype.card σ))) :=
  fun L x => ⟨min (robustColorValue ℓ L x - 1) (robustPaletteSize ℓ (Fintype.card σ) - 1), by
    have h : 0 < robustPaletteSize ℓ (Fintype.card σ) :=
      lt_max_of_lt_left (Nat.succ_pos _)
    omega⟩

/-! ## The robust state coloring of Appendix B.1 (equations (16)–(20)) -/

open Classical in
/-- Equation (20) as a natural number, built from equations (16)–(19). -/
noncomputable def robustStateColorValue (ℓ : ℕ) (M : FinDFA σ) (q : M.State) : ℕ :=
  if M.IsLive q then
    Set.ncard {y : List σ | y.length ≤ 2 * ℓ ∧ M.dfa.evalFrom q y ∈ M.dfa.accept} +
      Set.ncard {y : List σ | 1 ≤ y.length ∧ y.length ≤ 2 * ℓ + 1 ∧
        M.IsLive (M.dfa.evalFrom q y)} +
      Set.ncard {y : List σ | y.length < 2 * ℓ ∧ M.dfa.eval y ∈ M.dfa.accept} +
      Set.ncard {y : List σ | y.length ≤ 2 * ℓ ∧ M.IsLive (M.dfa.eval y)}
  else 1

/-- The robust state coloring of Appendix B.1 with palette `Fin B`. -/
noncomputable def robustStateColoring [Fintype σ] (ℓ : ℕ) (M : FinDFA σ) :
    M.State → Fin (robustPaletteSize ℓ (Fintype.card σ)) :=
  fun q => ⟨min (robustStateColorValue ℓ M q - 1) (robustPaletteSize ℓ (Fintype.card σ) - 1), by
    have h : 0 < robustPaletteSize ℓ (Fintype.card σ) :=
      lt_max_of_lt_left (Nat.succ_pos _)
    omega⟩

end GenLimit.SuccinctTraces
