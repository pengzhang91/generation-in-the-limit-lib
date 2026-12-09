import GenLimit.Paper36_SuccinctTraces.Results.Overview

/-!
# Succinct traces: non-vacuity probes

Small facts, proved outright, checking that the paper-local definitions are
neither vacuous nor trivially satisfied, and two refutations of printed
statements read literally:

* traces: `trace c [] = [c ε]`, and the trace of a two-letter string;
* the Coloring Lemma's palette is used in full: over `{0, 1}` the color of `ε`
  is `3 = k + 1` for `{0,1}*` and `1` for `{ε}`, so `paperColoring` separates
  `{ε} ⊊ {0,1}*` already at `x = ε`; a single color separates nothing;
* identification: a one-language family is identifiable with any coloring, and
  a constant learner fails on a two-language family;
* corrupted traces: an exact annotated presentation is an `ℓ`-corrupted one;
* Lemma 4's lower-bound automata and Example 1's languages on short strings;
* **Lemma 4 without nonempty languages is false** (an automaton with empty
  language below a nonempty one cannot be separated by any coloring);
* **Appendix B.1 as printed is false**: for `L(M) = {ε} ⊊ L(M') = Σ*` every
  pair of state colorings gives traces at distance at most `1 ≤ 2ℓ`.
-/

namespace GenLimit.SuccinctTraces.Probes

open GenLimit.SuccinctTraces GenLimit.SuccinctTraces.Results GenLimit.Generic

/-! ## Traces -/

theorem trace_nil {σ P : Type} (c : List σ → P) : trace c [] = [c []] :=
  rfl

theorem trace_pair {σ P : Type} (c : List σ → P) (a b : σ) :
    trace c [a, b] = [c [], c [a], c [a, b]] :=
  rfl

/-! ## The Coloring Lemma's colors -/

/-- Over `{0, 1}`, the empty string gets the top color `k + 1 = 3` in `{0,1}*`:
it is accepted and both letters are live. -/
theorem paperColorValue_univ_nil : paperColorValue (Set.univ : Set (List Bool)) [] = 3 := by
  have hpref : ∀ x : List Bool, x ∈ Pref (Set.univ : Set (List Bool)) :=
    fun x => ⟨[], trivial⟩
  simp [paperColorValue, isAccept, nextLive, hpref]

/-- In `{ε}` the empty string gets the bottom color `1`: it is accepted and no
letter is live. -/
theorem paperColorValue_singleton_nil :
    paperColorValue ({[]} : Set (List Bool)) [] = 1 := by
  have hpref : ([] : List Bool) ∈ Pref ({[]} : Set (List Bool)) := ⟨[], rfl⟩
  have hset : {a : Bool | [a] ∈ Pref ({[]} : Set (List Bool))} = ∅ := by
    ext a
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, Pref,
      Set.mem_singleton_iff, not_exists]
    intro t ht
    simp at ht
  simp [paperColorValue, isAccept, nextLive, hpref, hset]

/-- `paperColoring` separates `{ε} ⊊ {0,1}*` at `x = ε`. -/
theorem paperColoring_separates_nil :
    trace (paperColoring ({[]} : Set (List Bool))) [] ≠
      trace (paperColoring (Set.univ : Set (List Bool))) [] := by
  simp [trace, paperColoring, paperColorValue_univ_nil, paperColorValue_singleton_nil]

/-- A single color never separates: `{ε} ⊊ {0,1}*` violates the
distinguishable coloring condition for the one-color scheme. -/
theorem oneColor_not_distinguishable :
    ¬ DistinguishableColoring ({{[]}, Set.univ} : Set (Set (List Bool)))
      (fun _ _ => () : ColoringScheme Bool Unit) := by
  intro h
  have hss : ({[]} : Set (List Bool)) ⊂ Set.univ := by
    refine Set.ssubset_univ_iff.mpr fun he => ?_
    have : [true] ∈ ({[]} : Set (List Bool)) := he ▸ Set.mem_univ _
    simp at this
  obtain ⟨x, -, hx⟩ := h {[]} (by simp) Set.univ (by simp) hss
  exact hx (by simp [trace])

/-! ## Identification -/

/-- A family with a single language is identifiable with any coloring. -/
theorem constantFamily_identifiable {σ P : Type} (L : Set (List σ)) (c : ColoringScheme σ P) :
    IdentifiableWithTraces (fun _ => L) c :=
  ⟨fun _ => 0, fun _ _ _ => ⟨0, fun _ _ => rfl⟩⟩

/-- The unary strings `1^n` enumerate all of `{1}*`. -/
theorem replicate_presents_univ :
    Generic.Presents (fun n => List.replicate n ()) (Set.univ : Set (List Unit)) := by
  refine Set.eq_univ_of_forall fun x => ⟨x.length, ?_⟩
  exact List.eq_replicate_iff.mpr ⟨rfl, fun _ _ => rfl⟩ |>.symm

/-- The two-language family `{ε}, {1}*` used below. -/
def twoUnary : Generic.LanguageFamily (List Unit)
  | 0 => {[]}
  | _ + 1 => Set.univ

/-- The constant learner `0` fails on `{ε}, {1}*`, whatever the coloring:
identification is not trivially satisfied. -/
theorem constantLearner_fails {P : Type} (c : ColoringScheme Unit P) :
    ¬ IdentifiesWithTraces twoUnary c (fun _ => 0) := by
  intro h
  obtain ⟨T, hT⟩ := h 1 _ replicate_presents_univ
  have e : twoUnary 0 = twoUnary 1 := hT T le_rfl
  have : [()] ∈ twoUnary 0 := e ▸ Set.mem_univ _
  simp [twoUnary] at this

/-! ## Corrupted traces -/

theorem traceDist_self {P : Type} (a : List P) : traceDist a a = 0 := by
  induction a with
  | nil => rfl
  | cons x a ih => simpa [traceDist] using ih

/-- An exact annotated presentation carries `0 ≤ ℓ` corruptions. -/
theorem annotated_isCorruptedPresentation {σ P : Type} (ℓ : ℕ) (c : List σ → P)
    (K : Set (List σ)) (x : Generic.Stream (List σ)) (hx : Generic.Presents x K) :
    IsCorruptedPresentation ℓ c K (annotatedStream c x) :=
  ⟨hx, fun n => ⟨trace_length c (x n), by simp [annotatedStream, annotate, traceDist_self]⟩⟩

/-! ## Example 1 and Lemma 4's automata on short strings -/

/-- `1 ∉ L₁` but `1 ∈ L₂`: the chain of Example 1 is strict. -/
theorem exampleOne_one :
    [true] ∉ exampleOneFamily 1 ∧ [true] ∈ exampleOneFamily 2 := by
  simp [exampleOneFamily]

/-- `L(M₀) = {ε}` rejects the letter `1`, and `L(M₁)` accepts it. -/
theorem lowerBound_short :
    [(0 : Fin 1)] ∉ (lowerBoundFinDFA 1 0).language ∧
      [(0 : Fin 1)] ∈ (lowerBoundFinDFA 1 1).language := by
  simp [FinDFA.language, lowerBoundFinDFA, lowerBoundDFA, DFA.eval, DFA.evalFrom]

/-! ## Two literal readings that fail -/

/-- An automaton over `{1}` with a single state: it accepts every string. -/
def univDFA : FinDFA Unit where
  State := Unit
  dfa := ⟨fun _ _ => (), (), Set.univ⟩

/-- An automaton over `{1}` with no accepting state. -/
def emptyDFA : FinDFA Unit where
  State := Unit
  dfa := ⟨fun _ _ => (), (), ∅⟩

/-- An automaton over `{1}` accepting exactly `ε`: state `false` is initial and
accepting, state `true` is a rejecting sink. -/
def epsDFA : FinDFA Unit where
  State := Bool
  dfa := ⟨fun _ _ => true, false, {false}⟩

/-- The pair `M₀ = emptyDFA`, `M₁ = univDFA`. -/
def emptyUnivPair : Fin 2 → FinDFA Unit
  | 0 => emptyDFA
  | 1 => univDFA

theorem univDFA_language : univDFA.language = Set.univ :=
  Set.eq_univ_of_forall fun _ => trivial

theorem emptyDFA_language : emptyDFA.language = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ h => h

theorem epsDFA_language : epsDFA.language = {[]} := by
  ext x
  cases x with
  | nil => simp [FinDFA.language, epsDFA, DFA.eval, DFA.evalFrom]
  | cons a t =>
    have hfold : ∀ (t : List Unit), List.foldl (fun _ _ => true) true t = true := by
      intro t
      induction t with
      | nil => rfl
      | cons _ _ ih => exact ih
    simp [FinDFA.language, epsDFA, DFA.eval, DFA.evalFrom, hfold]

/-- **Lemma 4 needs nonempty languages.** For `L(M₀) = ∅ ⊊ L(M₁) = {1}*` no state
colorings satisfy the condition, since `L(M₀)` has no string. -/
theorem lemma_4_needs_nonempty :
    ∃ M : Fin 2 → FinDFA Unit, ∀ (P : Type) (c : ∀ i, (M i).State → P),
      ¬ StateDistinguishable M c := by
  refine ⟨emptyUnivPair, fun P c h => ?_⟩
  have hss : (emptyUnivPair 0).language ⊂ (emptyUnivPair 1).language := by
    change emptyDFA.language ⊂ univDFA.language
    rw [emptyDFA_language, univDFA_language]
    exact Set.empty_ssubset.mpr ⟨[], trivial⟩
  obtain ⟨x, hx, -⟩ := h 0 1 hss
  change x ∈ emptyDFA.language at hx
  rw [emptyDFA_language] at hx
  exact hx

/-- **Appendix B.1 as printed is false.** "For any `M, M'` with
`L(M) ⊊ L(M')` there is `x ∈ L(M)` with `d(trace_{c_M}(x), trace_{c_{M'}}(x)) > 2ℓ`"
fails for `L(M) = {ε} ⊊ L(M') = {1}*`, for every pair of state colorings: the
only string of `L(M)` has a trace of length one. The missing hypothesis is
Lemma 9's "`L(M)` contains a string of length at least `2ℓ`"
(`Results.section_B_1_corrected`). -/
theorem section_B_1_literal_false (ℓ : ℕ) (hℓ : 0 < ℓ) :
    ∃ M M' : FinDFA Unit, M.language ⊂ M'.language ∧
      ∀ (P : Type) (c : M.State → P) (c' : M'.State → P), ∀ x ∈ M.language,
        traceDist (M.stateTrace c x) (M'.stateTrace c' x) ≤ 2 * ℓ := by
  refine ⟨epsDFA, univDFA, ?_, fun P c c' x hx => ?_⟩
  · rw [epsDFA_language, univDFA_language]
    refine Set.ssubset_univ_iff.mpr fun he => ?_
    have : [()] ∈ ({[]} : Set (List Unit)) := he ▸ Set.mem_univ _
    simp at this
  · rw [epsDFA_language, Set.mem_singleton_iff] at hx
    subst hx
    have h1 : traceDist (epsDFA.stateTrace c []) (univDFA.stateTrace c' []) ≤ 1 := by
      unfold traceDist
      exact (List.length_filter_le _ _).trans (by simp [FinDFA.stateTrace, dfaStateTrace])
    omega

end GenLimit.SuccinctTraces.Probes
