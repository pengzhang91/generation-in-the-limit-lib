import GenLimit.Core.Identification
import GenLimit.Core.GenericGeneration
import Mathlib.Computability.DFA
import Mathlib.Data.Set.Card
import Mathlib.Data.List.Infix

/-!
# Identification with succinct machine-independent traces: the model

Source: Moses Charikar, Jon Kleinberg and Chirag Pabbaraju, *Language
Identification with Succinct Machine-Independent Traces*, arXiv:2607.12443v1
(14 Jul 2026; COLT 2026, PMLR vol. 336), Sections 1–3 and Appendix B.

## Conventions shared by every file of this paper

* **Alphabet and strings.** The alphabet is a type `σ`; strings are `List σ`
  and a language is a `Set (List σ)`. The paper's alphabet is finite of size
  `k` (`[Fintype σ]`, `k = Fintype.card σ`); finiteness is assumed exactly
  where a statement uses it.
* **Collections.** A countable collection `L₁, L₂, …` is an indexed family
  `F : Generic.LanguageFamily (List σ) = ℕ → Set (List σ)`. Repeated languages
  are allowed; a finite collection repeats an entry. Statements that need no
  enumeration (Lemmas 2 and 9, Proposition 8) use a set of languages.
* **Trace coloring functions.** A palette is a type `P`; the paper's palette
  `{1, …, m}` is `Fin m` (colors shifted down by one). A trace coloring
  function is `List σ → P`, and the family `{c_L}_{L ∈ C}` is a
  `ColoringScheme σ P = Set (List σ) → List σ → P`: the coloring depends on
  the language only, so two indices of the same language get the same coloring.
* **Color trace (equation (1)).** `trace c x = (c ε, c x≤1, …, c x)`, the
  colors of all `|x| + 1` prefixes of `x`, computed with `List.inits`.
* **Presentations (footnote 1).** An enumeration of `K` is a stream with range
  exactly `K` (Core's `Generic.Presents`); repetitions are allowed. Each string
  arrives with its color trace under the target's coloring `c_K`.
* **Time.** `textPrefix s t` is the history of the first `t` annotated
  examples, so Lean time `t` is the paper's time `t`; the guess on the empty
  history is never used.
* **Success.** As in the paper (Section 1), identification is semantic: from
  some time on, every guessed index `i_t` satisfies `L_{i_t} = K`. Core's strong
  notion (one fixed index) is linked by a bridge.
* **Automata (Definition 12).** A DFA is Mathlib's `DFA σ Q`; `FinDFA σ`
  bundles it with a finite state type so that a collection of automata may
  have different state sets.
-/

namespace GenLimit.SuccinctTraces

open GenLimit.Generic

variable {σ P : Type}

/-! ## Prefixes, traces and annotated examples -/

/-- Equation (3): `Pref(L)`, the strings that extend to a member of `L`. -/
def Pref (L : Set (List σ)) : Set (List σ) :=
  {x | ∃ t, x ++ t ∈ L}

/-- Equation (1): the color trace `(c ε, c x≤1, …, c x)` of `x` under the
trace coloring function `c`. -/
def trace (c : List σ → P) (x : List σ) : List P :=
  x.inits.map c

/-- The annotated example `(x, trace_c(x))` seen by the learner. -/
def annotate (c : List σ → P) (x : List σ) : List σ × List P :=
  (x, trace c x)

/-- A family of trace coloring functions `{c_L}`, one per language. -/
abbrev ColoringScheme (σ P : Type) := Set (List σ) → List σ → P

/-- A trace learner maps a finite history of annotated examples to an index. -/
abbrev TraceLearner (σ P : Type) := GenLimit.Learner (List σ × List P) ℕ

/-- The stream of annotated examples `(x_n, trace_c(x_n))`. -/
def annotatedStream (c : List σ → P) (x : Generic.Stream (List σ)) :
    Generic.Stream (List σ × List P) :=
  fun n => annotate c (x n)

/-! ## Identification in the limit with color traces (Section 1.1) -/

/-- The learner `A` identifies the family `F` in the limit with the color traces
of the scheme `c`: for every target `F z` and every enumeration `x` of it,
annotated with the target's traces, from some time on every guessed index
denotes the target. -/
def IdentifiesWithTraces (F : Generic.LanguageFamily (List σ))
    (c : ColoringScheme σ P) (A : TraceLearner σ P) : Prop :=
  ∀ z, ∀ x : Generic.Stream (List σ), Generic.Presents x (F z) →
    ∃ T, ∀ t, T ≤ t → F (A (textPrefix (annotatedStream (c (F z)) x) t)) = F z

/-- `F` is identifiable in the limit with the color traces of `c`. -/
def IdentifiableWithTraces (F : Generic.LanguageFamily (List σ))
    (c : ColoringScheme σ P) : Prop :=
  ∃ A : TraceLearner σ P, IdentifiesWithTraces F c A

/-- Theorem 1's condition for one index: `T` is a finite subset of `F i` and
every proper sublanguage `F j ⊊ F i` either misses part of `T` or has a string
whose color trace differs from the trace under `c_{F i}`. -/
def TraceTellTale (F : Generic.LanguageFamily (List σ)) (c : ColoringScheme σ P)
    (i : ℕ) (T : Finset (List σ)) : Prop :=
  (↑T : Set (List σ)) ⊆ F i ∧
    ∀ j, F j ⊂ F i →
      ¬ (↑T : Set (List σ)) ⊆ F j ∨ ∃ x ∈ F j, trace (c (F j)) x ≠ trace (c (F i)) x

/-- The characterizing condition of Theorem 1: every language has a finite
trace tell-tale. -/
def TraceTellTaleCondition (F : Generic.LanguageFamily (List σ))
    (c : ColoringScheme σ P) : Prop :=
  ∀ i, ∃ T : Finset (List σ), TraceTellTale F c i T

/-- Remark 10's weaker condition: the tell-tale of `F j` only has to handle
proper sublanguages `F i` with a larger index `i > j`. -/
def LaterTraceTellTaleCondition (F : Generic.LanguageFamily (List σ))
    (c : ColoringScheme σ P) : Prop :=
  ∀ j, ∃ T : Finset (List σ), (↑T : Set (List σ)) ⊆ F j ∧
    ∀ i, j < i → F i ⊂ F j →
      ¬ (↑T : Set (List σ)) ⊆ F i ∨ ∃ x ∈ F i, trace (c (F i)) x ≠ trace (c (F j)) x

/-- Lemma 2's distinguishable coloring condition on a collection `C`: whenever
`L ⊊ L'` in `C`, some string of `L` has different traces under `c_L` and
`c_{L'}`. -/
def DistinguishableColoring (C : Set (Set (List σ))) (c : ColoringScheme σ P) : Prop :=
  ∀ L ∈ C, ∀ L' ∈ C, L ⊂ L' → ∃ x ∈ L, trace (c L) x ≠ trace (c L') x

/-! ## The accept-reject coloring (Section 2) -/

open Classical in
/-- The accept-reject coloring `c_L(x) = 1[x ∈ L]` (Section 2, p. 7), with
`true` for 1. -/
noncomputable def acceptReject : ColoringScheme σ Bool :=
  fun L x => decide (x ∈ L)

/-- Proposition 6's reject-extendability: every rejected string extends to an
accepted one. -/
def RejectExtendable (L : Set (List σ)) : Prop :=
  ∀ w, w ∉ L → ∃ y, w ++ y ∈ L

/-! ## Corrupted traces (Section 3.1) -/

open Classical in
/-- The Hamming distance `d(a, b) = |{i : a_i ≠ b_i}|` between two traces,
counted over the common positions (the paper compares traces of equal
length). -/
noncomputable def traceDist (a b : List P) : ℕ :=
  ((a.zip b).filter (fun p => decide (p.1 ≠ p.2))).length

/-- The palette size `max(8ℓ + 4, 8k^{2ℓ+1})` of Lemma 9, for alphabet size
`k`. -/
def robustPaletteSize (ℓ k : ℕ) : ℕ :=
  max (8 * ℓ + 4) (8 * k ^ (2 * ℓ + 1))

/-- The robust distinguishable coloring condition of Lemma 9: whenever `L ⊊ L'`
in `C` and `L` has a string of length at least `2ℓ`, some string of `L` has
traces at Hamming distance more than `2ℓ`. -/
def RobustDistinguishable (ℓ : ℕ) (C : Set (Set (List σ))) (c : ColoringScheme σ P) :
    Prop :=
  ∀ L ∈ C, ∀ L' ∈ C, L ⊂ L' → (∃ x ∈ L, 2 * ℓ ≤ x.length) →
    ∃ x ∈ L, 2 * ℓ < traceDist (trace (c L) x) (trace (c L') x)

/-- An enumeration of `K` whose traces carry at most `ℓ` corruptions
(Section 3.1): each observed trace has the true length `|x| + 1`, uses colors
of the palette (by typing), and is within Hamming distance `ℓ` of the true
trace under `c`. The corruption may differ between repeated occurrences of a
string. -/
def IsCorruptedPresentation (ℓ : ℕ) (c : List σ → P) (K : Set (List σ))
    (s : Generic.Stream (List σ × List P)) : Prop :=
  Generic.Presents (fun n => (s n).1) K ∧
    ∀ n, (s n).2.length = (s n).1.length + 1 ∧ traceDist (s n).2 (trace c (s n).1) ≤ ℓ

/-- Identification in the limit from traces with at most `ℓ` corruptions. -/
def IdentifiesWithCorruptedTraces (ℓ : ℕ) (F : Generic.LanguageFamily (List σ))
    (c : ColoringScheme σ P) (A : TraceLearner σ P) : Prop :=
  ∀ z, ∀ s : Generic.Stream (List σ × List P), IsCorruptedPresentation ℓ (c (F z)) (F z) s →
    ∃ T, ∀ t, T ≤ t → F (A (textPrefix s t)) = F z

/-- `F` is identifiable in the limit from `ℓ`-corrupted traces of `c`. -/
def IdentifiableWithCorruptedTraces (ℓ : ℕ) (F : Generic.LanguageFamily (List σ))
    (c : ColoringScheme σ P) : Prop :=
  ∃ A : TraceLearner σ P, IdentifiesWithCorruptedTraces ℓ F c A

/-- The sufficient condition of Section 3.1 (p. 10): Theorem 1's condition with
"traces differ" replaced by "traces are at Hamming distance more than `2ℓ`". -/
def CorruptedTraceTellTaleCondition (ℓ : ℕ) (F : Generic.LanguageFamily (List σ))
    (c : ColoringScheme σ P) : Prop :=
  ∀ i, ∃ T : Finset (List σ), (↑T : Set (List σ)) ⊆ F i ∧
    ∀ j, F j ⊂ F i →
      ¬ (↑T : Set (List σ)) ⊆ F j ∨
        ∃ x ∈ F j, 2 * ℓ < traceDist (trace (c (F j)) x) (trace (c (F i)) x)

/-! ## Automata and state coloring functions (Section 4, Appendix B) -/

/-- Definition 12 (p. 19): a DFA over `σ` with a finite set of states. The state
type is bundled so that a collection of automata may use different state
sets. -/
structure FinDFA (σ : Type) where
  /-- The finite state set `Q(M)`. -/
  State : Type
  [instFintype : Fintype State]
  /-- Transition function, initial state and accepting states. -/
  dfa : DFA σ State

attribute [instance] FinDFA.instFintype

/-- The state color trace `(c(q₀), …, c(q_{|x|}))` of equation (2) for any
(possibly infinite-state) DFA: the colors of the states reached by the
prefixes of `x`. -/
def dfaStateTrace {Q : Type} (D : DFA σ Q) (c : Q → P) (x : List σ) : List P :=
  x.inits.map (fun w => c (D.eval w))

namespace FinDFA

variable (M : FinDFA σ)

/-- The regular language `L(M)` accepted by `M`. -/
def language : Set (List σ) :=
  {x | M.dfa.eval x ∈ M.dfa.accept}

/-- A state is live if some suffix leads from it to an accepting state. -/
def IsLive (q : M.State) : Prop :=
  ∃ y, M.dfa.evalFrom q y ∈ M.dfa.accept

/-- A state is reachable if some string leads to it from the initial state. -/
def IsReachable (q : M.State) : Prop :=
  ∃ w, M.dfa.eval w = q

/-- The number of live and reachable states (Lemma 14). -/
noncomputable def liveReachableCount : ℕ :=
  Nat.card {q : M.State // M.IsLive q ∧ M.IsReachable q}

/-- Equation (2): the state color trace of `x` under a state coloring
function `c : Q(M) → P`. -/
def stateTrace (c : M.State → P) (x : List σ) : List P :=
  dfaStateTrace M.dfa c x

end FinDFA

/-- Lemma 4's condition for a collection of automata `M i` with state colorings
`c i`: whenever `L(M i) ⊊ L(M j)`, some string of `L(M i)` has different state
color traces in `M i` and `M j`. -/
def StateDistinguishable {ι : Type} (M : ι → FinDFA σ) (c : ∀ i, (M i).State → P) :
    Prop :=
  ∀ i j, (M i).language ⊂ (M j).language →
    ∃ x ∈ (M i).language, (M i).stateTrace (c i) x ≠ (M j).stateTrace (c j) x

/-- The condition of Claim 13 (as printed): whenever `L(M i) ⊊ L(M j)`, some
string of `L(M i)` has state color traces at Hamming distance more than
`2ℓ`. -/
def RobustStateDistinguishable {ι : Type} (ℓ : ℕ) (M : ι → FinDFA σ)
    (c : ∀ i, (M i).State → P) : Prop :=
  ∀ i j, (M i).language ⊂ (M j).language →
    ∃ x ∈ (M i).language,
      2 * ℓ < traceDist ((M i).stateTrace (c i) x) ((M j).stateTrace (c j) x)

end GenLimit.SuccinctTraces
