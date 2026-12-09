import GenLimit.Core.GenericGeneration
import GenLimit.Paper31_BoundedMemory.IncrementalIdentification
import Mathlib.Computability.DFA
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Lattice

/-!
# Space-efficient generation: definitions

Nicolas Flammarion, Chirag Pabbaraju, Hristo Papazov, Miltiadis Stouras and
Ola Svensson, *Space-Efficient Language Generation in the Limit*,
arXiv:2606.25777v1 (24 Jun 2026).

Conventions (Section 2 and Appendix A of the paper):

* The alphabet `σ` is finite, `k = Fintype.card σ`. Strings are `List σ` and a
  language is a `Set (List σ)`.
* Definition 1 is Mathlib's `DFA`. "At most `s` states" is `DFAAtMost s`: a DFA
  on `Fin n` with `n ≤ s` (as in P16's `ComplexityBarriers.Blocks.DFAAtMost`,
  which is the binary case). `dfaClass σ s` is the paper's `C_{s,k}`.
* A streaming learner reads each string symbol by symbol (`readSymbol`), then
  the delimiter (`endOfString`), and outputs a DFA after each delimiter
  (`hypothesis`). Its persistent memory between two symbols is the finite type
  `Mem`; "uses at most `m` bits" means `Fintype.card Mem ≤ 2 ^ m`. The scratch
  space used to compute one transition is not modelled (see the statement
  table).
* The learner is deterministic. Time `t` counts the strings read so far:
  `memoryAt stream t` is the memory after `stream 0, …, stream (t-1)`, so
  `hypLang stream t` is the paper's `L(A(t))`.
* An enumeration of `K` is a surjection `ℕ → K` with repetitions allowed
  (`Generic.Presents`, as in Definition 2).
* Generation gaps are measured with `Set.encard`, so an infinite gap is `⊤`
  and never satisfies a finite bound.
-/

namespace GenLimit.SpaceEfficientGeneration

open scoped symmDiff

universe u v w

/-! ## Automata and the class `C_{s,k}` -/

section Automata

variable {σ : Type u}

/-- The language of a DFA, as a set of strings. -/
def langOf {Q : Type v} (M : DFA σ Q) : Set (List σ) :=
  M.accepts

@[simp] theorem mem_langOf {Q : Type v} (M : DFA σ Q) (x : List σ) :
    x ∈ langOf M ↔ M.eval x ∈ M.accept :=
  Iff.rfl

/-- A DFA whose states are numbered `0, …, size - 1` (Definition 1 with
`Q = Fin size`; `|A| = size`). -/
structure FinDFA (σ : Type u) where
  /-- The number of states, `|A|`. -/
  size : ℕ
  /-- The automaton. -/
  dfa : DFA σ (Fin size)

/-- `L(A)`. -/
def FinDFA.lang (A : FinDFA σ) : Set (List σ) :=
  langOf A.dfa

/-- `L` is recognized by a DFA with at most `s` states. -/
def DFAAtMost (s : ℕ) (L : Set (List σ)) : Prop :=
  ∃ n ≤ s, ∃ M : DFA σ (Fin n), langOf M = L

/-- `C_{s,k}`: all languages over `σ` recognized by DFAs with at most `s`
states (Section 2, p. 3). -/
def dfaClass (σ : Type u) (s : ℕ) : Set (Set (List σ)) :=
  {L | DFAAtMost s L}

/-- Appendix B: the product automaton `C × D` on `Q₁ × Q₂`; a pair of states
accepts when `rule (q₁ ∈ F₁) (q₂ ∈ F₂)` holds (`And` for `L(C) ∩ L(D)`, `Or`
for `L(C) ∪ L(D)`, `fun a b => ¬a ∧ b` for `L(D) \ L(C)`). -/
def productDFA {Q₁ : Type v} {Q₂ : Type w} (C : DFA σ Q₁) (D : DFA σ Q₂)
    (rule : Prop → Prop → Prop) : DFA σ (Q₁ × Q₂) where
  step q a := (C.step q.1 a, D.step q.2 a)
  start := (C.start, D.start)
  accept := {q | rule (q.1 ∈ C.accept) (q.2 ∈ D.accept)}

/-- The strings of length at most `n`. -/
def shortStrings (σ : Type u) (n : ℕ) : Set (List σ) :=
  {x | x.length ≤ n}

end Automata

/-! ## Streaming learners (Definition 2) -/

/-- A deterministic streaming learner with persistent memory `Mem`. Each input
string arrives one symbol at a time (`readSymbol`), followed by the delimiter
(`endOfString`); after each delimiter the learner outputs the DFA
`hypothesis m` of its current memory `m`. -/
structure StreamingLearner (σ : Type u) (Mem : Type v) where
  /-- The memory before any input. -/
  init : Mem
  /-- Update on one symbol of the current string. -/
  readSymbol : Mem → σ → Mem
  /-- Update on the delimiter that ends the current string. -/
  endOfString : Mem → Mem
  /-- The DFA output in memory state `m`. -/
  hypothesis : Mem → FinDFA σ

namespace StreamingLearner

variable {σ : Type u} {Mem : Type v} (A : StreamingLearner σ Mem)

/-- Read one whole string and its delimiter. -/
def readString (m : Mem) (x : List σ) : Mem :=
  A.endOfString (x.foldl A.readSymbol m)

/-- The memory after the first `t` strings of the stream. -/
def memoryAt (stream : ℕ → List σ) : ℕ → Mem
  | 0 => A.init
  | t + 1 => A.readString (memoryAt stream t) (stream t)

/-- `A(t) = A(w₁, …, w_t)`, the DFA output after `t` strings. -/
def hypothesisAt (stream : ℕ → List σ) (t : ℕ) : FinDFA σ :=
  A.hypothesis (A.memoryAt stream t)

/-- `L(A(t))`. -/
def hypLang (stream : ℕ → List σ) (t : ℕ) : Set (List σ) :=
  (A.hypothesisAt stream t).lang

/-- The learner uses at most `m` bits of persistent memory.

Memory model (approved at the Level-1 check, 9 Dec 2026): "`m` bits" means
`Fintype.card Mem ≤ 2 ^ m`, i.e. at most `2^m` persistent memory states between
two symbols. Transitions, the scratch space used inside one transition, and
computability are free. Lower bounds stated with this model are at least as
strong as the paper's; upper bounds are weaker, and Proposition 6 appears only
as correctness of Algorithm 1 plus the bound `pathFrames ℓ ≤ ⌈log₂ ℓ⌉ + 1`. -/
def UsesAtMostBits [Fintype Mem] (_A : StreamingLearner σ Mem) (m : ℕ) : Prop :=
  Fintype.card Mem ≤ 2 ^ m

/-- Definition 2 (ii): generation in the limit from `C` with generation gap
`Δ`. Eventually every output is hallucination-free (`L(A(t)) ⊆ K`) and omits
at most `Δ` strings of `K`. -/
def GeneratesWithGap (C : Set (Set (List σ))) (Δ : ℕ) : Prop :=
  ∀ K ∈ C, ∀ stream : ℕ → List σ, Generic.Presents stream K →
    ∃ T, ∀ t, T ≤ t →
      A.hypLang stream t ⊆ K ∧ (K \ A.hypLang stream t).encard ≤ (Δ : ℕ∞)

/-- The relaxed objective of footnote 5: eventually
`|L(A(t)) △ K| ≤ Δ`. -/
def GeneratesWithSymmDiff (C : Set (Set (List σ))) (Δ : ℕ) : Prop :=
  ∀ K ∈ C, ∀ stream : ℕ → List σ, Generic.Presents stream K →
    ∃ T, ∀ t, T ≤ t → (A.hypLang stream t ∆ K).encard ≤ (Δ : ℕ∞)

/-- Eventually hallucination-free, and every omitted target string has length
at most `n` (the stronger guarantee after Theorem 3 and in Theorem 10). -/
def GeneratesOmittingOnlyShort (C : Set (Set (List σ))) (n : ℕ) : Prop :=
  ∀ K ∈ C, ∀ stream : ℕ → List σ, Generic.Presents stream K →
    ∃ T, ∀ t, T ≤ t →
      A.hypLang stream t ⊆ K ∧ K \ A.hypLang stream t ⊆ shortStrings σ n

/-- Full breadth with short hallucinations only (the variant on p. 10):
eventually `K ⊆ L(A(t))` and every hallucination has length at most `n`. -/
def CoversWithShortHallucinations (C : Set (Set (List σ))) (n : ℕ) : Prop :=
  ∀ K ∈ C, ∀ stream : ℕ → List σ, Generic.Presents stream K →
    ∃ T, ∀ t, T ≤ t →
      K ⊆ A.hypLang stream t ∧ A.hypLang stream t \ K ⊆ shortStrings σ n

/-- Identification in the limit: eventually `L(A(t)) = K`. -/
def IdentifiesInLimit (C : Set (Set (List σ))) : Prop :=
  ∀ K ∈ C, ∀ stream : ℕ → List σ, Generic.Presents stream K →
    ∃ T, ∀ t, T ≤ t → A.hypLang stream t = K

end StreamingLearner

/-! ## The orders of Section 3 -/

section Orders

variable {α : Type u}

/-- The order `≺₁` of equation (1): strict inclusion. -/
def Prec1 (A B : Set α) : Prop :=
  A ⊂ B

/-- The order `≺₂` of equation (3): `|A \ B| < ∞` and
`|A \ B| < |B \ A|`, where `|B \ A|` may be infinite. -/
def Prec2 (A B : Set α) : Prop :=
  (A \ B).Finite ∧ (A \ B).encard < (B \ A).encard

/-- The finite family `langs` is listed in a topological order of `r`. -/
def IsTopologicallySorted {N : ℕ} (r : Set α → Set α → Prop)
    (langs : Fin (N + 1) → Set α) : Prop :=
  ∀ i j, r (langs i) (langs j) → i < j

end Orders

/-! ## Rank and Algorithm 1 -/

section Rank

variable {β : Type u}

/-- Equation (2): `rank(a, ≺)` is the largest `ℓ` such that some chain
`a₁ ≺ ⋯ ≺ a_ℓ ≺ a` has all `aᵢ` in `S`. -/
noncomputable def rank (r : β → β → Prop) (S : Finset β) (a : β) : ℕ :=
  sSup {ℓ | ∃ l : List β, l.length = ℓ ∧ (∀ x ∈ l, x ∈ S) ∧ List.IsChain r (l ++ [a])}

/-- Algorithm 1, procedure `path(C, D, ℓ, ≺)`: is there a chain
`C ≺ B₁ ≺ ⋯ ≺ B_{ℓ-1} ≺ D` through `S` with `ℓ` steps? The middle point is
searched at distance `⌈ℓ/2⌉` from `C`. The base case returns `C ≺ D` when
`ℓ = 1`; the printed procedure falls through to the loop when `C ⊀ D`. -/
def pathCheck (r : β → β → Prop) [DecidableRel r] (S : List β) (C D : β) (ℓ : ℕ) : Bool :=
  if h0 : ℓ = 0 then false
  else if h1 : ℓ = 1 then decide (r C D)
  else S.any fun B => pathCheck r S C B ((ℓ + 1) / 2) && pathCheck r S B D (ℓ - (ℓ + 1) / 2)
termination_by ℓ
decreasing_by all_goals omega

/-- Algorithm 1, procedure `computeRank(D, ≺)`: the largest `ℓ < |S|` with a
chain of `ℓ` steps from some element of `S` to `D` (and `0` if none). -/
def computeRank (r : β → β → Prop) [DecidableRel r] (S : List β) (D : β) : ℕ :=
  ((List.range S.length).filter fun ℓ => S.any fun B => pathCheck r S B D ℓ).foldr max 0

/-- The order in which Algorithm 1's `rankIteration` returns the elements of
`S`: first those of rank `0` in the order of `S`, then those of rank `1`,
and so on. -/
def rankListing (r : β → β → Prop) [DecidableRel r] (S : List β) : List β :=
  (List.range S.length).flatMap fun ρ => S.filter fun B => computeRank r S B = ρ

/-- Algorithm 1, procedure `rankIteration(s, ≺, j)` (with `j ≥ 1`). -/
def rankIteration (r : β → β → Prop) [DecidableRel r] (S : List β) (j : ℕ) : Option β :=
  (rankListing r S)[j - 1]?

/-- Cost model for Proposition 6: the number of `path` frames that are active
at the same time on a query with `ℓ` steps. The two recursive calls run one
after the other and reuse the same space. -/
def pathFrames (ℓ : ℕ) : ℕ :=
  if h : ℓ ≤ 1 then 1
  else 1 + max (pathFrames ((ℓ + 1) / 2)) (pathFrames (ℓ - (ℓ + 1) / 2))
termination_by ℓ
decreasing_by all_goals omega

end Rank

/-! ## The traversal learner (Sections 3.2–3.4) -/

section Traversal

variable {σ : Type u} {N : ℕ}

open Classical in
/-- `SpaceEfficientTraversal` on the list `dfas` (already in topological
order), realized as a streaming learner. The memory is the current index `i`
and the current state of `dfas i`. At the delimiter the index advances by one
(capped, P31's `nextIndex`) if the string just read was rejected. The output
in memory `(i, q)` is `out i`. -/
noncomputable def traversalLearner (dfas : Fin (N + 1) → FinDFA σ)
    (out : Fin (N + 1) → FinDFA σ) :
    StreamingLearner σ (Σ i : Fin (N + 1), Fin (dfas i).size) where
  init := ⟨0, (dfas 0).dfa.start⟩
  readSymbol m a := ⟨m.1, (dfas m.1).dfa.step m.2 a⟩
  endOfString m :=
    let i' := if m.2 ∈ (dfas m.1).dfa.accept then m.1 else BoundedMemory.nextIndex m.1
    ⟨i', (dfas i').dfa.start⟩
  hypothesis m := out m.1

end Traversal

/-! ## The Index problem (Lemma 11) -/

/-- A deterministic one-way protocol for `INDEX_n` over `[k]`: Alice sends
`alice x ∈ Msg`, Bob outputs `bob i (alice x)`. -/
structure IndexProtocol (n k : ℕ) (Msg : Type v) where
  /-- Alice's message on input `x ∈ [k]^n`. -/
  alice : (Fin n → Fin k) → Msg
  /-- Bob's answer on index `i` and Alice's message. -/
  bob : Fin n → Msg → Fin k

/-- The protocol solves `INDEX_n`: Bob always outputs `x_i`. -/
def IndexProtocol.Correct {n k : ℕ} {Msg : Type v} (P : IndexProtocol n k Msg) : Prop :=
  ∀ x i, P.bob i (P.alice x) = x i

end GenLimit.SpaceEfficientGeneration
