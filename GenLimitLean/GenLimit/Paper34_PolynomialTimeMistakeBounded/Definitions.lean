import GenLimit.Core.VersionSpace
import GenLimit.Paper29_MistakeBoundedLanguageGeneration.Definitions
import GenLimit.Paper29_MistakeBoundedLanguageGeneration.WorstCase
import Mathlib.Order.UpperLower.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Set.Card

/-!
# Polynomial-time mistake-bounded generation: the time-free definitions

Source: Hector Jimenez, Alexander Kozachinskiy and Vicente Opazo,
*Polynomial-Time Mistake-Bounded Language Generation*, arXiv:2606.16077v3
(3 Dec 2026), Sections 3, 5 and 9.

## Scope

The paper's notion (Definition 6) asks for a generator that runs in
polynomial time and makes polynomially many mistakes. Lean has no usable
framework for polynomial time or for one-way functions, so this development
keeps only the combinatorial content:

* the mistake count of Definition 5, exactly;
* the generators of the paper's upper bounds, as *selection rules* that every
  implementation of the paper's algorithm satisfies (`VersionSpaceGuess` for
  Propositions 7–10, `MinCountRule` for Theorem 11). The running time of an
  implementation is dropped;
* the lower bounds of Section 9, which hold for every generator, exactly.

## Conventions shared by every file of this paper

* **Words.** A binary word of length `n` is `Word n = Fin n → Bool`; its bits
  are numbered `0, …, n-1` (the paper uses `1, …, n`). The inclusion order
  `x ⪯ y` of Section 5 is Lean's pointwise order on `Fin n → Bool`
  (`false < true`).
* **Languages.** A language is `Generic.Language α = Set α`; a Boolean
  function is identified with the set where it takes value 1 (Section 3).
  Over `Word n` every language is finite.
* **Generators.** A generator for length `n` is Core's
  `Generic.Generator (Word n) = ∀ t, (Fin t → Word n) → Word n`; the paper's
  generator `G(1ⁿ, x₁ … xᵢ)` for all `n` at once is `SeqGenerator`. Lean's
  generator is also defined on histories with repeated words; those values are
  never used.
* **Plays.** A listing of a finite language `L` is a stream `x` whose first
  `m` entries are distinct and form `L` (`ListsExactly x L m`, so `m = |L|`).
  Later entries of `x` are irrelevant. Round `i` (for `0 ≤ i < m`) is a
  mistake when the output on `x 0, …, x (i-1)` is not in
  `L ∖ {x 0, …, x (i-1)}`, i.e. not Core's `Generic.CorrectAt`.
* **Mistake count.** P29's `MistakeBounded.mistakeCount` of the mistake trace
  up to horizon `m`.
-/

namespace GenLimit.PolynomialTimeMistakeBounded

open GenLimit.Generic

universe u

variable {α : Type u}

/-! ## Words and plays (Section 3) -/

/-- Binary words of length `n`. -/
abbrev Word (n : ℕ) := Fin n → Bool

/-- `x 0, …, x (m-1)` lists the finite language `L` without repetition. This is
the paper's condition `L = {x₁, …, x_|L|}` in Definition 5 (the `|L|` listed
words are then automatically distinct). -/
def ListsExactly (x : Generic.Stream α) (L : Generic.Language α) (m : ℕ) : Prop :=
  Set.InjOn x (Set.Iio m) ∧ x '' Set.Iio m = L

/-- P29's mistake trace for one play: round `i` is `true` when the output of `G`
on the first `i` listed words is not a fresh member of `L`. -/
noncomputable def mistakeTrace (G : Generic.Generator α) (L : Generic.Language α)
    (x : Generic.Stream α) : MistakeBounded.MistakeTrace := by
  classical
  exact fun i => decide (¬ Generic.CorrectAt G L x i)

/-- The number of mistakes of Definition 5 on a play of length `m`: the number of
indices `i ∈ {0, …, m-1}` with `G(x₁ … xᵢ) ∉ L ∖ {x₁, …, xᵢ}`. -/
noncomputable def mistakes (G : Generic.Generator α) (L : Generic.Language α)
    (x : Generic.Stream α) (m : ℕ) : ℕ :=
  MistakeBounded.mistakeCount (mistakeTrace G L x) m

/-- Definition 5 at one length: `G` makes at most `e` mistakes on every language
of `F` and every listing of it. -/
def MistakeBoundedOn (G : Generic.Generator α) (F : Generic.LanguageClass α) (e : ℕ) : Prop :=
  ∀ L ∈ F, ∀ x m, ListsExactly x L m → mistakes G L x m ≤ e

/-- A generator in the sense of Section 3: for every length `n`, a map from finite
sequences of words of length `n` to a word of length `n`. -/
abbrev SeqGenerator := ∀ n : ℕ, Generic.Generator (Word n)

/-- A sequence of families `{F_n}`, with `F_n` a family of languages of words of
length `n`. -/
abbrev SeqFamily := ∀ n : ℕ, Generic.LanguageClass (Word n)

/-- Definition 5: `G` makes at most `e(n)` mistakes on `{F_n}`. -/
def MakesAtMostMistakes (G : SeqGenerator) (F : SeqFamily) (e : ℕ → ℕ) : Prop :=
  ∀ n, MistakeBoundedOn (G n) (F n) (e n)

/-- The size condition `|F_n| ≤ 2^{poly(n)}` of Definition 6. -/
def HasExpPolySize (F : SeqFamily) : Prop :=
  ∃ C k : ℕ, ∀ n, (F n).ncard ≤ 2 ^ (C * (n + 1) ^ k)

/-- Definition 6 with the running-time requirement dropped: the family has size
`2^{poly(n)}` and some generator makes `poly(n)` mistakes. By
`polyMistakeGeneratable_of_hasExpPolySize` this holds for every family of size
`2^{poly(n)}`; the paper's notion is about running time. -/
def PolyMistakeGeneratable (F : SeqFamily) : Prop :=
  HasExpPolySize F ∧ ∃ (G : SeqGenerator) (C k : ℕ), MakesAtMostMistakes G F (fun n => C * (n + 1) ^ k)

/-! ## The safe-guess rule of Propositions 7–10 -/

/-- The "safe guess" of Propositions 7–10: whenever the version-space core
`⋂ {L ∈ F : S ⊆ L}` of the seen words `S` has an unseen word, output one.
For the four families of Section 4 this core is the set the paper's algorithms
search (the subcube spanned by the examples, their affine span, the weight
levels they occupy, the satisfying assignments of the 2-CNF `ϕᵢ`; see
`Results.Supporting`). Which unseen word is chosen, and how fast, is left
open. -/
def VersionSpaceGuess (F : Generic.LanguageClass α) (G : Generic.Generator α) : Prop :=
  ∀ t (xs : Fin t → α),
    (∃ y ∈ commonCore F (sequenceSample xs), y ∉ sequenceSample xs) →
      G t xs ∈ commonCore F (sequenceSample xs) ∧ G t xs ∉ sequenceSample xs

/-! ## The algorithm of Theorem 11 -/

variable {n : ℕ}

/-- A *crucial moment* (p. 8): the marked (seen) words are upward closed, so no
unseen word lies above a seen word. -/
def UpClosedSample (S : Finset (Word n)) : Prop :=
  IsUpperSet (S : Set (Word n))

/-- How many times `w` was given as the output at earlier crucial moments of the
play `x`, before round `t` (the counters kept by the algorithm of Theorem 11). -/
noncomputable def crucialUses (G : Generic.Generator (Word n)) (x : Generic.Stream (Word n))
    (t : ℕ) (w : Word n) : ℕ := by
  classical
  exact ((Finset.range t).filter fun j => UpClosedSample (sample x j) ∧ output G x j = w).card

/-- The algorithm of Theorem 11 (pp. 8–9) as a selection rule.
1. If some unseen word lies above a seen word, output such a word (a safe guess
   for a monotone target).
2. At a crucial moment, output a maximal unseen word (an element of the set `M`)
   that has been output at crucial moments the fewest times so far.
The rule is required on every history; on a play only histories of distinct
words occur. -/
def MinCountRule (G : Generic.Generator (Word n)) : Prop :=
  ∀ (x : Generic.Stream (Word n)) (t : ℕ),
    ((∃ s ∈ sample x t, ∃ y, s ≤ y ∧ y ∉ sample x t) →
        output G x t ∉ sample x t ∧ ∃ s ∈ sample x t, s ≤ output G x t) ∧
    (UpClosedSample (sample x t) → (∃ y, y ∉ sample x t) →
        Maximal (fun y => y ∉ sample x t) (output G x t) ∧
        ∀ w, Maximal (fun y => y ∉ sample x t) w →
          crucialUses G x t (output G x t) ≤ crucialUses G x t w)

/-! ## The game with numbers (p. 8, Lemma 12) -/

/-- One step of the game with numbers: increase a minimal number `m` of the board
`B` by one, then erase a nonempty sub-multiset `E`, then add some zeros `Z`. -/
def GameStep (B : Multiset ℕ) (m : ℕ) (B' : Multiset ℕ) : Prop :=
  m ∈ B ∧ (∀ a ∈ B, m ≤ a) ∧
    ∃ E Z : Multiset ℕ, E ≠ 0 ∧ E ≤ (m + 1) ::ₘ B.erase m ∧ (∀ z ∈ Z, z = 0) ∧
      B' = (m + 1) ::ₘ B.erase m - E + Z

/-- A play of `s` steps: the initial board holds only zeros, and step `j`
(zero-based) increases the minimal number `pick j` of the board `B j`, so that
it creates the number `pick j + 1`. -/
def IsGamePlay (B : ℕ → Multiset ℕ) (pick : ℕ → ℕ) (s : ℕ) : Prop :=
  (∀ a ∈ B 0, a = 0) ∧ ∀ j < s, GameStep (B j) (pick j) (B (j + 1))

/-! ## Rich families (Section 9) -/

/-- `B₁, …, B_Q` is pierceable: for every `i` some word lies in every `B_j`
except `B_i`. -/
def Pierceable {Q : ℕ} (B : Fin Q → Set α) : Prop :=
  ∀ i, ∃ w, w ∉ B i ∧ ∀ j, j ≠ i → w ∈ B j

/-- `F` is `(p, Q)`-rich: some pierceable family `B₁, …, B_Q` has every
intersection of `p` of its sets in `F`. -/
def IsRich (F : Generic.LanguageClass α) (p Q : ℕ) : Prop :=
  ∃ B : Fin Q → Set α, Pierceable B ∧
    ∀ T : Finset (Fin Q), T.card = p → (⋂ j ∈ T, B j) ∈ F

end GenLimit.PolynomialTimeMistakeBounded
