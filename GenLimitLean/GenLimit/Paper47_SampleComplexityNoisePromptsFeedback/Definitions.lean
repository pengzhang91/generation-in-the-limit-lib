import GenLimit.Paper16_ComplexityBarriers.Results.Overview
import GenLimit.Paper02_LearningTheory.Closure
import Mathlib.Computability.MyhillNerode

/-!
# Sample complexity with noise, prompts and feedback: base definitions

Source: Alexandra Butoi and Ryan Cotterell, *On the Sample Complexity of
Language Generation in the Limit with Noise, Prompts, and Feedback*,
arXiv:2611.39753v1 (29 Nov 2026).

## Conventions shared by every file of this paper

* **Noiseless threshold.** The paper's "`C` is `m`-generatable" (p. 5,
  Arenas et al. Definition 2.2) is P16's `ComplexityBarriers.MGeneratable`:
  a generator reads the finite set of observed strings and, once that set
  has at least `m` elements, outputs a target string outside it.
  `ComplexityBarriers.mGeneratable_iff_uniform_at` identifies it with the
  stream form of Core for collections of infinite languages.
* **Time.** Core's `output G stream t` sees the first `t` observations
  `stream 0, …, stream (t-1)`; the paper's time `t ≥ 1` (after `x₁ … x_t`)
  is Lean time `t`. Lean also has time `0` (empty history); this changes
  only the meaning of the threshold `m = 0`.
* **Enumerations.** An enumeration of `K` is `Generic.Presents stream K`
  (every string of `K` occurs, nothing else occurs, repetitions allowed).
* **Thresholds** count distinct observations, `(Generic.sample stream t).card`.
* **Finite collections** are `Finset (Set α)`, as in P16.
* **Standing assumptions** of Section 3 (p. 4): languages are infinite
  (`Generic.UUS`), the domain is countable (`[Countable α]`); results that
  build a generator also need `[Nonempty α]`.
* The paper's domain is `Σ*`. Generic results are stated over any countable
  type `α`; class-specific results use `List σ` with `[Fintype σ]`.

This file adds Definition 7 (partially-ordered NFAs). Definitions 1–6 are
reused: Mathlib's `NFA`/`DFA`, P16's `Automata.NFAAtMost`,
`Blocks.DFAAtMost`, `LTT.Profile`, `LTT.LTTAtMost`, Core's
`Generic.closure` (Definition 5) and `Generic.HasClosureDimension`
(Definition 6).
-/

namespace GenLimit.SampleComplexityNPF

open GenLimit.Generic

/-! ## Section 5: partially-ordered automata -/

section PartiallyOrdered

variable {σ Q : Type*}

/-- Section 5 (p. 6): the reachability relation of an NFA, `q ≤ q'` when
some word leads from `q` to `q'`. It is always reflexive (empty word) and
transitive. -/
def Reaches (M : NFA σ Q) (q q' : Q) : Prop :=
  ∃ w : List σ, q' ∈ M.evalFrom {q} w

/-- Definition 7 (p. 6): an NFA is partially ordered (a PONFA) when its
reachability relation is a partial order, that is, antisymmetric. -/
def IsPartiallyOrdered (M : NFA σ Q) : Prop :=
  ∀ q q', Reaches M q q' → Reaches M q' q → q = q'

/-- `L` is recognized by a PONFA with exactly `s` states. -/
def POWith (s : ℕ) (L : Set (List σ)) : Prop :=
  ∃ M : NFA σ (Fin s), IsPartiallyOrdered M ∧ M.accepts = L

/-- `L` is recognized by a PONFA with at most `s` states. This mirrors
P16's `Automata.NFAAtMost`. A language is partially ordered (PO) when it
satisfies `POAtMost s` for some `s`. -/
def POAtMost (s : ℕ) (L : Set (List σ)) : Prop :=
  ∃ q ≤ s, POWith q L

end PartiallyOrdered

end GenLimit.SampleComplexityNPF
