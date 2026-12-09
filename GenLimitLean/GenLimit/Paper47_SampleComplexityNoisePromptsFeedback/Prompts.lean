import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Definitions

/-!
# Section 7 and Appendix E: prompted uniform generation

A prompt is a prefix and the generator outputs a continuation (Kleinberg and
Mullainathan's convention, not the multiclass labels of Li, Raman and
Tewari used in P02). The prompt `p` selects the left quotient
`L^p = {x | p ++ x ∈ L}`, which is Mathlib's `Language.leftQuotient`.

The prompted generator receives the observed history and the prompt and
returns a continuation `a`; success means `p ++ a` is a target string not
observed so far. The threshold counts the distinct observed continuations
of `p`.
-/

namespace GenLimit.SampleComplexityNPF

open GenLimit.Generic

variable {σ : Type*}

/-- Section 7 (p. 8): the left quotient `L^p = {x | p · x ∈ L}`
(Mathlib's `Language.leftQuotient`). -/
abbrev quotient (L : Set (List σ)) (p : List σ) : Set (List σ) :=
  Language.leftQuotient L p

/-- The collection of left quotients `{L^p : L ∈ C}` (Theorem 4). -/
def quotientClass (C : Set (Set (List σ))) (p : List σ) : Set (Set (List σ)) :=
  (fun L => quotient L p) '' C

/-- Assumption 1 (p. 8): every quotient `L^p`, `L ∈ C`, `p ∈ P`, is infinite. -/
def PromptRobust (C : Set (Set (List σ))) (P : Set (List σ)) : Prop :=
  ∀ L ∈ C, ∀ p ∈ P, (quotient L p).Infinite

/-- `S^p`: the distinct continuations of `p` among the observed strings `S`. -/
noncomputable def observedContinuations
    (S : Finset (List σ)) (p : List σ) : Finset (List σ) := by
  classical
  exact (S.filter fun w => p <+: w).image fun w => w.drop p.length

/-- Definition 9 (p. 8): `C(S, p) = {L ∈ C : S ⊆ L and L^p ≠ ∅}`. -/
def promptedVersionSpace
    (C : Set (Set (List σ))) (S : Finset (List σ)) (p : List σ) :
    Set (Set (List σ)) :=
  {L | L ∈ C ∧ (↑S : Set (List σ)) ⊆ L ∧ (quotient L p).Nonempty}

/-- Definition 9 (p. 8): the intersection `⋂_{L ∈ C(S,p)} L^p`. -/
def promptedCore
    (C : Set (Set (List σ))) (S : Finset (List σ)) (p : List σ) :
    Set (List σ) :=
  {x | ∀ L, L ∈ promptedVersionSpace C S p → x ∈ quotient L p}

/-- Definition 9 (p. 8): the prompted closure `⟨S, p⟩_C`, with `none` for `⊥`. -/
noncomputable def promptedClosure
    (C : Set (Set (List σ))) (S : Finset (List σ)) (p : List σ) :
    Option (Set (List σ)) := by
  classical
  exact if (promptedVersionSpace C S p).Nonempty then
    some (promptedCore C S p) else none

/-- Definition 14 (p. 18): a prompted generator maps a finite history and a
prompt to a continuation. -/
abbrev PromptedGenerator (σ : Type*) :=
  ∀ t : ℕ, (Fin t → List σ) → List σ → List σ

/-- The continuation output at time `t` for prompt `p`. -/
def promptedOutput (G : PromptedGenerator σ) (stream : Generic.Stream (List σ))
    (t : ℕ) (p : List σ) : List σ :=
  G t (fun i => stream i) p

/-- Definition 14 (p. 18) at a fixed generator: for every prompt `p ∈ P`,
target `K ∈ C` and enumeration of `K`, once `m` distinct continuations of
`p` have been observed, every later output `a` has `p ++ a ∈ K` unobserved. -/
def IsPromptedUniformGeneratorAt (G : PromptedGenerator σ)
    (C : Set (Set (List σ))) (P : Set (List σ)) (m : ℕ) : Prop :=
  ∀ p ∈ P, ∀ K ∈ C, ∀ stream : Generic.Stream (List σ), Generic.Presents stream K →
    ∀ t, (observedContinuations (Generic.sample stream t) p).card = m →
      ∀ s, t ≤ s →
        p ++ promptedOutput G stream s p ∈ K ∧
          p ++ promptedOutput G stream s p ∉ Generic.sample stream s

/-- Definition 14 (p. 18): `C` is `m`-prompted uniformly generatable. -/
def PromptedMGeneratable (C : Set (Set (List σ))) (P : Set (List σ)) (m : ℕ) : Prop :=
  ∃ G : PromptedGenerator σ, IsPromptedUniformGeneratorAt G C P m

/-- Definition 14 (p. 18): `C` is prompted uniformly generatable. -/
def PromptedUniformlyGeneratable (C : Set (Set (List σ))) (P : Set (List σ)) : Prop :=
  ∃ m : ℕ, PromptedMGeneratable C P m

/-- Definition 15 (p. 18): `d` is admissible for `PC(C, p)`: some target,
enumeration and time with at least `d` distinct continuations of `p` at
which the prompted closure contains only observed continuations. -/
def IsPromptedClosureWitness (C : Set (Set (List σ))) (p : List σ) (d : ℕ) : Prop :=
  ∃ K ∈ C, ∃ stream : Generic.Stream (List σ), Generic.Presents stream K ∧ ∃ t,
    d ≤ (observedContinuations (Generic.sample stream t) p).card ∧
      promptedCore C (Generic.sample stream t) p ⊆
        ↑(observedContinuations (Generic.sample stream t) p)

/-- Definition 15 (p. 18): `PC(C, p)`, a supremum in `ℕ∞` (`0` when no `d`
is admissible). -/
noncomputable def promptedClosureDimensionAt
    (C : Set (Set (List σ))) (p : List σ) : ℕ∞ :=
  ⨆ (d : ℕ) (_ : IsPromptedClosureWitness C p d), (d : ℕ∞)

/-- Definition 15 (p. 18): `PC(C) = sup_{p ∈ P} PC(C, p)`. -/
noncomputable def promptedClosureDimension
    (C : Set (Set (List σ))) (P : Set (List σ)) : ℕ∞ :=
  ⨆ p ∈ P, promptedClosureDimensionAt C p

end GenLimit.SampleComplexityNPF
