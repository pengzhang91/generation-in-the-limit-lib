import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Binomial
import Mathlib.Combinatorics.SetFamily.Shatter
import GenLimit.Support.DiscreteIID
import GenLimit.Paper02_LearningTheory.OnlinePrediction
import GenLimit.Paper02_LearningTheory.PACModel

/-!
# PAC learning to sample: the time-free definitions

Source: Alkis Kalavasis, Shuchen Li and Manolis Zampetakis,
*PAC Learning to Sample: On Computational Aspects of Language Generation*,
arXiv:2611.33464v1 (24 Nov 2026), Sections 2, 6 and Appendix A.

## Scope

The paper is about running time: oracle-efficient algorithms, a separation
under one-way functions and a hardness result under unique signatures. Lean
has no framework for polynomial time or cryptography, so this development
keeps the information-theoretic content:

* Definition 1 with its conditional total-variation requirement, without the
  running time and without the bound `m = poly(n)` on the seed length;
* the oracle specifications of Definitions 2–6 and 9–13, without the
  efficiency clauses;
* the paper's algorithms as programs that access the concept class only
  through these oracles (Algorithm 2 in `Algorithm2`);
* the combinatorial constructions of Sections 6.2 and 6.5 (`Constructions`).

## Conventions

* The paper's domain `{−1,1}ⁿ` is `Word n = Fin n → Bool`, with `true` for `1`
  and `false` for `−1`. Most notions are stated for any finite domain `α`; the
  signature class of Section 6.5 lives on a product of bit strings.
* A concept is `α → Bool`; its language `f⁻¹(1)` is `lang f`.
* Probabilities use the library's discrete layer: `DiscreteIID.probability`
  for events and `DiscreteIID.samples p N` for `N` ordered i.i.d. draws.
* The paper never defines total variation; `tvDist` is the standard
  `½ ∑ₓ |p(x) − q(x)|` (the display on p. 9 omits the factor `½`, the proofs of
  Lemma 6.18 and Proposition A.1 use it).
* `uniformOn L` is `U⁺_L`. For `L = ∅` it is a point mass at `default`; every
  statement assumes the target language nonempty, as the paper does
  implicitly.
-/

namespace GenLimit.PACLearningToSample

open GenLimit.DiscreteIID
open scoped ENNReal NNReal

noncomputable section

universe u

variable {α : Type u}

/-! ## Domain, concepts and languages -/

/-- A point of the Boolean cube `{−1,1}ⁿ`; `true` stands for `1`. -/
abbrev Word (n : ℕ) := Fin n → Bool

/-- A bit string of length `m` (Sections 6.2 and 6.5 use `{0,1}`). -/
abbrev Bits (m : ℕ) := Fin m → Bool

/-- A Boolean concept on the domain `α`. -/
abbrev Concept (α : Type u) := α → Bool

/-- The language `f⁻¹(1)` induced by a concept. -/
def lang [Fintype α] (f : Concept α) : Finset α :=
  Finset.univ.filter fun x => f x = true

/-- The language of a concept as a Core language. -/
def posSet (f : Concept α) : Generic.Language α := {x | f x = true}

/-- The induced class of languages `L(C)` (p. 3). -/
def inducedClass (C : Set (Concept α)) : Generic.LanguageClass α := posSet '' C

/-- The language `⋂ᵢ fᵢ⁻¹(1)` of a finite intersection of concepts. -/
def interLang [Fintype α] (fs : List (Concept α)) : Finset α :=
  Finset.univ.filter fun x => ∀ f ∈ fs, f x = true

/-- `Pr_{x ∼ Unif}[x ∈ s]`, the mass of a set under the uniform distribution
on the whole domain (the paper's `Pr_{x∼Unif({±1}ⁿ)}[h(x) = 1]`). -/
def mass [Fintype α] (s : Finset α) : ℝ := (s.card : ℝ) / Fintype.card α

/-- The uniform distribution `U⁺_L` on a language; a point mass at `default`
when `L` is empty (never used by the paper). -/
def uniformOn [Inhabited α] (s : Finset α) : PMF α :=
  if hs : s.Nonempty then PMF.uniformOfFinset s hs else PMF.pure default

/-- Total variation distance `½ ∑ₓ |p(x) − q(x)|`. -/
def tvDist (p q : PMF α) : ℝ := (1 / 2) * ∑' x, |(p x).toReal - (q x).toReal|

/-- The VC dimension of a concept class (Mathlib's `Finset.vcDim` of the
family of languages). -/
def vcDimC [Fintype α] [DecidableEq α] (C : Set (Concept α)) : ℕ :=
  ((Set.toFinite C).toFinset.image lang).vcDim

/-! ## Definition 1: PAC learning to sample -/

/-- A sampler `G : {0,1}^m → α` (a circuit reading `m` uniformly random seed
bits). -/
structure Sampler (α : Type u) where
  /-- The number `m` of random seed bits. -/
  seedLength : ℕ
  /-- The map from seeds to outputs. -/
  run : (Fin seedLength → Bool) → α

/-- The output law `G(U)` of a sampler on uniformly random seeds. -/
def Sampler.law (G : Sampler α) : PMF α :=
  (PMF.uniformOfFintype (Fin G.seedLength → Bool)).map G.run

/-- A possibly randomized learner: from the accuracy `ε`, the confidence `δ`
and an ordered training sample, a distribution over output samplers. -/
abbrev SamplerLearner (α : Type u) := ℝ → ℝ → List α → PMF (Sampler α)

/-- The probability, over `N` i.i.d. samples from `U⁺_L` and the learner's
coins, that the output sampler is `ε`-close to `U⁺_L` in total variation.
The distance is measured for the fixed output sampler, i.e. conditioned on
the training set (Remark 1). -/
def successProb [Fintype α] [Inhabited α] (A : SamplerLearner α) (L : Finset α)
    (ε δ : ℝ) (N : ℕ) : ℝ :=
  probability ((samples (uniformOn L) N).bind (A ε δ))
    {G | tvDist G.law (uniformOn L) ≤ ε}

/-- Definition 1 (p. 4) without running time and without the seed bound
`m = poly(n)`: with the sample size `N(ε, δ)`, for every `ε, δ ∈ (0,1)` and
every target `f ∈ C` with a nonempty language, the learner's sampler is
`ε`-close to `U⁺_{f⁻¹(1)}` with probability at least `1 − δ`. -/
def PACLearnsToSample [Fintype α] [Inhabited α] (C : Set (Concept α))
    (A : SamplerLearner α) (N : ℝ → ℝ → ℕ) : Prop :=
  ∀ ε δ : ℝ, 0 < ε → ε < 1 → 0 < δ → δ < 1 → ∀ f ∈ C, (lang f).Nonempty →
    1 - δ ≤ successProb A (lang f) ε δ (N ε δ)

/-! ## Definitions 17–19 (Appendix A) -/

/-- Definition 17: `consistency(G) = Pr_{x ∼ G(U)}[x ∈ L*]`; the sampler
achieves `ε`-hallucination rate when this is at least `1 − ε`. -/
def consistency (μ : PMF α) (L : Finset α) : ℝ := probability μ ↑L

/-- Definition 18: `breadth(G) = Pr_{x ∼ U⁺_{L*}}[x ∈ supp G(U)]`. -/
def breadth [Inhabited α] (μ : PMF α) (L : Finset α) : ℝ :=
  probability (uniformOn L) μ.support

/-- Definition 19: the output law is uniform on a nonempty subset. -/
def IsBalanced [Inhabited α] (μ : PMF α) : Prop :=
  ∃ S : Finset α, S.Nonempty ∧ μ = uniformOn S

/-! ## Definition 2: online learning (Littlestone), in P02's model -/

/-- Definition 2 (p. 15) without running time: `A` learns `C` with mistake
bound `M` in the realizable online model. Mistakes are counted by P02's
`mistakesFrom` on every finite sequence labeled by a concept of `C`; a bound
on all finite sequences is a bound on infinite ones. -/
def HasMistakeBound (A : LiRamanTewari.OnlinePredictor α) (C : Set (Concept α))
    (M : ℕ) : Prop :=
  ∀ f ∈ C, ∀ xs : List (α × Bool), LiRamanTewari.labeledBy (posSet f) xs →
    LiRamanTewari.mistakesFrom A [] xs ≤ M

/-! ## Counting and uniform generation oracles (Definitions 3, 4, 10, 11) -/

/-- The guarantee of Definitions 3 and 10 for a target set `s`: the output
`α̂` satisfies `mass s / (1 + ε) ≤ α̂ ≤ (1 + ε) mass s` with probability at
least `1 − δ`. -/
def CountSpec [Fintype α] (s : Finset α) (out : PMF ℝ) (ε δ : ℝ) : Prop :=
  1 - δ ≤ probability out {a | mass s / (1 + ε) ≤ a ∧ a ≤ (1 + ε) * mass s}

/-- The guarantee of Definitions 4 and 11 for a nonempty target set `s`:
some distribution `D` supported on `s` is pointwise within a factor `1 + δ` of
uniform, the output (`none` = "reports failure") is a draw from `D` unless it
fails, and it fails with probability at most `δ/2`. -/
def GenSpec (s : Finset α) (out : PMF (Option α)) (δ : ℝ) : Prop :=
  ∃ D : PMF α, (∀ x, x ∉ s → D x = 0) ∧
    (∀ x ∈ s, 1 / (1 + δ) / s.card ≤ (D x).toReal ∧ (D x).toReal ≤ (1 + δ) / s.card) ∧
    (out none).toReal ≤ δ / 2 ∧ ∀ x, out (some x) = (1 - out none) * D x

/-- Definition 3 (p. 16) without running time. -/
def IsApproxCounter [Fintype α] (C : Set (Concept α)) (count : Concept α → ℝ → ℝ → PMF ℝ) :
    Prop :=
  ∀ f ∈ C, ∀ ε δ : ℝ, 0 < ε → 0 < δ → CountSpec (lang f) (count f ε δ) ε δ

/-- Definition 4 (p. 16) without running time; only concepts with a nonempty
language are constrained (the printed definition needs `|f⁻¹(1)| > 0`). -/
def IsApproxGenerator [Fintype α] (C : Set (Concept α)) (gen : Concept α → ℝ → PMF (Option α)) :
    Prop :=
  ∀ f ∈ C, (lang f).Nonempty → ∀ δ : ℝ, 0 < δ → GenSpec (lang f) (gen f δ) δ

/-- Definition 10 (p. 24) without running time, for intersections of at most
`K` concepts of `C` (`K = n` in Theorem 6.12). -/
def IsApproxCounterForIntersections [Fintype α] (C : Set (Concept α)) (K : ℕ)
    (count : List (Concept α) → ℝ → ℝ → PMF ℝ) : Prop :=
  ∀ fs : List (Concept α), fs ≠ [] → fs.length ≤ K → (∀ f ∈ fs, f ∈ C) →
    ∀ ε δ : ℝ, 0 < ε → 0 < δ → CountSpec (interLang fs) (count fs ε δ) ε δ

/-- Definition 11 (p. 24) without running time, for intersections of at most
`K` concepts of `C` with a nonempty intersection. -/
def IsApproxGeneratorForIntersections [Fintype α] (C : Set (Concept α)) (K : ℕ)
    (gen : List (Concept α) → ℝ → PMF (Option α)) : Prop :=
  ∀ fs : List (Concept α), fs ≠ [] → fs.length ≤ K → (∀ f ∈ fs, f ∈ C) →
    (interLang fs).Nonempty → ∀ δ : ℝ, 0 < δ → GenSpec (interLang fs) (gen fs δ) δ

/-! ## Statistical queries (Definitions 5 and 6) -/

/-- `E_{x ∼ D}[g(x)]` on a discrete domain. -/
def expect (D : PMF α) (g : α → ℝ) : ℝ := ∑' x, (D x).toReal * g x

/-- A statistical query `q : α × {−1,1} → [−1,1]`. -/
abbrev SQuery (α : Type u) := α → Bool → ℝ

/-- Definition 5 (p. 17): the strategy `O` answers every `[−1,1]`-valued query
`q` with tolerance `τ > 0` within `τ` of `E_{x∼D}[q(x, f(x))]`. -/
def IsSTATOracle (D : PMF α) (f : Concept α) (O : SQuery α → ℝ → ℝ) : Prop :=
  ∀ q τ, (∀ x b, |q x b| ≤ 1) → 0 < τ → |expect D (fun x => q x (f x)) - O q τ| ≤ τ

/-- A statistical query algorithm: a tree of queries (with tolerances) whose
leaves are hypotheses. -/
inductive SQProgram (α : Type u) where
  | output : Concept α → SQProgram α
  | query : SQuery α → ℝ → (ℝ → SQProgram α) → SQProgram α

/-- Run an SQ program against an oracle strategy. -/
def SQProgram.run : SQProgram α → (SQuery α → ℝ → ℝ) → Concept α
  | .output h, _ => h
  | .query q τ k, O => (k (O q τ)).run O

/-- Every path of the program asks at most `m` queries, each `[−1,1]`-valued
and with tolerance at least `τ₀`. -/
def SQProgram.Uses : SQProgram α → ℕ → ℝ → Prop
  | .output _, _, _ => True
  | .query q τ k, m, τ₀ => 0 < m ∧ τ₀ ≤ τ ∧ (∀ x b, |q x b| ≤ 1) ∧ ∀ v, (k v).Uses (m - 1) τ₀

/-- Definition 6 (p. 17) without running time: for every distribution, target
in `C`, accuracy, confidence and valid oracle, the output hypothesis has error
at most `ε` (P02's `predictionRisk`) with probability at least `1 − δ` over the
algorithm's coins. The efficiency clause (`T_SQ` and `1/τ` polynomial) is
replaced by explicit query and tolerance bounds where the paper gives them. -/
def IsSQLearner (C : Set (Concept α)) (A : ℝ → ℝ → PMF (SQProgram α)) : Prop :=
  ∀ D : PMF α, ∀ f ∈ C, ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∀ O, IsSTATOracle D f O →
    1 - δ ≤ probability (A ε δ) {P | LiRamanTewari.predictionRisk D f (P.run O) ≤ ε}

/-! ## ERM oracle (Definition 9) -/

/-- The number of labeled examples a concept gets wrong. -/
def empiricalError (c : Concept α) (S : List (α × Bool)) : ℕ :=
  S.countP fun e => c e.1 != e.2

/-- Definition 9 (p. 24) without running time: the oracle returns a concept of
`C` minimizing the empirical error. -/
def IsERMOracle (C : Set (Concept α)) (erm : List (α × Bool) → Concept α) : Prop :=
  ∀ S, erm S ∈ C ∧ ∀ c ∈ C, empiricalError (erm S) S ≤ empiricalError c S

/-! ## Negative filtering (Definitions 12 and 13) -/

/-- Definition 12 (p. 30): the `p`-negative filter keeps every positive
example and each negative example independently with probability `p`. The
filtered training set is a multiset. -/
def negFilter (p : ℝ≥0) (hp : p ≤ 1) : List (α × Bool) → PMF (Multiset (α × Bool))
  | [] => PMF.pure 0
  | e :: S => (negFilter p hp S).bind fun T =>
      if e.2 then PMF.pure (e ::ₘ T)
      else (PMF.bernoulli p hp).map fun keep => if keep then e ::ₘ T else T

/-- Definition 13 (p. 31) without running time: from the filtered multiset
`F_p({(xᵢ, f(xᵢ))})` of `N₀` i.i.d. draws from `D` and the confidence `δ`, the
randomized learner outputs a hypothesis of `C'` with error at most
`rate N₀ δ` with probability at least `1 − δ`, whenever `N₀ ≥ N₀min δ` ("large
enough `N₀`"). The rate does not depend on `p`. -/
def IsNegFilterPACLearner (C C' : Set (Concept α)) (p : ℝ≥0) (hp : p ≤ 1)
    (A : Multiset (α × Bool) → ℝ → PMF (Concept α)) (rate : ℕ → ℝ → ℝ)
    (N₀min : ℝ → ℕ) : Prop :=
  ∀ f ∈ C, ∀ D : PMF α, ∀ δ : ℝ, 0 < δ → ∀ N₀ : ℕ, N₀min δ ≤ N₀ →
    1 - δ ≤ probability
      (((samples D N₀).bind fun xs => negFilter p hp (xs.map fun x => (x, f x))).bind
        fun T => A T δ)
      {h | h ∈ C' ∧ LiRamanTewari.predictionRisk D f h ≤ rate N₀ δ}

/-! ## Signature schemes (Definitions 14 and 16), combinatorial part -/

/-- The combinatorial part of a unique signature scheme (Definitions 14 and
16): public keys of seeds, the (deterministic, by uniqueness) signature of a
message under the secret key of a seed, and verification. Running time,
the secret-key format and RMA security (Definition 15) are dropped. -/
structure UniqueSignatureScheme (k ℓ d r : ℕ) where
  /-- `pk(s)`. -/
  pk : Bits r → Bits k
  /-- `Sign(m, sk(s))`. -/
  sign : Bits ℓ → Bits r → Bits d
  /-- `Vrfy(m, p, σ)`, defined for every string `p`. -/
  vrfy : Bits ℓ → Bits k → Bits d → Bool
  /-- Correctness (Definition 14, item 4). -/
  correct : ∀ s m, vrfy m (pk s) (sign m s) = true
  /-- Uniqueness (Definition 16). -/
  unique : ∀ s m σ, vrfy m (pk s) σ = true → σ = sign m s

end

end GenLimit.PACLearningToSample
