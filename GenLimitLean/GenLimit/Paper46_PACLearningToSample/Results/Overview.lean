import GenLimit.Paper46_PACLearningToSample.Results.Supporting

/-!
# Paper 46: main results (information-theoretic content)

Alkis Kalavasis, Shuchen Li and Manolis Zampetakis, *PAC Learning to Sample:
On Computational Aspects of Language Generation*, arXiv:2611.33464v1.

Stated here:

* Theorem 5.1 (statistical complexity), with the cited ε-net theorem as an
  explicit hypothesis;
* Theorem 6.12 for the corrected order of Algorithm 2: for every
  implementation of the ERM, counting and generation oracles meeting
  Definitions 9–11, the output is a densifier with probability `≥ 1 − δ`.
  Running time is dropped; the oracle calls are visible in `algorithm2`;
* Theorem 6.8, combinatorial core: the smallest-positive-index learner on
  Blum's class is `ε`-close in total variation with `(1/ε) log(1/δ)` samples,
  for every seed and every length-doubling `G`;
* Theorem 6.20, combinatorial core: exact sampling and counting, ERM over at
  most `2N + 1` candidates, an SQ learner with `k + r + 2` queries of tolerance
  `ε/10`, and the counting step of the forger;
* Proposition A.1.

Theorems 6.1, 6.2, 6.5, 6.9, 6.15, 6.16, 6.17, 6.19, Corollary 6.10, Lemmas 6.7
and 6.11, and item 4 of Theorem 6.20 concern running time, pseudorandomness or
signature security and are not stated (see the statement table).
-/

namespace GenLimit.PACLearningToSample.Results

open GenLimit.DiscreteIID GenLimit.PACLearningToSample
open scoped ENNReal NNReal

universe u

variable {α : Type u}

/-! ## Section 5 -/

/-- Theorem 5.1 (p. 15), assuming the ε-net theorem: there is a learner such
that `N ≥ c(VC(C)(log(1/ε) + 1) + 1)/ε` samples (the paper: `Ω̃(VC(C)/ε)`) give,
with probability at least `99%`, a sampler within `ε` of `U⁺_{L*}` in total
variation. The learner is the minimal consistent hypothesis of Appendix B,
sampled with finitely many seeds. -/
theorem theorem_5_1 (hnet : EpsNetTheorem) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (C : Set (Concept (Word n))),
      ∃ A : ℝ → List (Word n) → Sampler (Word n),
        ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ N : ℕ,
          c * ((vcDimC C : ℝ) * (Real.log (1 / ε) + 1) + 1) / ε ≤ N →
            ∀ f ∈ C, (lang f).Nonempty →
              (99 / 100 : ℝ) ≤ probability (samples (uniformOn (lang f)) N)
                {S | tvDist (A ε S).law (uniformOn (lang f)) ≤ ε} :=
  Proofs.theorem_5_1' hnet

/-! ## Section 6.3: Theorem 6.12 -/

/-- Theorem 6.12 (p. 25), for the corrected order of Algorithm 2 and without
running time. For every ERM oracle for `C` and approximate counting and
generation oracles for intersections of at most `n` concepts of `C`, every
target `f ∈ C` with a nonempty language, `ε, δ ∈ (0,1)` and every guess `α̂` with
`α ≤ α̂ ≤ (1 + ε)α` (`α` the mass of `L*`), with probability at least `1 − δ` the
output `h = ⋂ hs` (at most `n + 1` concepts) satisfies
1. `Pr_{U⁺_{L*}}[h = 1] ≥ 1 − ε`, and
2. `Pr_{Unif}[h = 1] ≤ α/γ` with `γ = δ/(64 n N⁻)`. -/
theorem theorem_6_12 {n : ℕ} (hn : 1 ≤ n) (C : Set (Concept (Word n)))
    (O : DensifierOracles (Word n)) (herm : IsERMOracle C O.erm)
    (hgen : IsApproxGeneratorForIntersections C n O.gen)
    (hcount : IsApproxCounterForIntersections C n O.count) (x₀ : Word n)
    (f : Concept (Word n)) (hf : f ∈ C) (hne : (lang f).Nonempty)
    (ε δ αhat : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hα : mass (lang f) ≤ αhat) (hα' : αhat ≤ (1 + ε) * mass (lang f)) :
    1 - δ ≤ probability (algorithm2 O x₀ (uniformOn (lang f)) n C.ncard ε δ αhat)
      {hs | hs.length ≤ n + 1 ∧
        1 - ε ≤ probability (uniformOn (lang f)) ↑(interLang hs) ∧
        mass (interLang hs) ≤ mass (lang f) / alg2Gamma n C.ncard δ} :=
  Proofs.theorem_6_12' hn C O herm hgen hcount x₀ f hf hne ε δ αhat hε hε1 hδ hδ1 hα hα'

/-! ## Section 6.2: Theorem 6.8 -/

/-- Theorem 6.8 (p. 22), combinatorial core: for every length-doubling `G`
and every seed `s` (not only `s ∈ S_good`), `N ≥ (1/ε) log(1/δ)` i.i.d. samples
from `U⁺_{c_s}` give, with probability at least `1 − δ`, a hypothesis
`h_{s, x_s^{i*}, 1}` whose uniform distribution is within `ε` of `U⁺_{c_s}`.
Dropped: that `U⁺_h` can be sampled efficiently (needs `s ∈ S_good`) and that
`h` is computable without `s` in polynomial time (Lemma 6.4; the
information-theoretic part is `blumHyp_seed_free`). -/
theorem theorem_6_8_core {k : ℕ} (G : Bits k → Bits (2 * k)) (s : Bits k)
    (hne : (lang (blumConcept G s)).Nonempty) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (N : ℕ)
    (hN : (1 / ε) * Real.log (1 / δ) ≤ N) :
    1 - δ ≤ probability (samples (uniformOn (lang (blumConcept G s))) N)
      {S | tvDist (uniformOn (lang (blumLearner G s S))) (uniformOn (lang (blumConcept G s))) ≤
        ε} :=
  Proofs.theorem_6_8_core' G s hne ε δ hε hδ N hN

/-! ## Section 6.5: Theorem 6.20 -/

section Signature

variable {k ℓ d r : ℕ}

/-- Theorem 6.20, item 1 (p. 38), combinatorial core: the generator of the
proof has law exactly `U⁺_{L_{p,s}}`, and the mass of `L_{p,s}` is
`2^{ℓ−n}` if `pk(s) = p` and `2^{ℓ+d−n}` otherwise. -/
theorem theorem_6_20_sampling_core (S : UniqueSignatureScheme k ℓ d r) (p : Bits k)
    (s : Bits r) :
    sigSampler S p s = uniformOn (sigLang S p s) ∧
      mass (sigLang S p s) =
        (if S.pk s = p then (2 : ℝ) ^ ℓ else 2 ^ (ℓ + d)) / 2 ^ (k + ℓ + d + (r + 1)) :=
  Proofs.theorem_6_20_sampling_core' S p s

/-- Theorem 6.20, item 2 (p. 39), combinatorial core: for every labeled data
set of size `N` there are at most `2N + 1` candidate descriptions such that
every concept of `C` labels the data exactly as some candidate does, so ERM
over `C` is ERM over the candidates. -/
theorem theorem_6_20_erm_core (S : UniqueSignatureScheme k ℓ d r)
    (data : List (SigPoint k ℓ d r × Bool)) :
    ∃ cands : Finset (Bits k × Bits r), cands.card ≤ 2 * data.length + 1 ∧
      ∀ p s, ∃ q ∈ cands, ∀ e ∈ data, sigConcept S p s e.1 = sigConcept S q.1 q.2 e.1 :=
  Proofs.theorem_6_20_erm_core' S data

/-- Theorem 6.20, item 3 (p. 40), without running time: the SQ algorithm of
the proof asks at most `k + r + 2` queries, all of tolerance `ε/10`, and for
every distribution, target and valid oracle its output has error at most `ε`. -/
theorem theorem_6_20_sq_core (S : UniqueSignatureScheme k ℓ d r) (ε : ℝ) (hε : 0 < ε) :
    (sigSQProgram S ε).Uses (k + r + 2) (ε / 10) ∧
      ∀ (D : PMF (SigPoint k ℓ d r)) (p : Bits k) (s : Bits r)
        (O : SQuery (SigPoint k ℓ d r) → ℝ → ℝ), IsSTATOracle D (sigConcept S p s) O →
          LiRamanTewari.predictionRisk D (sigConcept S p s) ((sigSQProgram S ε).run O) ≤ ε :=
  Proofs.theorem_6_20_sq_core' S ε hε

/-- Theorem 6.20, item 3, in the form of Definition 6 (derived). -/
theorem theorem_6_20_sq_learner (S : UniqueSignatureScheme k ℓ d r) :
    IsSQLearner (sigClass S) (fun ε _ => PMF.pure (sigSQProgram S ε)) := by
  intro D f hf ε δ hε hδ O hO
  obtain ⟨⟨p, s⟩, rfl⟩ := hf
  have h := (theorem_6_20_sq_core S ε hε).2 D p s O hO
  change 1 - δ ≤ probability (PMF.pure (sigSQProgram S ε)) _
  have h1 : probability (PMF.pure (sigSQProgram S ε))
      {P | LiRamanTewari.predictionRisk D (sigConcept S p s) (P.run O) ≤ ε} = 1 := by
    unfold probability
    rw [PMF.toOuterMeasure_pure_apply]
    simp [h]
  rw [h1]
  linarith

/-- Theorem 6.20, item 4 (p. 41), the counting step of the forger: if
`pk(s) = p` and a law is within `1/4` of `U⁺_{V_p}`, it outputs a valid
signature on a message outside `m₁, …, m_N` with probability at least
`3/4 − N/2^ℓ`. RMA security and running time are not modeled. -/
theorem theorem_6_20_forger_core (S : UniqueSignatureScheme k ℓ d r) (s : Bits r)
    (ms : List (Bits ℓ)) (μ : PMF (SigPoint k ℓ d r))
    (hμ : tvDist μ (uniformOn (sigLang S (S.pk s) s)) ≤ 1 / 4) :
    3 / 4 - (ms.length : ℝ) / 2 ^ ℓ ≤
      probability μ {z | ∃ m, m ∉ ms ∧ z = (S.pk s, m, S.sign m s, zeroTag r)} :=
  Proofs.theorem_6_20_forger_core' S s ms μ hμ

end Signature

/-! ## Appendix A -/

/-- Proposition A.1 (p. 48): a balanced sampler with `(1 − ε)`-breadth and
`ε'`-hallucination rate is within `max(ε, ε')` of `U⁺_{L*}` in total
variation. -/
theorem proposition_A_1 [Fintype α] [DecidableEq α] [Inhabited α] (μ : PMF α) (L : Finset α)
    (hL : L.Nonempty) (hbal : IsBalanced μ) (ε ε' : ℝ) (hbr : 1 - ε ≤ breadth μ L)
    (hcons : 1 - ε' ≤ consistency μ L) :
    tvDist μ (uniformOn L) ≤ max ε ε' :=
  Proofs.proposition_A_1' μ L hL hbal ε ε' hbr hcons

end GenLimit.PACLearningToSample.Results
