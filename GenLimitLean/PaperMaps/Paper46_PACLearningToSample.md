# PAC Learning to Sample: On Computational Aspects of Language Generation

Alkis Kalavasis, Shuchen Li, and Manolis Zampetakis. [arXiv:2611.33464v1](https://arxiv.org/abs/2611.33464v1) (24 November 2026, stat.ML). The library registers this paper as P46 [KLZ 26]. It studies the PAC model of language generation of De, Diakonikolas and Servedio [DDS15]: from i.i.d. positive examples of a target language `L* = f⁻¹(1)`, `f ∈ C`, output a sampler whose output law is `ε`-close in total variation to the uniform distribution `U⁺_{L*}`.

This is a partial formalization by design (class D). The library has no model of running time, pseudorandom generators or functions, one-way functions or signature security. So the oracle reductions and the constructions are formalized with running time dropped. Each efficiency claim is recorded as not formalized, and each cryptographic or time-only statement is recorded with the reason. Everything that is stated is proved. Every theorem depends only on `propext`, `Classical.choice` and `Quot.sound` ([`Audit.lean`](../GenLimit/Paper46_PACLearningToSample/Audit.lean)). One cited result is assumed, not proved: the ε-net theorem, as the explicit hypothesis `EpsNetTheorem` of Theorem 5.1. One printed algorithm is false: Algorithm 2 as printed (and its informal version, Algorithm 1). A Lean counterexample refutes it, and Theorem 6.12 is proved for the count-first order.

From GenLimitLean, build this development with

```sh
lake build GenLimit.Paper46_PACLearningToSample
lake env lean GenLimit/Paper46_PACLearningToSample/Audit.lean
```

Page numbers are the printed ones, which equal the PDF pages of arXiv v1 (SHA-256 `e88495259df18bdea28abe6f078f5ee593f8afe61cb530105cf19f7a3fe15397`). Main results are in the namespace `GenLimit.PACLearningToSample.Results` ([`Results/Overview.lean`](../GenLimit/Paper46_PACLearningToSample/Results/Overview.lean)). Supporting results are in the same namespace ([`Results/Supporting.lean`](../GenLimit/Paper46_PACLearningToSample/Results/Supporting.lean)). The definitions are in `GenLimit.PACLearningToSample`:

- the model, the oracle specifications and Appendix A: [`Definitions.lean`](../GenLimit/Paper46_PACLearningToSample/Definitions.lean);
- Blum's class and the signature class: [`Constructions.lean`](../GenLimit/Paper46_PACLearningToSample/Constructions.lean);
- Algorithm 2 (both orders) and the two data laws of Lemma 6.18: [`Algorithm2.lean`](../GenLimit/Paper46_PACLearningToSample/Algorithm2.lean).

## Conventions

- **Domain.** A point of `{−1,1}ⁿ` is `Word n := Fin n → Bool`, with `true` standing for `1`. Bit strings of Sections 6.2 and 6.5 are `Bits m := Fin m → Bool`. A concept is `Concept α := α → Bool`. Its language `lang f` is the finset of 1-inputs, and `posSet f` is the same set as a Core `Generic.Language`. The general notions are stated for any finite type.
- **Distributions.**
  - `U⁺_L` is `uniformOn L`, which is Mathlib's `PMF.uniformOfFinset` (a point mass at `default` on `∅`, never reached: every statement assumes a nonempty target).
  - Probabilities are the library's `DiscreteIID.probability`. `N` i.i.d. draws are `DiscreteIID.samples p N`, an ordered list.
  - `mass s = |s|/|α|` is the paper's `Pr_{x∼Unif}[x ∈ s]`.
  - Logarithms are `Real.log` (natural), and sample sizes are ceilings of the printed real values.
  - `|C|` is `C.ncard`; every class on a finite domain is finite.
- **Total variation.** `tvDist p q = ½ ∑ₓ |p x − q x|`, real-valued. It is definitionally the general `GenLimit.Support.TotalVariation.tvDist` (`Proofs.tvDist_eq_support := rfl`). The paper's distance is conditional on the training sample (Remark 1). Lean measures it for the fixed output sampler or hypothesis.
- **Samplers and learners (Definition 1).**
  - A `Sampler α` reads `seedLength` uniformly random bits, and its output law is `Sampler.law`. The seed length is not bounded.
  - A learner maps `ε`, `δ` and an ordered sample to a distribution over samplers.
- **Oracles.**
  - An oracle is any function meeting the time-free specification of Definitions 3, 4, 9, 10 and 11 (`IsERMOracle`, `IsApproxCounter…`, `IsApproxGenerator…`).
  - The counter outputs a `PMF ℝ`. The generator outputs `PMF (Option α)`, with `none` for failure, and a failure is replaced by a fixed point `x₀`, as in the remark after Definition 11.
  - Intersections are of at most `K` concepts; Theorem 6.12 uses `K = n`.
- **Statistical queries.** An SQ algorithm is a tree of queries with tolerances whose leaves are hypotheses (`SQProgram`), run against any oracle strategy meeting Definition 5 (`IsSTATOracle`). Oracle strategies are memoryless (the answer depends on `(q, τ)` only); this is harmless for Theorem 6.20 item 3, whose proof uses only per-answer accuracy, and for learnability, since an algorithm can cache repeated queries. Errors are P02's `predictionRisk`.
- **Filtered data.** Training sets in Definition 12, Definition 13 and Lemma 6.18 are multisets.

## Scope

The 56 numbered items, as formalized (F), core only (C) or not formalizable (N):

| Paper | Page | Class | Lean declaration | Status / reason |
| --- | --- | --- | --- | --- |
| Definition 1 | 4 | C | `PACLearnsToSample`, `successProb`, `Sampler.law` (Definitions) | time-free; `T_C` and the seed bound `m = poly(n)` dropped; holds for every class by Theorem 5.1 |
| Remark 1 | 4 | F | `remark_1_memorizer`, `remark_1_unconditional`, `empirical` (Supporting) | proved: `TV(U_S, U⁺_{L*}) = 1 − |S|/|L*|` and the unconditional law of the memorizer is the target law |
| Informal Theorem 1 | 6 | N | none | restates Theorem 6.2 |
| Informal Theorem 2 | 7 | N | none | restates Theorem 6.16 |
| Informal Theorem 3 | 7 | C | see Theorem 6.20 | restates Theorem 6.20 |
| Informal Theorem 4 | 8 | N | none | restates Theorem 6.19 |
| Claim 3.1 | 10 | F | `lemma_6_13` | restates Lemma 6.13 |
| Algorithm 1 | 10 | N | refuted with Algorithm 2 | informal version of Algorithm 2, same printed order |
| Claim 3.2 | 11 | F | `lemma_6_14` | restates Lemma 6.14 |
| Claim 3.3 | 11 | F | `claim_3_3` (Supporting) | proved for one round with the mass condition as a hypothesis; as stated it fails at round 1 of the printed order |
| Theorem 5.1 | 15 | C | `theorem_5_1`; `theorem_5_1_general`, `theorem_5_1_finite` (Supporting) | proved with `hnet : EpsNetTheorem` (cited); `theorem_5_1_finite` needs no hypothesis; seed bound not stated |
| Definition 2 | 15 | C | `HasMistakeBound` (Definitions) | time-free; efficiency dropped |
| Definition 3 | 16 | C | `IsApproxCounter`, `CountSpec` | time-free |
| Definition 4 | 16 | C | `IsApproxGenerator`, `GenSpec` | time-free; nonempty languages only |
| Definition 5 | 17 | F | `IsSTATOracle` | faithful (memoryless oracle) |
| Definition 6 | 17 | C | `IsSQLearner`, `SQProgram`, `SQProgram.Uses` | time-free; explicit query and tolerance bounds in place of efficiency |
| Theorem 6.1 | 17 | N | none | implicit in [DDS15]; time-free it follows from Theorem 5.1 |
| Theorem 6.2 | 18 | N | none (`theorem_6_8_core` provides the core) | needs one-way functions and polynomial time; item 1 is false without time (halving makes at most `k` mistakes) |
| Definition 7 | 18 | N | none | no polynomial-time distinguishers; Lean uses any length-doubling `G` |
| Definition 8 | 18 | N | none | same; the GGM tree is `ggmValue` |
| Theorem 6.3 | 19 | N | none (`ggmValue` implements the construction) | [GGM86], cited; pseudorandomness not modelled |
| Example 1 | 19 | F | `example_1_table`, `example_1_learner` (Probes) | checked by `decide` |
| Lemma 6.4 | 19 | C | `lemma_6_4_core`, `blumHyp_seed_free`, `wordIndex_blumPoint` (Supporting) | one forward map built from `G` only; running time dropped |
| Theorem 6.5 | 20 | N | none | [Blu94, Theorem 3.1], cited; polynomial time; time-free PAC learnability of a finite class is not stated |
| Observation 6.6 | 20 | N | `blumLearner` (construction only) | the positive-only learner is defined and used in Theorem 6.8; the PAC claim rests on Theorem 6.5 |
| Lemma 6.7 | 21 | N | none | pseudorandomness of the GGM family |
| Theorem 6.8 | 22 | C | `theorem_6_8_core` | every `G` and every seed, conditional TV; `blumLearner G s` takes `s` but is seed-free on samples from `c_s`, and `theorem_6_8_seed_free` states one learner for all seeds (`∃ A ∀ s`); efficient sampling (`S_good`) and time dropped |
| Theorem 6.9 | 23 | N | none | false without time; needs polynomial-time learners and pseudorandomness |
| Corollary 6.10 | 23 | N | none | needs one-way functions |
| Lemma 6.11 | 23 | N | none | [Blu94, Corollary 3.4], cited; polynomial-time distinguishers |
| Definition 9 | 24 | C | `IsERMOracle`, `empiricalError` | time-free |
| Definition 10 | 24 | C | `IsApproxCounterForIntersections`; bridge `isApproxCounter_of_intersections` | time-free, at most `K` concepts |
| Definition 11 | 24 | C | `IsApproxGeneratorForIntersections`; bridge `isApproxGenerator_of_intersections` | time-free, at most `K` concepts, nonempty intersections |
| Theorem 6.12 | 25 | C | `theorem_6_12`; `algorithm2`, `alg2Gamma` (Algorithm2) | count-first order of Algorithm 2, `γ = δ/(64n⌈2 ln(8n|C|/δ)⌉)`; oracle-call counts and running time not stated |
| Remark 2 | 25 | N | none | prose |
| Algorithm 2 | 26 | N | `algorithm2_printed_counterexample` (refutes), `algorithm2Printed` | the printed order is false; the refutation is not coverage |
| Lemma 6.13 | 26 | F | `lemma_6_13` | proved, any finite domain and any nonempty target |
| Lemma 6.14 | 27 | F | `lemma_6_14` | proved, any nonempty `g` and any law within `δ/(2N)` of `U⁺_g` |
| Theorem 6.15 | 29 | N | none | [DDS15, Appendix C], cited; an efficient reduction, trivial without time |
| Theorem 6.16 | 30 | N | none (`theorem_6_12` provides the densifier step) | time-free it follows from Theorem 5.1 |
| Definition 12 | 30 | F | `negFilter` | faithful, multisets |
| Definition 13 | 31 | C | `IsNegFilterPACLearner` | time-free; "large enough `N₀`" is a threshold function `N₀min δ` |
| Theorem 6.17 | 31 | N | none (`lemma_6_18` provides a step) | time-only; loop bound undefined at `p = 1/2` and `≤ 0` for `p > 1/2` |
| Remark 3 | 32 | N | none | prose about query counts |
| Algorithm 3 | 33 | N | `simulatedData`, `filteredData` (construction only) | the loop is time-only; `h⁰ = 1` need not lie in `C′` |
| Lemma 6.18 | 33 | F | `lemma_6_18`, `simulatedData_eq`, `simulatedOne` (Supporting) | proved with multisets; false for ordered lists |
| Theorem 6.19 | 36 | N | none | time-free it follows from Theorem 5.1 |
| Definition 14 | 36 | C | `UniqueSignatureScheme` | combinatorial part (keys, deterministic signing, verification, correctness) |
| Definition 15 | 37 | N | none | RMA security; polynomial-time adversaries |
| Definition 16 | 37 | F | `UniqueSignatureScheme` (field `unique`) | faithful |
| Theorem 6.20 | 37–41 | C | `theorem_6_20_sampling_core`, `theorem_6_20_erm_core`, `theorem_6_20_sq_core`, `theorem_6_20_sq_learner`; `theorem_6_20_forger_core` | items 1–3 without efficiency; item 4 needs RMA security, only the forger's counting step is proved (not coverage) |
| Lemma 6.21 | 38–39 | F | `lemma_6_21_valid`, `lemma_6_21_invalid`; `sigLang_inter` (Supporting) | proved |
| Definition 17 | 47 | F | `consistency` | faithful |
| Definition 18 | 47 | F | `breadth` | faithful |
| Definition 19 | 48 | F | `IsBalanced` | faithful (nonempty subset) |
| Proposition A.1 | 48 | F | `proposition_A_1` | proved, any finite type |

Polynomial running time and cryptographic claims are out of scope. In the registry:

- the C items have one or more full components (the time-free content) and a none component (efficiency);
- the N items have none coverage with the reason;
- a provides-core or construction link on an N card (for example `theorem_6_8_core` on Theorem 6.2, `ggmValue` on Theorem 6.3) shows the time-free content and is not counted as coverage;
- the printed Algorithm 2 has a refuted card with none coverage, a `refutes` link to the counterexample and a `corrects` link to `algorithm2`.

Restatements share a card with the result they restate:

- Claims 3.1 and 3.2 are on the cards of Lemmas 6.13 and 6.14;
- Algorithm 1 is on the card of the printed Algorithm 2;
- Informal Theorems 1–4 are on the cards of Theorems 6.2, 6.16, 6.20 and 6.19.

Unnumbered claims with their own cards:

| Paper | Page | Lean declaration | Status |
| --- | --- | --- | --- |
| ε-net theorem, used in Appendix B | 49 | `EpsNetTheorem` (Supporting, a `Prop`) | cited, assumed as an explicit hypothesis; the finite-family case is `lemma_6_13` |
| Remark after Definition 11: replacing a failure by a fixed point costs `δ` | 24 | `genSpec_failure_replaced` (Supporting) | proved |

The steps of the proofs are also stated in `Results/Supporting.lean`:

- the total-variation facts (`tvDist_nonneg`, `tvDist_comm`, `tvDist_le_one`, `tvDist_triangle`, `abs_probability_sub_le_tvDist`, `tvDist_map_le`, `tvDist_samples_le`, `tvDist_uniformOn`) and `mass_eq_probability`;
- the steps of Appendix B (`vcDim_missed_le`, the VC dimension of the missed positives is at most `VC(C)`; `exists_sampler_tvDist_le`, rejection sampling with finitely many seeds);
- the intersection identity `sigLang_inter` of p. 38.

The claim cards, with source assessments, are in [`registry/papers/P46.json`](../../registry/papers/P46.json): 51 cards, 15 full, 16 partial (the C items and the ε-net theorem) and 20 none (the N items and the refuted printed Algorithm 2).

## Level 1 decisions (9 December 2026)

1. **Theorem 6.12 is stated for the count-first order of Algorithm 2.** At the start of each round, `algorithm2` counts `⋂ hs` (accuracy `ε`, confidence `δ/(4n)`) and stops if the count is at most `α̂/(γ(1 + ε)²)`. Otherwise it draws `N⁻` negatives from `⋂ hs` (generation accuracy `δ/(8nN⁻)`) and calls ERM. After `n` rounds it returns without a further count; the mass is then at most `2⁻ⁿ ≤ α/γ` by halving. This keeps the printed oracles, `N⁺`, `N⁻`, accuracies and confidences, and the union bound `δ/4 + n · 3δ/(4n) = δ`. It is also the order of the paper's own Algorithm 3.

   The printed order is kept as `algorithm2Printed`, and `algorithm2_printed_counterexample` refutes it. That refutation records a printed error; it is not coverage of any claim.

2. **`γ = δ/(64 n ⌈2 ln(8n|C|/δ)⌉)`** (`alg2Gamma`, with `N⁻ = alg2NMinus`), the `γ` of Algorithm 2's threshold, with `N⁻` rounded up. The bound `α/γ` is at most 1.24 times the printed theorem's, so it is weaker, never stronger. `gamma_vs_printed` checks that Lean's `γ` is between 4/5 and 1 times the printed one. `theorem_6_12_every_class` shows the oracle hypotheses can be met for every nonempty class (`theorem_6_12_hypotheses_satisfiable` covers one class only). The algorithm's threshold and the conclusion use the same `γ`, as the proof requires.

3. **The ε-net theorem is the explicit hypothesis `EpsNetTheorem`**, a cited external result (the convention of the P37 Galvin–Prikry card):
   - only `theorem_5_1` and `theorem_5_1_general` take it;
   - `theorem_5_1_finite` proves the same conclusion for every class without it, with `log|C|` in place of `VC(C)`.
   - Its card is partial: the published case is not formalized, and the finite-family case is `lemma_6_13`.

4. **The reading of the reductions.**
   - Every oracle result is stated about the paper's algorithm, written as a program over the oracles. The statement covers every oracle implementation meeting the time-free specifications, adversarial within them.
   - Every construction is stated about the paper's class and learner.
   - A bare existence form would follow from Theorem 5.1 and say nothing about the paper. The step-2 pre-audit found the reading faithful.

No statement in `Results/` changed in steps 2–4.

## Bridges to shared definitions

In [`Bridges.lean`](../GenLimit/Paper46_PACLearningToSample/Bridges.lean), namespace `GenLimit.PACLearningToSample.Bridges`:

| Bridge | Connects to |
| --- | --- |
| `coe_lang` | Core `Generic.Language`: the language of a concept is `posSet` |
| `onlineLearnable_of_hasMistakeBound` | P02 `OnlineLearnable` (Definition 2 with constant regret `M`) |
| `interLang_singleton`, `isApproxCounter_of_intersections`, `isApproxGenerator_of_intersections` | Definitions 10 and 11 with `k = 1` give Definitions 3 and 4 |
| `fresh_probability_ge` | language generation (P01): a law within `ε` of `U⁺_{L*}` outputs an unseen element of `L*` with probability at least `1 − ε − |S|/|L*|` |
| `Proofs.tvDist_eq_support` | `GenLimit.Support.TotalVariation.tvDist`, by `rfl` |

The library is reused directly:

- `DiscreteIID` for probabilities and i.i.d. samples;
- P02 (`LiRamanTewari`) for `OnlinePredictor`, `mistakesFrom`, `labeledBy`, `OnlineLearnable` and `predictionRisk`;
- Mathlib for `Finset.vcDim`, `PMF.uniformOfFinset`, `PMF.binomial` and `PMF.bernoulli`.

## Proof files

All proofs are in [`Proofs/`](../GenLimit/Paper46_PACLearningToSample/Proofs/). `Results/Overview.lean` and most of `Results/Supporting.lean` are thin wrappers. The step-2 blueprint had 87 lemmas (43 small, 40 medium, 4 large), all proved.

| File | Content |
| --- | --- |
| `TV` | the bridge `tvDist_eq_support` and one-term wrappers of the general total-variation lemmas for the paper's `tvDist` |
| `Uniform` | uniform laws: support, point masses, the TV of two uniform laws, Remark 1, freshness, Proposition A.1, the failure-replacement remark |
| `Samples` | Claim 3.3 for one round, the union bound with `(1 − ε)^N ≤ e^{−εN}`, Lemmas 6.13 and 6.14, Remark 1 without conditioning |
| `Statistical` | Theorem 5.1: the VC dimension of the missed positives, rejection sampling with finitely many seeds (`v mod |s|` on `2^m` seeds), the minimal consistent concept and its learner, the general, 99% and finite-class forms |
| `Densifier` | Theorem 6.12: ERM consistency on the good event, the round invariant, halving of the mass, and the adaptive union bound over the recursive program |
| `PrintedCounterexample` | the one-dimensional instance, its oracles, `N⁺ = 6`, `N⁻ = 7` (using `log 2 ∈ (0.693, 0.694)`), and the support of the printed program |
| `NegFilter` | Lemma 6.18: one draw of the simulated and filtered data, the multiset decomposition (by induction on `N₀` with Pascal's rule) and the per-draw coupling |
| `Blum` | the GGM path and the special strings, Lemma 6.4's forward map, the languages of `c_s` and `h_{s,x,b}`, and Theorem 6.8 |
| `Signature` | Lemma 6.21, the intersection identity, Theorem 6.20 items 1–3 and the forger's counting step |

Three general files are new under [`GenLimit/Support/`](../GenLimit/Support/):

| File | Content |
| --- | --- |
| `TotalVariation` | `tvDist` on `PMF`s: nonnegativity, symmetry, `tvDist p p = 0`, the bound by 1, the triangle inequality, the event form `|p(E) − q(E)| ≤ TV`, the minimum formula `1 − ∑ min`, data processing for maps and kernels (`tvDist_map_le`, `tvDist_bind_left_le`, `tvDist_bind_right_le`, `tvDist_bind_weighted`), subadditivity over i.i.d. samples (`tvDist_samples_le`), `probability_bind_le` and the summability facts they use |
| `DiscreteSampleEstimates` | point-mass probabilities, congruence of `bind` on the support and commutation of `bind` with `map`, sums against `bind` and `map`, the expected count over i.i.d. samples (`tsum_samples_count`), `Pr[all N draws in s] ≤ e^{−εN}` (`probability_all_mem_le_exp`) and `mul_exp_le_of_log_le` |
| `BinomialPascal` | `binN`, the binomial law on `ℕ`, with `binN_apply`, its support, and Pascal's rule `binN_succ` (Mathlib has none for `PMF.binomial`); `tsum_bernoulli_mul` |

The step-4 refactor moved these lemmas out of `Proofs/TV`, `Uniform`, `Samples`, `NegFilter`, `Densifier` and `PrintedCounterexample`. `Proofs/TV` keeps the paper's names as wrappers and `export`s, so no proof changed. No duplicate was found in the registry's declaration index or in Mathlib. The paper's `uniformOn` was already Mathlib's `PMF.uniformOfFinset`. No statement in `Results/` changed.

[`Probes.lean`](../GenLimit/Paper46_PACLearningToSample/Probes.lean) contains non-vacuity checks:

- Example 1 in full;
- `tvDist p p = 0`, and distinct point masses are at distance 1 (the factor `½` is right);
- the exact counter and generator meet Definitions 10 and 11 for every class and `K`, and a constant oracle is ERM for a singleton class;
- all hypotheses of Theorem 6.12 hold at once (`theorem_6_12_hypotheses_satisfiable`);
- Definition 1 holds for a one-point language;
- uniform laws are balanced;
- a toy unique signature scheme with `k = ℓ = d = r = 1`;
- copying the target has mistake bound 0;
- SQ leaves use no queries.

## Printed errors and corrections

One printed algorithm is false (item 1). The other items are slips in statements, proofs and notation; none changes a formalized result.

1. **Algorithm 2 (p. 26) and Algorithm 1 (p. 10), the order of a round.**
   - **What is printed.** Round `i` draws negatives from `⋂_{j<i} hʲ`, calls ERM, then counts `⋂_{j≤i} hʲ`. Round 1 therefore draws negatives from `h⁰` with no check that `h⁰` is much larger than `L*`. The proof (pp. 27–28) uses `α̂_{i−1} > α̂/(γ(1 + ε)²)`, and for `i = 1` this refers to an `α̂₀` that is never computed.
   - **The counterexample** (`algorithm2_printed_counterexample`):
     - `n = 1`, `C = {x ↦ x₁, x ↦ −1}`, `L* = {1}`, `ε = 0.99`, `δ = 1/2`, `α̂ = 1/2`;
     - then `N⁺ = 6`, `N⁻ = 7`, and round 1 draws seven copies of the target point as negatives;
     - ERM returns the all-negative concept (6 errors against 7), the count of the empty intersection is 0, and the output has breadth 0.
   - **How badly it fails.** With exact oracles the output has breadth 0 with probability 1. For every valid oracle triple it does so with probability above `0.96 > δ` (checked by hand; the Lean proves the exact-oracle case, `printed_on_counterexample_zero`). On the same instance the count-first order has breadth `≥ 1 − ε` with probability `≥ 1/2` (`repaired_on_printed_counterexample`). It still fails with `log₂` or with floors in the sample sizes.
   - **Correction:** the count-first order (Level 1 decision 1).
2. **The printed loop counts `n + 1` concepts.** At round `n` it counts `⋂_{j≤n} hʲ`, but item 3 of Theorem 6.12 and the use of Definition 10 promise `k ≤ n`. The count-first order counts at most `n`.
3. **`γ` (p. 25 against p. 26).** Theorem 6.12 prints `γ = δ/(128 n log(8n|C|/δ))`, and Algorithm 2 uses `δ/(64nN⁻)`. Lean uses the algorithm's form with `N⁻` rounded up (Level 1 decision 2).
4. **Query counts in Theorem 6.12.** "At most `n` ERM queries" is `n + 1` (`h⁰` included), and "at most `n` queries to the generation oracle" are `n` batches of `N⁻` draws.
5. **Claim 3.3 (p. 11).** Stated for every iteration, it fails at round 1 of the printed order, for the same reason as item 1. `claim_3_3` proves it for a round whose guess has `|L* ∩ g| ≤ β|g|`.
6. **The total-variation display on p. 9** omits the factor `½` (`TV(G, U⁺) = ∑ₓ |G(x) − U⁺(x)|`). Everywhere else the paper uses `½`, and Lean's `tvDist` has it.
7. **Notation.**
   - Definition 1 (p. 4) and Theorem 5.1 (p. 15) use `n` both for the dimension and for the sample size.
   - Definition 8 (p. 18) writes `f_k` for `f_s`.
   - Appendix B (p. 49) cites Proposition A.1 as "Theorem A.1".
   - Lemma 6.13's title misspells "Consistent".
   - Figure 1's legend reads "Negative examples (+)".
   - Appendix B writes `VC(C)/ε` for the hallucination step, which follows from breadth plus minimality.
8. **Definitions 4 and 11 (pp. 16, 24)** presume a nonempty set: no distribution is supported on `∅`. Lean constrains only nonempty targets.
9. **Algorithm 3 (p. 33)** starts from `h⁰ = 1`, which need not lie in `C′`, so the oracles for intersections of `C′` do not literally apply to it.
10. **Theorem 6.17, Remark 3 and Algorithm 3 (pp. 31–33).**
    - The loop bound `T = log(1/α̂)/log(1/(2p))` is undefined at `p = 1/2` and at most 0 for `p > 1/2`, although the theorem allows every `p`.
    - Remark 3's `p = 1` end of the interpolation is not literally Algorithm 3.
    - "`T ≤ n`" needs `p ≤ 1/4`, and "`α̂_i ≤ 2α_i`" needs `(1+ε)³/(1−ε) ≤ 2`, i.e. small `ε`.
    - Constants and "large enough `N₀`" are unspecified.
11. **Lemma 6.18 (p. 33).**
    - The display writes `α_G` for `α_g`.
    - The data sets must be multisets: with ordered lists the simulated data list all positives first, and the bound fails.
12. **Blum's hypothesis `h_{s,x,b}` (p. 20)** leaves the case `j = i`, `y ≠ x` unspecified. `blumHyp` sets it to 0, which does not affect Theorem 6.8.
13. **Theorem 6.8 (p. 22).**
    - The literal order "for any `s* ∈ S_good`, there exists an algorithm" is trivial. `blumLearner G s` takes the seed `s`, but on samples from `c_s` its output does not depend on `s`, and `theorem_6_8_seed_free` gives one learner for all seeds (`∃ A ∀ s`).
    - The rejection range `{i*, …, 2^k}` should end at `2^k − 1`, and "`Pr[M′ ≥ εM] = (1 − ε)^m`" is an equality only when `εM` is an integer (`≤` holds in general).
    - The conclusion "outputs `x` with `d_TV(Law(x), U⁺) ≤ ε`" mixes one output with its law. Lean reads it as the conditional distance `TV(U⁺_h, U⁺_{c_s}) ≤ ε`, which the proof computes.
14. **The remark on p. 14 that finite classes have uniform generators** presumes infinite languages; for a finite target a generator cannot output new strings forever. This is prose and not a claim card.
15. **The ERM step in the proof of Theorem 6.12.** "Since `L*` achieves this minimum" needs the event that the round's negatives miss `L*` (Claim 3.3's event). The Lean proof conditions on it.
16. **Theorem 6.20 item 2.** The existential candidate set is a real ERM statement: `erm_over_candidates` shows a minimizer over the at most `2N + 1` candidates minimizes the empirical error over all of `sigClass S`.

Not paper errors:

- The step-1 statement table described Theorem 5.1's sample size as `Θ̃(VC(C)/ε)`. The paper prints `Ω̃(VC(C)/ε)` as a sufficient size and claims no lower bound.
- The docstring of `EpsNetTheorem` (frozen) cites Haussler–Welzl and Blumer–Ehrenfeucht–Haussler–Warmuth. The form it states, with no `log d` factor, is the latter's; see the table of cited results.

### Modelling choices recorded for review

- **Explicit constants** replace `O(·)` and `Ω̃(·)`:
  - Theorem 5.1: `c(VC(C)(log(1/ε) + 1) + 1)/ε`. The inner `+1` keeps the VC term as `ε → 1`, and the outer `+1` absorbs `log 100` and the case `VC(C) = 0`.
  - `theorem_5_1_finite`: `(2/ε) log(100|C|)`.
  - `theorem_5_1_general`: `+ log(1/δ)`.
  - Theorem 6.8: `(1/ε) log(1/δ)`.
  - Theorem 6.20: `2N + 1` candidates, and `k + r + 2` queries of tolerance `ε/10`.
- **The learner of Theorem 5.1 is deterministic.** It is Appendix B's minimal consistent concept, sampled with finitely many seeds. Rejection sampling is exact only up to an arbitrarily small `η`, which the strict inequality on the ε-net event absorbs.
- **Theorem 6.8** holds for every length-doubling `G` and every seed with a nonempty `c_s`, not only `s ∈ S_good`. `blumLearner` takes `s` as an argument, but its output depends only on the minimal training point (`blumHyp_seed_free`, via `lemma_6_4_core`).
- **Theorem 6.20 item 2** is existential: some `≤ 2N + 1` candidates realize every labeling. The constructive candidate list `(p₀, T_p, s_p)` of the proof is not stated.
- **ERM oracles** are deterministic functions of ordered lists. The theorems quantify over all of them, and the proofs use only per-call minimality.
- **Definition 13's "large enough `N₀`"** is a function `N₀min δ`, and the rate a function `rate N₀ δ` that does not depend on `p`. No formalized result uses it.

## Cited external results

| Cited result | Where | Lean |
| --- | --- | --- |
| ε-net theorem, `O((d log(1/ε) + log(1/δ))/ε)` (Blumer, Ehrenfeucht, Haussler and Warmuth 1989, Theorem A2.1; the paper gives no reference) | Theorem 5.1, Appendix B | **cited result assumed, not proved**: the explicit hypothesis `hnet : EpsNetTheorem` of `theorem_5_1` and `theorem_5_1_general`; the finite-family case is `lemma_6_13`, and `theorem_5_1_finite` avoids it |
| Total variation of products, data processing, union bound, `(1 − ε)^N ≤ e^{−εN}` | Lemmas 6.13, 6.14, 6.18, Theorems 6.8, 6.12, 6.20 | proved (`Support.TotalVariation`, `Support.DiscreteSampleEstimates`) |
| Pascal's rule for binomial laws | Lemma 6.18 | proved (`Support.BinomialPascal.binN_succ`) |
| De, Diakonikolas and Servedio [DDS15]: Theorem 6.1 and Theorem 6.15 (Appendix C) | Sections 6.1 and 6.3 | not stated (efficient reductions, trivial without time); not assumed |
| Goldreich, Goldwasser and Micali [GGM86] (Theorem 6.3) | Section 6.2 | not stated (pseudorandomness); the tree is `ggmValue`; not assumed |
| Blum [Blu94]: Lemma 6.4, Theorem 6.5, Lemma 6.11 | Section 6.2 | Lemma 6.4's core proved; Theorem 6.5 and Lemma 6.11 not stated; not assumed |
| RMA-secure unique signatures [BR96, MRV99, BLS01, Lys02, BB04, DY05, HW10] | Theorem 6.20 | not stated; not assumed |
| Hoeffding, Kearns's SQ results, Maass–Turán [MT94], Dyer [Dye03] | Sections 6.1, 6.2, 6.4 | not used by any formalized statement |

## Not formalized

- **Running time everywhere.** Every "efficient" clause of Definitions 1–4, 6, 9–11, 13 and 14 and of Theorems 6.8, 6.12 and 6.20, and the seed bound `m = poly(n)` of Definition 1.
- **The reductions to efficient PAC learning to sample.** Theorems 6.1, 6.16 and 6.19 and the cited Theorem 6.15. Time-free, each follows from Theorem 5.1.
- **Pseudorandomness and Blum's class.** Theorem 6.2, Definitions 7 and 8, Theorem 6.3, Theorem 6.5, Lemma 6.7, Theorem 6.9, Corollary 6.10 and Lemma 6.11. Their time-free content is Lemma 6.4's core, Theorem 6.8's core and Example 1.
- **Negative filtering.** Theorem 6.17, Remark 3 and the loop of Algorithm 3, which are time-only and underspecified; Lemma 6.18 is proved.
- **Signatures.** Definition 15 and the reduction of Theorem 6.20 item 4; only the forger's counting step is proved.
- **Prose.** Remark 2, and the intuition and comparisons of Sections 1, 3, 4 and 7.
- **No human correspondence audit** has been recorded.
