# GenLimit

`GenLimit` is a Lean 4 library for language identification and generation in
the limit. Its numbered paper paths currently formalize #0 Language
Identification, #0A Inductive Inference from Positive Data, #01 Language
Generation, #02 Learning Theory, #03 Hallucination and Mode Collapse, #04
Exploring Facets, #05 Hallucinations, Breadth, and Stability, #06 Noisy
Examples, #07 Density Measures, #08 Hallucination Detection, #09
Representative Language Generation, Paper10 Union-Closedness, #12 Noise,
Loss, and Feedback, #13 Pareto-optimal Non-uniform Generation, #14 List
Language Identification, #15 Partial Enumeration, #17 Infinite Contamination,
#18 Safe Language Generation, #21 Generation in Metric Spaces, #22 Language
Generation with Replay, #23 Banach
Density, #26 Identification with Computational Trace, #27 Feedback Queries and Mistakes, #28
Contrastive Generation, #29 Mistake-Bounded Language Generation, #30
Time-Sensitive Language Generation, #31 Bounded Memory, #32 Infinitely Many
Hallucinations, #35 Space-Efficient Generation, #38 Hallucination Rates, #39
Dense Generation, and
#43 No-Regret Language Generation, while
keeping shared mathematics,
paper-specific developments, and cross-paper comparisons separate.

The project uses Lean 4.24.0 and Mathlib 4.24.0. All completed main theorem
paths, including Paper10 and #12, compile without `sorry`, `admit`, or
project-defined axioms.

## Compiling usage examples

The separate [`Examples`](Examples/) library contains five small downstream
proofs showing how to use Core stabilization and contamination results, the
canonical finite tell-tale API, a paper `Results/Overview` facade, and an
explicit cross-paper bridge. They prove concrete consequences rather than
serving only as declaration checks.

```bash
lake build Examples
```

[`Examples.lean`](Examples.lean) is the example umbrella compiled by CI. It is
deliberately not imported by `GenLimit.lean`, so examples remain clients of
the public library rather than dependencies of it.

## Main results

Paper-facing source modules use the `PaperID_ShortTitle` convention. IDs are
normally numeric; `#0A` is the adjacent foundational Angluin entry between
`#0` and `#01`. Existing declaration namespaces such as `GenLimit.Gold`,
`GenLimit.Angluin`, and `GenLimit.KM` remain stable
so this pre-1.0 organizational rename does not unnecessarily break theorem
users. The package version is `0.4.0`; importers should use the numbered module
paths shown below.

| Development | Main Lean declaration | Formalized result |
|---|---|---|
| #0 Language Identification — Theorem 7.1 | `GenLimit.Gold.Results.theorem_7_1` | Distinguishability is necessary; collapsing uncertainty makes every enumeration learner succeed; countable allowable-sequence fibers make distinguishability sufficient |
| #0 Language Identification — finite-text learning | `GenLimit.Gold.Results.theorem_I_6` | A computable learner stabilizes to a tester program for each finite target |
| #0 Language Identification — sharp text boundary | `GenLimit.Gold.Results.section_8_finite_superfinite_boundary` | Finite languages are semantically identifiable, and every proper superclass is not |
| #0 Language Identification — complete informants | `GenLimit.Gold.Results.complete_informant_enumeration` | Every indexed family is semantically identifiable from complete positive/negative data |
| #0 Language Identification — superfinite obstruction | `GenLimit.Gold.Text.superfinite_not_semanticallyIdentifiable` | No semantic learner identifies a class containing all finite languages and an infinite language from arbitrary positive text |
| #0A Positive-Data Inference — semantic characterization | `GenLimit.Angluin.semanticallyInferrable_iff_conditionTwo` | Semantic positive-data inferrability iff every indexed language has a finite tell-tale |
| #0A Positive-Data Inference — effective Theorem 1 | `GenLimit.Angluin.theoremOne` | Computable positive-data inference iff there is a uniformly computable finite tell-tale enumeration |
| #0A Positive-Data Inference — Theorems 2–4 | `GenLimit.Angluin.theoremTwo`, `theoremThree`, `theoremFour` | Separations for nonuniform tell-tales, terminating tell-tale output, and conservative identification |
| #0A Positive-Data Inference — Theorem 5 | `GenLimit.Angluin.theoremFive` | A single effective machine identifies the family consistently, responsively, and conservatively under Conditions 3 and 5 |
| #0A Positive-Data Inference — effective Corollary 1 | `GenLimit.Angluin.corollaryOne` | The effective characterization implies the corresponding finite-tell-tale condition |
| #0A Positive-Data Inference — effective Corollary 2 | `GenLimit.Angluin.corollaryTwo` | Finite thickness implies effective positive-data inferrability |
| #0A Positive-Data Inference — effective Corollary 3 | `GenLimit.Angluin.corollaryThree` | Finite tell-tales plus computable indexed-language inclusion imply effective inferrability |
| #01 Language Generation — semantic | `GenLimit.KM.Semantic.kleinbergMullainathan_main` | Round-indexed, noncomputable Section 4 guarantee (4.6) |
| #01 Language Generation — observed-set interface | `GenLimit.KM.SetInterface.kleinbergMullainathan_set_interface_with_repetitions` | Literal finite-set-only Section 4 guarantee for arbitrary exact presentations, including repetitions |
| #01 Language Generation — finite-query | `GenLimit.OracleFamily.kleinbergMullainathan_main` | Stateful endpoint-test algorithm from the NeurIPS proceedings |
| #01 Language Generation — countable-universe transport | `GenLimit.KM.Transport.kleinbergMullainathan_main_of_equiv`, `GenLimit.KM.Transport.kleinbergMullainathan_main_countable` | Theorem 2.1 transported along an explicit `α ≃ ℕ`, plus a classical convenience wrapper for an arbitrary countable ambient type |
| #01 Language Generation — finite-family uniform | `GenLimit.KM.FiniteFamily.theorem_2_2`, `GenLimit.KM.Transport.FiniteFamily.theorem_2_2_of_equiv` | Theorem 2.2: a fixed-sample membership-query scan produces an infinite pairwise-distinct target-minus-sample sequence |
| #01 Language Generation — robust prompts | `GenLimit.KM.Results.theorem_7_1`, `theorem_7_1_in_universe` | Appendix A.5 finite-prefix search; eventual fresh target strings extending adversarially changing robust prompts, with a prompt-independent threshold |
| #02 Learning Theory — prediction landscape | `GenLimit.LiRamanTewari.Results.theorem_4_1` | Six regions for distribution-free PAC learning, causal online learning, and uniform generation. |
| #02 Learning Theory — uniform characterization | `GenLimit.LiRamanTewari.Results.theorem_3_3`, `theorem_3_3_sample_complexity_bounds` | Uniform generation iff finite closure dimension, with the optimal threshold in `[C(H), C(H)+1]` |
| #02 Learning Theory — nonuniform characterization | `GenLimit.LiRamanTewari.Results.theorem_3_5` | Nonuniform generation iff there is a nondecreasing finite-closure cover |
| #02 Learning Theory — background restatements | [`Results/Background.lean`](GenLimit/Paper02_LearningTheory/Results/Background.lean): `Results.theorem_2_2`, `theorem_2_3_countable`, `theorem_2_4`, `theorem_2_5` | Gold/Angluin identification and KM generation results restated as P02 Theorems 2.2--2.5; explicit import or `GenLimit` |
| #02 Learning Theory — Gold/Angluin bridges | `GenLimit.GoldP02Separation.theorem_2_2_countable_uus_not_identifiable`, `GenLimit.Angluin.theorem_2_3_countable`, `GenLimit.Paper02IdentificationDiagnostics.printed_theorem_2_3_is_false` | Theorem 2.2, corrected countable Theorem 2.3, and a counterexample to its printed arbitrary-class wording |
| #02 Learning Theory — prompted characterization | `GenLimit.LiRamanTewari.Results.theorem_5_1`, `theorem_5_2` | Prompted uniform and nonuniform closure characterizations |
| #02 Learning Theory — Appendix C | `GenLimit.LiRamanTewari.Results.theorem_C_2`, `theorem_C_4`, `euc_not_imply_uniform` | Generation from finite/nondecreasing EUC covers, plus an explicit EUC-but-not-uniform witness |
| #03 Hallucination and Mode Collapse — statistical rates | `GenLimit.HallucinationModeCollapse.Results.theorem_3_1`, `theorem_3_2`, `theorem_3_3` | Identification-rate dichotomy plus generation and breadth rate results in the documented models; `Results.Additional` separately exposes the derived oracle-based exponential identification guarantee |
| #03 Hallucination and Mode Collapse — token support | `GenLimit.HallucinationModeCollapse.Results.theorem_3_4` | Ordinary computable complete-word support for encoded token machines with every-tape local termination; compatible auxiliary states and final EOS are checked; outer generation may run forever |
| #03 Hallucination and Mode Collapse — statistical unambiguity | `GenLimit.HallucinationModeCollapse.Results.theorem_3_6` | No vanishing failure rate under the source stability/MOP hypotheses and semantic non-identifiability; corrected loss polarity and a stronger fixed-distribution one-half limsup bound |
| #03 Hallucination and Mode Collapse — statistical approximate breadth | `GenLimit.HallucinationModeCollapse.Results.theorem_3_8` | Stable approximate breadth has positive limsup failure under one valid law on a semantically non-identifiable family; the finite locking/tell-tale proof retains the source pointwise-MOP assumption |
| #03 Hallucination and Mode Collapse — subset-oracle rates | `GenLimit.HallucinationModeCollapse.Results.proposition_3_10` | A certified last-critical membership/subset-query learner has exponential IID identification error under Condition 2, with no tell-tale oracle; ordinary computation follows when both oracles are computable |
| #03 Hallucination and Mode Collapse — online breadth | `GenLimit.HallucinationModeCollapse.Results.theorem_3_5`, `theorem_3_7`, `theorem_3_9` | Explicit PMF/MOP statements for breadth, stable unambiguity, and stable approximate breadth; oracle and ordinary-computation hypotheses are distinguished |
| #03 Hallucination and Mode Collapse — tell-tale relationships | `GenLimit.HallucinationModeCollapse.finiteCollection_conditionTwo`, `finiteLanguages_conditionTwo` | Standalone finite-tell-tale lemmas motivated by Propositions 3.11--3.12; the full statistical/computation endpoints are in `Results.Overview` |
| #04 Exploring Facets — overview | `GenLimit.CharikarPabbaraju.Results.theorem_1`, `theorem_2`, `theorem_3`, `theorem_4`, `theorem_5` | All five overview theorems, including the membership-query lower bound through detailed Theorem 7 |
| #04 Exploring Facets — detailed | `GenLimit.CharikarPabbaraju.Results.theorem_6`, `theorem_7` | The quantitative non-uniform bound and adaptive membership-query impossibility; the paper's recalled Theorem 8 is the canonical `GenLimit.Angluin.theoremOne` and is not duplicated |
| #05 Breadth and Stability — exact breadth | `GenLimit.BreadthCharacterizations.Results.theorem_3_3` | Exact breadth iff Angluin's condition on encoded words, with the membership and tell-tale oracle sampler |
| #05 Breadth and Stability — approximate breadth | `GenLimit.BreadthCharacterizations.Results.theorem_3_8`, `Results.theorem_3_15` | The weak tell-tale equivalence, its sampling implementation, and the stable characterization. |
| #05 Breadth and Stability — diagonal and oracle constructions | `GenLimit.BreadthCharacterizations.Results.corollary_6_1`, `corollary_7_2`, `lemma_7_5` | Distinct sublanguages on one text, three guarantees for one sampler, and one exhaustive enumerator whose late range is fresh and valid. |
| #05 Breadth and Stability — source findings | `GenLimit.BreadthCharacterizations.Results.theorem_3_15`, `Results.proposition_8_10_literal_specification_inconsistent` | Literal freshness precludes raw-support stability on complete infinite presentations. Theorem 3.15 also gives the whole-target characterization when repetitions are allowed. |
| Paper10 Union-Closedness — overview | `GenLimit.UnionClosedness.theorem_3_1`, `theorem_3_2`, `theorem_3_3` | Existential non-closure witnesses, including Theorem 3.2's autonomous no-adversary-input schedules, plus an uncountable non-uniform class without EUC |
| Paper10 Union-Closedness — detailed witnesses | `GenLimit.UnionClosedness.theorem_4_1`, `theorem_4_3`, `theorem_4_4` | Signed-integer classes realizing the two union separations and the displayed countable cofinite-negative EUC separation |
| Paper10 Union-Closedness — appendix | `proposition_A_1`, `proposition_A_2_pmf`, `ColumnSwitching.remark_A_3` | Deterministic and randomized impossibility, and the concrete infinite-switch construction |
| #12 Noise, Loss, and Feedback — summary generation results | `GenLimit.NoiseLossFeedback.Results.theorem_1_1`, `theorem_1_2`, `theorem_1_3`, `theorem_1_4`, `theorem_1_5`, `theorem_1_6`, `theorem_1_7` | Complete source-facing facade for Theorems 1.1--1.7: union non-closure, noisy/no-sample equivalence, increasing-core characterization, omission and noise hierarchies, and the strict power of mandatory-query infinite feedback |
| #12 Noise, Loss, and Feedback — feedback identification | `GenLimit.NoiseLossFeedback.Results.theorem_1_8` | Complete source-facing facade endpoint for countable-family identification with feedback; detailed Algorithm 4 and finite-feedback results remain available as `theorem_6_3_total_feedback`, `corollary_6_4_total_feedback`, and `theorem_6_7` |
| #13 Pareto-optimal Non-uniform Generation — standard | `GenLimit.ParetoGeneration.Results.theorem_1`, `theorem_4`, `theorem_5` | Finite-prefix Pareto optimality, the arbitrary-scheduler time vector, and exact Pareto optimality under finite canonical sublevels at the distinct-history semantic boundary |
| #13 Pareto-optimal Non-uniform Generation — variants | `GenLimit.ParetoGeneration.Results.theorem_6`, `theorem_7`, `theorem_8`, `theorem_9` | Corrected noisy Theorems 6 and 8, the representative time bound at positive tolerance, and exact Pareto optimality under finite complexity sublevels |
| #14 List Language Identification — characterization | `GenLimit.ListIdentification.Results.theorem_1` | Deterministic Theorem 1: a presentable indexed family is `k`-list identifiable exactly when it satisfies the recursive `k`-Angluin condition |
| #14 List Language Identification — stratification | `GenLimit.ListIdentification.Results.theorem_2` | Deterministic Theorem 2: `k`-list identifiability is equivalent to a cover by `k` relative Angluin-identifiable layers; statistical Theorem 3 remains open |
| #06 Noisy Examples — uniform noise-independent | `GenLimit.NoisyExamples.theorem_3_1` | Uniform noise-independent generation iff the class-wide common intersection is infinite, with the source's implicit ambient-universe assumption exposed |
| #06 Noisy Examples — uniform noise-dependent | `GenLimit.NoisyExamples.theorem_3_3` | Uniform noise-dependent generation iff every fixed noise level has finite noisy closure dimension |
| #06 Noisy Examples — robustification | `GenLimit.NoisyExamples.theorem_3_9` | Ordinary non-uniform generation implies noisy generation in the limit |
| #06 Noisy Examples — appendices | `GenLimit.NoisyExamples.theorem_C_3`, `GenLimit.NoisyExamples.lemma_D_2` | Bounded noisy-closure excess characterization and the finite parity-class separation |
| #07 Density Measures | [Public numbered theorems](GenLimit/Paper07_DensityMeasuresForLanguageGeneration/Results/Overview.lean) | Perfect towers and minimax for both input models. Chronological rules attain lower density one half with compatible orders. An injective text can force zero density for unordered-sample rules. |
| #08 Hallucination Detection — equivalence | `GenLimit.HallucinationDetection.theorem_2_1` | Positive-only hallucination detection in the limit iff semantic identification in the limit |
| #08 Hallucination Detection — tell-tales | `GenLimit.HallucinationDetection.corollary_2_2` | Hallucination detectability iff Angluin's finite tell-tale condition |
| #08 Hallucination Detection — negative examples | `GenLimit.HallucinationDetection.theorem_2_3` | Every indexed family is detectable from every valid complete labeled enumeration |
| #08 Hallucination Detection — Appendix A.2 | `GenLimit.HallucinationDetection.theorem_A_2` | Countable families are generatable in the appendix sense; isolated in the #02-to-#08 bridge |
| #09 Representative Generation — uniform characterization | `GenLimit.RepresentativeGeneration.Published.theorem_3_3`, `corollary_3_4`, `corollary_3_5`, `corollary_3_6` | Group-closure characterization, finite-class consequence, and explicit infinite-universe separation from ordinary uniform generation |
| #09 Representative Generation — non-uniform characterization | `GenLimit.RepresentativeGeneration.Published.theorem_3_7`, `corollary_3_8` | Characterization by a nondecreasing cover of fixed-scale representative-uniform subclasses, with the finite-partition consequence |
| #09 Representative Generation — finite-support findings | `GenLimit.RepresentativeGeneration.Published.lemma_4_3`, `lemma_4_6`, `printed_theorem_4_4_counterexample`, `corrected_lemma_4_8`, `corrected_theorem_4_4` | Necessity and criticality results; a counterexample to the printed finite-support theorem; and separately named exact-profile repairs that do not count as coverage of the printed Lemma 4.8/Theorem 4.4 |
| #09 Representative Generation — finite-query impossibility | `GenLimit.RepresentativeGeneration.Published.lemma_4_9` | No universal finite membership-query algorithm in the documented semantic finite-dialogue model |
| #15 Partial Enumeration | `GenLimit.KleinbergWei.PartialEnumeration.lemma_2_5_concrete_algorithmOne`, `WarmupPriority.lemma_3_2_eventual_validity`, `WarmupPriority.sourceLatestReturnBadChargeFragment`, `GrowingPodRatioCertificate.alpha_half`, `FullTopology.theorem_4_9_fullText` | Concrete Algorithm 1 and warm-up priority execution, conditional rank-level latest-return charging with source diagnostics, corrected pod limit accounting, and causal full-text identification/exact-text separation |
| #17 Infinite Contamination | `GenLimit.InfiniteContamination.theorem_6_11_characterization_enumerated`, `theorem_6_14_characterization_enumerated`, `theorem_6_15_algorithmEight`, `corollary_6_16`, `theorem_6_18_finiteContamination_transfer`, `theorem_7_8_algorithmNine` | Vanishing/constant-noise set density, Algorithm 8 element density, finite-contamination transfer, and bounded-displacement Algorithm 9; Theorem 6.14's unsupported `c = 1` endpoint is not claimed |
| #18 Safe Language Generation | `GenLimit.SafeGeneration.Results.theorem_3_1`, `theorem_5_1`, `theorem_6_1`, `theorem_6_2`, `theorem_6_3` | Qualified semantic main-result surface: deterministic/fixed-run repairs for Theorems 3.1 and 5.1, a full promise-problem Theorem 6.1 over pairs of total Boolean program codes, repaired oracle impossibility for 6.2, and full semantic 6.3; the printed Corollary 6.1 remains open |
| #21 Generation in Metric Spaces | Start with [`Results/Overview.lean`](GenLimit/Paper21_GenerationInMetricSpaces/Results/Overview.lean); read `Definitions`, `UniformSufficiency`, `UniformNecessity`, and `NonuniformCharacterization` for the v2 characterizations; `FiniteUnion`, `DoublingGeneration`, and `BiLipschitzTransfer` for the revised separation and invariance results. See the [PaperMap](PaperMaps/Paper21_GenerationInMetricSpaces.md) for example coverage. |
| #22 Language Generation with Replay | `GenLimit.Replay.Results.theorem_4_1`, `theorem_5_1`, `theorem_6_1`, `theorem_6_6`, `theorem_7_1`, `theorem_7_3` | Theorem 6.1 gives replay correctness on a countable domain and finite-query execution on its encoding by `ℕ`. Theorem 7.1 gives the proper membership-query lower bound. |
| #23 Banach Density | `GenLimit.KleinbergWei.Banach.claim_3_6`, `claim_4_11`, `claim_4_18_change_index_card_bound`, `claim_4_20_adjacent_pair_lca` | One-dimensional density, shared topology, finite ranks, and finite-tree LCA results |
| #26 Identification with Computational Trace | `GenLimit.ComputationalTrace.Results.theorem_3_1`, `theorem_4_1`, `theorem_4_3`, `theorem_4_5` | Perfect TM traces and sharp robustness thresholds for finite automata, pushdown automata, and Turing machines |
| #27 Feedback Queries and Mistakes — mistake feedback | `GenLimit.FeedbackQueries.Results.theorem_3_1`, `theorem_3_2` | Countable-inner-cover characterization for element-valued mistake feedback and equivalence with the source's set-valued model |
| #27 Feedback Queries and Mistakes — query feedback | `GenLimit.FeedbackQueries.Results.theorem_3_3`, `theorem_3_4` | Explicit three-point-block separation between source-timed element and set generation; source-timed set generation with one membership query per round iff the class has a countable inner cover |
| #27 Feedback Queries and Mistakes — consequences | `GenLimit.FeedbackQueries.Results.corollary_3_6`, `corollary_3_7`, `corollary_3_8` | Countable-union closure, generation with zero positive examples, and the countable-inner-cover characterization under eventually correct feedback |
| #27 Feedback Queries and Mistakes — no feedback | `GenLimit.FeedbackQueries.Results.theorem_3_9` | Equivalence of set and element generation without feedback. Finite witnesses prove the reverse implication. |
| #27 Feedback Queries and Mistakes — inner-cover boundary | `GenLimit.FeedbackQueries.Results.theorem_3_10` | A finite inner cover suffices for generation without feedback. A countable inner cover is necessary. Three examples distinguish the cover conditions (Appendix A.9–A.13). |
| #28 Contrastive Generation — identification | `GenLimit.ContrastiveGeneration.theorem_4_7` | Text identification plus pairwise overlap characterizes contrastive identification |
| #28 Contrastive Generation — closure dimension | `GenLimit.ContrastiveGeneration.Results.theorem_5_4` | The exact `d + 1` threshold and qualitative finite-dimension characterization |
| #28 Contrastive Generation — non-uniform generation | `GenLimit.ContrastiveGeneration.theorem_5_5` | Characterization by an increasing cover with finite contrastive closure dimension |
| #28 Contrastive Generation — hierarchy | `GenLimit.ContrastiveGeneration.Results.theorem_5_13`, `theorem_5_14` | Strict inclusions and the incomparability of contrastive generation and text identification |
| #28 Contrastive Generation — robust identification | `GenLimit.ContrastiveGeneration.absenceCountIdentifier_finitely_identifies`, `theorem_6_6`, `theorem_6_8` | The named absence-count identifier handles every finite corruption budget; corrupted text and contrastive identification are incomparable |
| #28 Contrastive Generation — defect identity | `GenLimit.ContrastiveGeneration.Results.proposition_6_3` | The defect number equals the infimum of wrong-cut violations, and zero defect characterizes non-eliminability |
| #29 Mistake-Bounded Generation — weighted algorithms | `GenLimit.MistakeBounded.Results.theorem_4_1`, `theorem_5_1`, `theorem_6_1` | Corrected semantic/classical Algorithm 1 bounds for countable and finite classes and the polynomial-prior `O(log i)` instantiation |
| #29 Mistake-Bounded Generation — joint bound and diagnostic | `GenLimit.MistakeBounded.Results.lemma_6_2`, `lemma_6_3`, `theorem_5_1_order_diagnostic`, `theorem_6_4_proof_diagnostic` | Full Modified-Greedy total/last-mistake bounds, the generator-first off-by-one obstruction, and the fixed-base/Big-O diagnostic; printed Theorem 6.4 is not claimed |
| #30 Time-Sensitive Generation — impossibility/positive cores | `GenLimit.TimeSensitive.Results.theorems_1_2_pathwise_counting_core`, `lemma_2_density_endgame`, `appendix_D_rate_core` | Deterministic finite-prefix, density-transfer, and feasible-profile/rate components used by Theorems 1–3; the randomized and almost-sure headline conclusions remain open |
| #30 Time-Sensitive Generation — timely upper density | `GenLimit.TimeSensitive.Results.theorem_4` | Repaired queue-totalized causal GCG with stage termination, eventual consistency on every exact presentation, cofinal checkpoints, and worst-case instance-level `= 1/2`; a concrete logarithmic-catch-up adaptive exact presentation realizes the upper endpoint |
| #31 Bounded Memory — set generation | `GenLimit.BoundedMemory.theorem_1_1`, `theorem_3_1`, `theorem_3_2` | Memoryless generation under finitely repeating presentations, the arbitrary-repetition singleton-core characterization, and element/index output separations |
| #31 Bounded Memory — density | `GenLimit.BoundedMemory.Results.theorem_4_1`, `theorem_4_2`, `theorem_4_10` | Exact memoryless and window minimax values and the lower-density obstruction for any fixed enumeration of the alphabet |
| #31 Bounded Memory — adaptive buffer | `GenLimit.BoundedMemory.Results.theorem_4_15`, `GenLimit.BoundedMemory.fixedOrder_buffer_comparison` | Piecewise lower bound and comparison with an empty buffer |
| #31 Bounded Memory — incremental results | `GenLimit.BoundedMemory.proposition_5_1`, `theorem_5_2`, `theorem_A_1`, `incremental_element_generation` | Three-state exact-identification obstruction, finite-family approximate identification, index-generation obstruction, and incremental element generation |
| #31 Bounded Memory — Appendix coding | `GenLimit.BoundedMemory.lemma_A_3`, `incremental_coding_compilation` | The repaired source-facing disjoint-cell wrapper and the semantic full-history coding compiler |
| #32 Infinitely Many Hallucinations — main results | [Overview](GenLimit/Paper32_InfinitelyManyHallucinations/Results/Overview.lean) | Precision and recall characterizations, sharp single-step bounds, independent generators for 4.3 and 4.8, Algorithm 7 for 4.9 and appendix perfect-tail bounds |
| #32 Infinitely Many Hallucinations — source diagnostics | [Pod counterexamples](GenLimit/Paper32_InfinitelyManyHallucinations/PodCounterexample.lean) · [Raw validity](GenLimit/Paper32_InfinitelyManyHallucinations/RawValidity.lean) | On a full input Algorithms 2 and 6 have lower recall zero. Reusing an invalid raw output can preserve perfect tail precision in Proposition 3.3. |
| #39 Dense Generation — v2 Theorem 3.15 | `GenLimit.DenseGeneration.Results.theorem_3_15` | Patient-scope lower density at least `1 / 2` for every exactly presented target |
| #39 Dense Generation — deterministic optimality | `GenLimit.DenseGeneration.Results.theorem_3_15_optimality` | Every deterministic history-based generator has an adaptive bijective presentation forcing density at most `1 / 2` |
| #39 Dense Generation — q outputs | `GenLimit.PatientMachine.Batch.remark_3_16` | Density at least `q/(q+1)` for the q smallest fresh focus elements each round |
| #39 Dense Generation — accuracy | `GenLimit.PatientMachine.accurate_times_infinite` | The existing patient-scope focus equals the target language infinitely often |
| #39 Dense Generation — KM recap | `GenLimit.DenseGeneration.Recap.fact_3_8`, `Recap.Example39.lowerDensity_eq_zero` | Exact recap validity, the numbered zero-density example and a counterexample for every predetermined monotone unbounded schedule in `Recap.Schedule.zero_density_of_schedule` |
| #39 Dense Generation — joint conclusion | `GenLimit.PatientMachine.patientScope_generation_and_lowerDensity` | Eventual validity, freshness, output novelty, and the same density bound |
| #0 → #01 bridge — separation | `GenLimit.GoldKMSeparation.generation_without_identification` | One explicit uniformly decidable family is #01-generatable but not #0-identifiable from arbitrary positive text |
| #0 → #39 bridge — separation | `GenLimit.GoldDenseSeparation.dense_generation_without_identification` | The same family has patient-scope novelty and density at least `1 / 2`, while remaining nonidentifiable from text |
| #39 Dense Generation — partial-enumeration counterexample | `GenLimit.PartialEnumeration.Counterexample.example_B_1` | ArXiv v2 Example B.1: specified increasing enumeration, odd outputs, failure of validity, and zero density |
| #39 Dense Generation — v2 Lemma B.2 | `GenLimit.PartialEnumeration.lemma_B_2_generation` | Eventual target validity and novelty when an infinite `E ⊆ K` is presented |
| #39 Dense Generation — v2 Theorem B.3 | `GenLimit.DenseGeneration.Results.theorem_B_3` | Generator density at least one half of the relative lower density of `E` in `K` |

Gold's 17 scoped results cover semantic identification, learning times, effective informants, restricted texts, and four types of program names. The Appendix I diagonal arguments produce counterexamples of the claimed computability classes. Exact positive texts have no pauses. Nameability is explicit for superfinite classes, and the library includes a counterexample to dropping that convention. Lean refutes the direction printed in the corollary on p. 464 and proves the reverse obstruction. [Gold result map](PaperMaps/Paper00_LanguageIdentification.md)

All three original #01 Language Generation paths eventually output target
elements that are fresh relative to the observed adversary sample. The
semantic and finite-set proofs compare whole infinite languages and are
noncomputable; the NeurIPS finite-query development realizes its tests through
the Boolean membership oracle. Its transport module encodes an arbitrary
universe along a supplied equivalence `α ≃ ℕ`, runs the same finite-query
machine, and decodes the result; a separate `[Countable α]` wrapper chooses
that equivalence classically and is not itself an executable coding claim. The
earlier arXiv-v1 variant is retained only in immutable historical audit
evidence, not in the active library.

The #01 finite-family development also formalizes NeurIPS Theorem 2.2. It
reuses the same Boolean family-membership oracle, restricts it to a finite set
of indices, filters those indices for consistency with one fixed sample, and
enumerates the common accepted points outside that sample in increasing
order. A Core finite-class closure bound supplies the family-uniform sample
threshold and proves termination; the output sequence is injective. The
explicit-equivalence transport preserves this relative-to-oracle algorithm,
while the abstract countable wrapper again chooses its coding classically.

The #01 prompted development formalizes NeurIPS Theorem 7.1 and Appendix
(A.1)–(A.2). It searches the whole selected finite prefix for the least fresh
string extending the current prompt. Source robustness requires arbitrarily
long continuations in every candidate language and proves search termination.
The convergence threshold is uniform over robust prompt sequences. Explicit
universe transport keeps queries inside the supplied string universe, and a
classical countable-alphabet wrapper is available. The empty-prompt corollary
recovers the unprompted guarantee. This extension has no inherited human-audit
certification.

The #02 Learning Theory path uses a generic countable example type. It includes
the ordinary and prompted closure characterizations, quantitative uniform
sample-complexity bounds, hierarchy separations, finite-cover results, and the
valid Appendix C theorems, including the explicit EUC-without-uniform
strictness witness. Its Theorem 4.1 declarations intentionally stop at
the VC/Littlestone combinatorial layer: no probability space, PAC learner,
online algorithm, regret bound, or computational-efficiency theorem is
claimed. Lean also refutes the paper's stronger arbitrary-stream EUC prose
equivalence without weakening Theorems C.2 or C.4.

Paper-specific repeated proof machinery stays in a paper-local `Common`
layer; neutral enumeration/progress and finite-race machinery shared with #06
lives in `GenLimit.Support`. The cofinite Appendix A/C witness has one
canonical definition. Explicit bridge
modules connect the original `Nat` API, generic classes, indexed families,
Gold, Angluin, and KM without adding those dependencies to the native #02
umbrella. Angluin's original theorem concerns an indexed, hence countable,
family. Lean proves P02's corrected countable Theorem 2.3 and refutes its
printed arbitrary-class extension with an uncountable UUS selector antichain.

The #03 Hallucination and Mode Collapse path formalizes all thirteen Section
3 main results in their documented oracle/operational models. It reuses #0A
for semantic and effective positive-data identification, #0 for informant
interfaces, and #01 for the KM generation engine. Statistical IID rates,
certified sampling/support procedures, and ordinary computation under explicit
effective hypotheses are included. The online results retain pointwise MOP;
separate effective reductions require uniform MOP. A literal randomized TM
compiler and unrestricted finite-target sampling are outside this scope. The
#03-to-#04 bridge records the theorem-level relationship between their
different breadth interfaces without coupling the native paper modules.  The
#03-to-#08 bridge records the library-derived implication from exact fresh
breadth to hallucination detection and the converse under #03's membership
oracle.

The #04 Exploring Facets path formalizes overview Theorems 1--5,
detailed Theorems 6--7, Propositions 6.1--6.3 and 7.1, Claim 5.2, and the
two numbered examples. Source-facing generation definitions remain local,
while explicit equivalence theorems relate them to the shared P02/Core
predicates. The paper's recalled Theorem 8 is exactly the canonical
`GenLimit.Angluin.theoremOne` and is not duplicated in the P04 namespace. The
P02-to-P04 bridge records that P04 Theorem 1 also follows from P02 Corollary
3.6. Overview Theorem 2 delegates to the stronger size-two detailed Theorem
7. Its completion-driven diagonal avoids the printed proof's unsupported
infinite-distinct-query inference by using the contradictory universal
guarantee to obtain finite execution on each temporary infinite completion.
The paper-facing generation theorems uniformly expose Section 2's standing
infinite-language assumption through `UUS` (or directly for the concrete
two-language lower bound), while the imported Angluin identification theorem
does not acquire that assumption.
P04 adds neutral presentation helpers to `GenLimit.Support` but makes no
change to Core.

The #05 development covers countable-universe breadth characterizations, trained PMF sampling, and the IID statistical rates in Theorems 5.2–5.3. Equation (2) allows finite hallucinations, so weak Angluin characterizes stable exhaustive generation. Literal freshness contradicts raw stabilization in the exact and infinite-coverage claims. The corrected sample-allowing results include a version-space-intersection sampler that freezes after d+1 distinct observations.

The Paper10 Union-Closedness path formalizes Theorems 3.1, 3.2, 3.3, 4.1,
4.3, and 4.4, together with deterministic Proposition A.1. Its numbered
union lower bounds use the source convention of duplicate-free enumerations;
the Paper10 presentation bridge yields the stronger lower bounds under the
library's arbitrary exact-presentation convention when needed.
Theorem 3.2's "without requiring any elements from the adversary" clauses are
represented by injective autonomous schedules `-1, -2, ...` and `1, 2, ...`;
Paper10-local adapters derive the standard history-based generation claims.
Paper10 reuses #02's EUC results and its countable-generation theorem for
detailed Theorem 4.4, while the Theorem 4.3 schedules, signed-integer witnesses,
and the alternating recursion are paper-local. Proposition A.2 covers both random
tapes and PMF-valued outputs. Appendix A.2 constructs the columns and proves
exact membership of the limit presentation for Remark A.3.

The #12 Noise, Loss, and Feedback path formalizes all nineteen registered
claim groups, including summary Theorems 1.1--1.8 and the detailed noisy,
lossy, no-sample, repetition, and feedback results. Theorem 1.1 and the fixed
Theorem 1.7 separation reuse Paper10's concurrent witness through explicit
P12 wrappers. `GenLimit.NoiseLossFeedback.Results` provides a complete stable
facade for all eight summary theorems. Algorithm 4 is exposed in Definition
6.1's literal interface: the generator issues one membership query on every
round, and a proved causal adapter masks dummy-query answers while preserving
every output. Its injective, distinct-value noise convention is represented
by `GenLimit.Core.FiniteContamination` and related there to the occurrence
convention used by #06 and #28. The formalization is semantic; it does not
claim effective representations of arbitrary language classes, machine
execution, query complexity, or runtime bounds. The paper-to-Lean registry
records the source-proof repairs and the absence of human correspondence
review. See the
[detailed P12 map](PaperMaps/Paper12_NoiseLossAndFeedback.md) for all nineteen
claim groups and their exact interface qualifications.

The #13 Pareto-optimal Non-uniform Generation path formalizes Procedure 1,
finite-prefix Pareto optimality, arbitrary-scheduler Theorem 4, and exact
Theorem 5 at an injective distinct-history semantic boundary. Its totalized
Procedure 2 repairs the source's empty first-candidate case and yields concrete
noisy Theorems 6 and 8. Lean also records the zero-score Claim 3.2 obstruction
and the corrected Proposition 3.4 proof step. For finite partitions and positive
tolerance, Theorem 7 gives a representative generator and Theorem 9 shows
that its canonical time vector is realizable and Pareto optimal when the
complexity sublevels are finite. See `Results.Overview` and the detailed
paper map for the exact boundary.

The #14 List Language Identification path formalizes the behavioral
fixed-width list model, the recursive `k`-Angluin predicate, Algorithm 1 and
its stabilization argument, the full deterministic upper and lower bounds,
and the stratification characterization.  The lower bound uses a reusable
generic locking diagonal plus an induction on list width rather than encoding
the paper's Algorithm 2 as an executable state machine.  Statistical Theorem
3, probabilistic list identification, and the rate results in Sections 8--10
remain open.  See `GenLimit.ListIdentification.Results` and the detailed paper
map for the source-facing boundary.

The #06 Noisy Examples path formalizes occurrence-count noise, noisy presentations,
noisy closure witnesses, uniform and non-uniform characterizations,
robustification, and the Appendix C/D variants. It exposes nonempty or
infinite ambient-universe assumptions needed to repair degenerate printed
statements. The numerical dimension `NC_n` determines the exact least positive
threshold `NC_n + 1` at every finite level of a uniformly generatable class.
The quantitative module checks the asymptotic bounds, zero cases and the
strict component estimate in Lemma 3.8. Its shared
generation, closure, and cover vocabulary comes from neutral `GenLimit.Core`
modules. Stable #06-specific semantics are collected in the lightweight
paper-local `Definitions` module; its occurrence-count noise and presentation
names abbreviate `GenLimit.Core.FiniteContamination`, while
enumeration/progress and finite-race proof infrastructure shared with #02
lives in `GenLimit.Support`. The paper path does not import substantive #02
theorems.

The #08 Hallucination Detection path formalizes finite adaptive candidate-set query trees,
positive-only hallucination detection, its equivalence with semantic
identification, the finite-tell-tale characterization, and complete labeled
negative-example detection. Lean corrects the source's false inference after
Example 1: the multiples family has singleton tell-tales and is detectable.
Its native modules depend on the #0A development (whose declarations remain
under `GenLimit.Angluin`) but
not on substantive #02 results. Theorem A.2 is physically isolated in
`GenLimit.Bridges.Paper02ToPaper08`, the one location where #02 Corollary 3.6
is used. The consistency cache adds 2t−1 coordinates in round t. The
[P03-to-P08 bridge](GenLimit/Bridges/Paper03ToPaper08IID.lean) characterizes
almost-sure detection over all full-support iid laws by finite tell-tales.

The #09 Representative Language Generation path formalizes the group-closure
and nondecreasing-cover characterizations, finite-partition consequences,
uniform separation, and the finite-query impossibility. Its randomized
generators return mathematical discrete distributions and may use classical
choice; no efficient sampler or computable probability representation is
claimed. Lean kernel-checks direct counterexamples to the printed
finite-support Lemma 4.8 and Theorem 4.4, then proves separately named repairs
using finite exact-profile support. Those repairs are not counted as
coverage of the printed claims. Corollary 3.6 admits a separation on a prescribed countable domain
exactly when that domain is infinite. P09 otherwise keeps its
probability and group semantics paper-local, reusing Core's version space,
closure, and ordinary generation vocabulary; its separation witness imports
the #02 cofinite example explicitly.

The #27 Feedback Queries and Mistakes path formalizes the semantic/classical
statements of Theorems 3.1--3.4 and Corollaries 3.6--3.8: the countable-inner-
cover characterizations, the element/set mistake-feedback equivalence, the
literal three-point-block query separation, countable-union closure,
zero-example generation, and robustness to eventually correct feedback. For
no-feedback Theorem 3.9, Lean proves both directions. Finite witnesses give
the element-to-set conversion. A fresh successful generator with no self-locking
prefix on one presentation gives a counterexample to Appendix Lemma A.8.
Theorem 3.10 includes Appendix A.9 through A.13. The path reuses Core's
ordered text and set-generation APIs, P02's finite-cone and countable-class
results, and neutral Support enumeration and locking infrastructure while
keeping feedback state machines and scheduling paper-local. Machine-level
complexity claims remain open.

The #28 Contrastive Generation path formalizes pairwise contrastive geometry, semantic
identification, uniform and target-dependent closure characterizations, core
conditions, explicit hierarchy witnesses, finite-occurrence corruption, and
the exact defect infimum. Its native modules use generic Core vocabulary and
the #0A semantic-necessity theorem, but import neither #02 nor
#08. The ordinary identification-to-fresh-generation lemma
is paper-independent and lives in `GenLimit.Core.IdentificationGeneration`.
The audit-identified Theorem 6.6 interface gap is resolved by
`absenceCountIdentifier_finitely_identifies`, which exposes the named
budget-independent witness without adding assumptions or oracle access.
Nevertheless, its minimizer is chosen classically: no fixed-enumeration
tie-break, computability, runtime, or oracle-free implementation theorem is
claimed. The full clean strict diamond, unordered-edge learner transport,
general infinite-defect robustness principle, corrupted generation, and
probabilistic extensions remain outside the formalized boundary.

The #29 Mistake-Bounded Language Generation path formalizes the concrete
semantic weighted generator for Theorems 4.1 and 5.1, the polynomial-prior
Theorem 6.1 instantiation, and the complete Modified-Greedy Lemmas 6.2--6.3.
Lean makes three source qualifications explicit: Theorem 4.1 requires a
positive target prior, Theorem 5.1 requires a `d+1` shift under the paper's
generator-first order, and Theorem 6.1 uses an inequality rather than the
source proof's invalid floor-log equality. The printed Theorem 6.4 remains
open because its fixed-base construction does not defeat a class-dependent
Big-O constant; a kernel-checked arithmetic diagnostic records the issue.
Lemma 5.3, the Learning-from-Demonstrations interface and Appendix B reward
results, and noisy Lemmas 7.1--7.2 remain open. The development is classical
and semantic and makes no extracted implementation or runtime claim.

The #30 Time-Sensitive Language Generation path formalizes deadline and
instance-level timely-density definitions, two concrete measure-zero chains,
the deterministic counting and density-transfer cores used by the
impossibility and positive arguments, and the finite/asymptotic endgame of the
upper-density construction. A queue-totalized repair of Algorithm 2 now has
a concrete causal run, proves every stage terminates, and derives eventual
consistency and the constructive `>= 1/2` guarantee. The reusable
Kleinberg--Wei turn-taking count and analytic `<= 1/2` endpoint are checked,
and a concrete online presentation with logarithmically sparse catch-up
rounds discharges that certificate and yields unconditional instance-level
equality. Theorems 1--3 still require a joint randomized-run semantics,
expectations, concentration, and almost-sure reasoning. P07's `Accurate`
selector contract is already imported through a thin bridge; see the P30
PaperMap for the complete claim boundary and the remaining potential reuse of
P09, P15/P17, and P39.

The #31 Bounded Memory path formalizes memoryless set generation, output-type
separations, ordered-density guarantees for memoryless and sliding-window
models, adaptive chosen buffers, last-guess identification, and the Appendix
index and element constructions. Its native modules import only neutral Core
and Mathlib modules. `GenLimit.Core.OrderedDensity` owns the paper-independent
Kleinberg--Wei density interface, while `GenLimit.Core.GenericGeneration`
supplies generic presentation vocabulary. The repaired `lemma_A_3` only
packages four already-proved coding-cell properties into the source-facing
existential statement.

Several headline results remain specialized to `ℕ`. The density equalities
are for Lean's target-order-robust game rather than literally the paper's one
fixed ambient order; `MemorylessSetGenerator` does not intrinsically require
every off-target output to be infinite; and `theorem_5_2` concludes through an
equal-range relabeling rather than transporting a learner back to the raw
indexing. The incremental element model intentionally stores full history in
an unbounded natural output. No generic transport, bounded-bit memory,
computability, oracle, runtime, rate, or randomness claim follows.

The #32 Infinitely Many Hallucinations path introduces the paper's
finite-set exhaustion, membership precision, tail precision, and relaxed
novelty interfaces over the normalized universe `ℕ`. It reuses the shared
ordered-density API for coverage recall and the P15 fixed-pod endgame instead
of duplicating them. A concrete history-sensitive sparse-exploration
generator proves Theorem 4.3 while preserving an arbitrary adversarial batch
bound. Theorem 2.1's repaired bounded-precision supremum, Lemma 2.2's
exhaustion-recall supremum, Proposition 2.4, Proposition 3.3, Lemma 4.7,
and the exploration-schedule existence lemma are complete. Appendix Theorem E.1
combines the copying guarantee with its sharp worst-case recall bound for constant batch caps.
Appendix Lemma D.1 proves that tail precision one implies
membership precision one under Section 2.2's standing infinite-guess assumption.

The dynamic `k`-batched pod construction and upper bound and the final
algorithm instantiations for Theorems 4.8--4.9 remain open. The facade also
exposes both the source-context implication and a checked finite-output
boundary diagnostic; the latter does not refute the source lemma. No
executable, runtime, or query-complexity theorem is
claimed.

The #39 facade now follows arXiv:2608.01320v2, which restores the recursive
criticality used in the earlier supplied manuscript. Canonical names follow
Theorem 3.15 and Appendix B numbering. The two Overview density statements
have a Level 1 human audit reported by Peng Zhang on 7 November 2026;
construction and proof correspondence remain outside that review.

The #39 Dense Generation machine is also semantic and noncomputable because its
recursive criticality uses exact inclusion between infinite languages. Its
theorem proves the `1 / 2` achievability bound for arbitrary, possibly sparse,
targets. The separate universal deterministic upper bound, q-output guarantee
`q/(q+1)`, infinitely-often accuracy, and exact KM recap are now proved too.
The finite matching bounds, low-crossing partitions and fixed-block warm-up
are proved. Theorem 4.4 constructs a hard oblivious presentation for each
randomized strategy. All five block generators have pathwise validity. Theorems
5.2 and 5.3 prove both deterministic simultaneous-order lower bounds,
including one half for a single variable-width generator. Theorems 4.2 and 4.3 give the single-order randomized lower bounds,
including the sharp `1−1/e`. Theorem 5.9 reaches this same ratio in all given orders simultaneously. Remark 4.14 gives the sharp randomized batch rate `q(1−exp(−1/q))` for every positive integer `q`.

The arXiv v2 Appendix B path lets the stream present an infinite sublanguage `E ⊆ K`.
It runs the same patient-scope machine on a filtered finite-intersection
closure and proves density at least one half of the relative lower density of
`E` in `K`. The filter semantically discards finite intersections; deciding
that infinitude and reindexing the retained family are noncomputable from the
pointwise membership oracle in general.

## Library structure

```text
GenLimit.Core
├── GenLimit.Paper00_LanguageIdentification
├── GenLimit.Paper00A_PositiveDataInference
├── GenLimit.Paper01_LanguageGeneration
├── GenLimit.Paper02_LearningTheory
├── GenLimit.Paper03_HallucinationAndModeCollapse
├── GenLimit.Paper04_ExploringFacetsOfLanguageGeneration
├── GenLimit.Paper05_HallucinationsBreadthAndStability
├── GenLimit.Paper06_NoisyExamples
├── GenLimit.Paper07_DensityMeasuresForLanguageGeneration
├── GenLimit.Paper08_HallucinationDetection
├── GenLimit.Paper09_RepresentativeLanguageGeneration
├── GenLimit.Paper10_UnionClosednessOfLanguageGeneration
├── GenLimit.Paper12_NoiseLossAndFeedback
├── GenLimit.Paper15_PartialEnumeration
├── GenLimit.Paper17_InfiniteContamination
├── GenLimit.Paper18_SafeLanguageGeneration
├── GenLimit.Paper19_EffectOfNoise
├── GenLimit.Paper21_GenerationInMetricSpaces
├── GenLimit.Paper22_LanguageGenerationWithReplay
├── GenLimit.Paper23_BanachDensityTopologyAndGeometry
├── GenLimit.Paper26_IdentificationWithComputationalTrace
├── GenLimit.Paper27_FeedbackQueriesAndMistakes
├── GenLimit.Paper28_ContrastiveGeneration
├── GenLimit.Paper30_TimeSensitiveLanguageGeneration
├── GenLimit.Paper31_BoundedMemory
├── GenLimit.Paper32_InfinitelyManyHallucinations
├── GenLimit.Paper35_SpaceEfficientGeneration
├── GenLimit.Paper38_HallucinationRates
├── GenLimit.Paper39_DenseGeneration
└── GenLimit.Paper43_NoRegretLanguageGeneration

GenLimit.Bridges  (explicit cross-paper results)
```

- `GenLimit.Core` contains paper-independent definitions and stabilization
  lemmas, including the exact indexed-language `SubsetOracle` interface.
- `GenLimit.Paper00_LanguageIdentification` contains #0 semantic
  identification from text and informants.
- `GenLimit.Paper01_LanguageGeneration` contains the #01 semantic,
  countable-family and finite-family finite-query, main-results, and
  arbitrary-countable-universe transport developments.
- `GenLimit.Paper02_LearningTheory` contains #02 ordinary and prompted
  generation results and imports its `Results.Overview` public facade.
- `GenLimit.Paper03_HallucinationAndModeCollapse` contains the full #03
  Theorem 3.1 identification-rate dichotomy with a direct Baire-category
  no-rate proof. `Results.Additional` separately exposes the stronger
  exponential upper rate with a certified membership/tell-tale oracle
  procedure and documents its derivation. Theorem 3.2 proves
  matching exponential generation rates for infinite languages, with a certified
  terminating membership-only program and a randomized lower bound. Theorem 3.3
  adds the statistical breadth separation, certified exact-support sampling,
  and separate pointwise MOP and effective-computation interfaces. Theorem 3.4
  proves ordinary computable word-support membership for encoded token machines
  with every-tape local termination, using compactness, auxiliary paths, and
  a final EOS check; the outer process may run forever. Theorem 3.6 adds the
  statistical unambiguous-generation no-rate theorem, with corrected failure
  loss and a proof-only semantic classifier giving a stronger one-half
  limsup lower bound. Theorem 3.8 gives the approximate-breadth no-rate
  conclusion through a stability-locking prefix, a positive finite IID-prefix
  mass bound, and a finite tell-tale. Proposition 3.10 adds a certified
  last-critical subset-oracle identifier, its finite positive witnesses,
  exponential IID rates, and conditional ordinary computability without
  tell-tale enumeration access. Propositions 3.11--3.12 have certified
  membership-only exponential identification, with the latter proof repaired.
  Theorem 3.13 gives optimal exponential labeled identification: full marginal
  support and correct deterministic labels, a bounded membership-only learner,
  ordinary computation under computable membership, and a randomized
  fixed-distribution lower bound. Theorems 3.5, 3.7, and 3.9 now have full online
  PMF/MOP interfaces: fresh and repetition-allowing positive sampling in the
  infinite-language regime, fixed-index bounded identification reductions,
  and explicit oracle/ordinary computation boundaries. Separate effective
  biconditionals and impossibility corollaries require uniform MOP. All thirteen
  Section 3 main result cards are full in these documented models; the three
  appendix result cards remain open.
- `GenLimit.Paper04_ExploringFacetsOfLanguageGeneration` contains the
  completed #04 non-uniform, membership-query, exhaustive, breadth,
  identification, and feedback results.
- `GenLimit.Paper05_HallucinationsBreadthAndStability` contains #05 exact and
  approximate breadth, stable-approximate reuse, literal source-gap
  countertheorems, and explicitly corrected stability statements.
- `GenLimit.Paper06_NoisyExamples` contains #06 noisy-generation models,
  characterizations, robustification, examples, appendix results, and a
  source-numbered `Results.Overview` facade.
- `GenLimit.Paper07_DensityMeasuresForLanguageGeneration` contains the #07
  chronological index and element generators, unordered-sample minimax theorem,
  rank-two counterexamples, finite-rank forest, and conditional charging argument.
- `GenLimit.Paper00A_PositiveDataInference` contains #0A semantic
  identification and tell-tale theory, effective Theorems 1–5 and Corollaries
  1–3, and the request/guess machine used for conservative inference.
  Declarations remain under `GenLimit.Angluin`.
- `GenLimit.Paper08_HallucinationDetection` contains the native #08 detector,
  reduction, negative-example, Example 1, and appendix definitions/results;
  its complete `Results.Overview` facade imports the isolated P02-to-P08 bridge
  for Theorem A.2.
- `GenLimit.Paper09_RepresentativeLanguageGeneration` contains #09's
  distributional semantics, group-closure and non-uniform characterizations,
  finite-support diagnostics and repair, and finite-query impossibility.
- `GenLimit.Paper10_UnionClosednessOfLanguageGeneration` contains the
  duplicate-free presentation interface, signed-integer union witnesses,
  overview theorems, randomized lower bound, and concrete alternating columns.
- `GenLimit.Paper12_NoiseLossAndFeedback` contains #12 noisy and lossy
  generation, no-sample characterizations, finite-level separations,
  repetition equivalences, mandatory- and finite-feedback generation, and
  feedback identification.
- `GenLimit.Paper13_ParetoOptimalNonuniformGeneration` contains #13's
  Procedure-1 Pareto frontier, standard and noisy scheduler-driven generators,
  source diagnostics, corrected noisy Procedure 2, and exact-Pareto endgames.
- `GenLimit.Paper14_ListLanguageIdentification` contains #14's recursive
  `k`-Angluin condition, list-identification algorithm, behavioral-locking
  necessity proof, and deterministic characterization/stratification facade.
- `GenLimit.Paper15_PartialEnumeration` contains #15 finite-scope and concrete
  Algorithm 1 paths, the recursive warm-up priority run and Lemma 3.2,
  element/semi-index reductions, corrected growing-pod limit accounting, the
  causal full-text learner equivalences, explicit source diagnostics, and a
  qualified `Results.Overview` facade.
- `GenLimit.Paper17_InfiniteContamination` contains #17's contamination
  interfaces, proper/improper separations, priority algorithms, finite-noise
  and omission transfers, set- and element-density constructions through
  Theorem 6.18, and bounded-displacement Algorithm 9 / Theorem 7.8. The
  source's unsupported Theorem 6.14 endpoint `c = 1` remains explicit.
- `GenLimit.Paper18_SafeLanguageGeneration` contains #18's labeled safe
  generation model, the repaired identification reduction and impossibility
  results, the pair-of-program-codes difference-emptiness theorem and
  Corollary 6.1 diagnostic, and the complete infinite-cross-difference
  construction.
- `GenLimit.Paper19_EffectOfNoise` contains #19's fixed-level uniform and
  non-uniform noise characterizations, collapse of all positive finite noise
  levels to level one, the Algorithm 1 separation, and the uniform and
  non-uniform noise-dependent characterizations in Theorems 2.16--2.19.
- `GenLimit.Paper21_GenerationInMetricSpaces` follows arXiv v2: revised UUS
  and internal-cover closure semantics, both full characterizations, the
  real-line finite-union obstruction, doubling-space and bi-Lipschitz
  invariance, scale monotonicity, Lipschitz transfer, and discrete recovery.
  All nine main theorems, three corollaries, and Proposition D.1 are proved.
  Examples 4.5, 4.8, 4.9, 4.11, and B.3, Lemmas 2.1 and C.1–C.2, and
  the orthogonal covering estimate are complete. Implementation and oracle
  execution remain outside this semantic scope. All 20 theorem statements in
  `Results/Overview.lean` and their defining interfaces have a recorded
  [Level 1 human audit](AuditRecords/Human/README.md#21-on-generation-in-metric-spaces-arxiv-v2-level-1)
  at checkpoint `7bdc137`.
- `GenLimit.Paper22_LanguageGenerationWithReplay` contains #22's replay
  interfaces, uniform equivalence, non-uniform and limit separations, the
  executable persistent-cutoff Witness Protection machine, its finite query
  cache, and the proper-generation lower bounds. Its `Results.Overview`
  facade keeps the optional machine-computability strengthening for Theorem
  6.1 distinct from the open Algorithm 3 construction for Theorem 7.1.
- `GenLimit.Paper23_BanachDensityTopologyAndGeometry` contains #23 absolute
  one-dimensional density, shared finite topology/ranks, and finite-tree LCA
  results through Claims 4.11, 4.18, and 4.20, collected in a proved-claims
  `Results.Overview` facade.
- `GenLimit.Paper27_FeedbackQueriesAndMistakes` contains #27's source-facing
  mistake-feedback and one-query generation characterizations, the explicit
  three-point-block query separation, countable-union and zero-example
  consequences, eventually correct feedback characterizations, the no-feedback
  equivalence of Theorem 3.9, and the Appendix Lemma A.8 counterexample.
  It also contains the five appendix components of Theorem 3.10. Auxiliary feedback
  normalizations remain clearly separated.
- `GenLimit.Paper28_ContrastiveGeneration` contains #28 geometry,
  identification, closure, hierarchy, corruption, and defect developments,
  with their headline endpoints collected in `Results.Overview`.
- `GenLimit.Paper29_MistakeBoundedLanguageGeneration` contains #29's
  weighted finite/countable algorithms, polynomial-prior and Modified-Greedy
  bounds, closure bridge, and source diagnostics.
- `GenLimit.Paper30_TimeSensitiveLanguageGeneration` contains #30's deadline,
  timely-density, measure-zero-chain, density-transfer, feasible-profile, and
  repaired full Theorem 4 deterministic development, with a gap-preserving
  `Results.Overview` facade.
- `GenLimit.Paper31_BoundedMemory` contains #31 memoryless, density, window,
  buffer, incremental-identification, and appendix developments, together
  with a qualification-preserving `Results.Overview` facade.
- `GenLimit.Paper32_InfinitelyManyHallucinations` contains #32's precision,
  recall, tail precision, novelty, compressed pod chains and source-algorithm
  counterexamples. The public theorem statements are in `Results.Overview`.
- `GenLimit.Paper35_SpaceEfficientGeneration` contains #35's streaming
  learners for the languages of DFAs with at most `s` states: Theorems 3 and
  10, exponential-space identification, Lemma 12 in the integer form its proof
  gives, and Theorem 4, with the main statements in `Results.Overview`.
- `GenLimit.Paper38_HallucinationRates` contains definitions, Lemma 2.5, and
  Theorems 1.1–1.7 of arXiv:2607.23361v1. The seven explicit theorem statements
  in `Results.Overview` cover arbitrary countably infinite universes and fixed
  breadth orderings, including every rate/breadth endpoint and both independent
  impossibility bounds.
- `GenLimit.Paper39_DenseGeneration` contains the #39 abstract counting argument and the
  exact- and partial-enumeration patient-scope developments. Its
  `Results.Overview` states Theorem 3.15 achievability and optimality and
  Theorem B.3 with explicit theorem types; the umbrella also imports the
  q-output, accuracy, KM-recap, finite matching, randomized upper bound, block warm-up and low-crossing partition results, as well as
  the expected and multi-order density definitions. The development follows
  arXiv:2608.01320v2.
- `GenLimit.Bridges` contains explicit comparison theorems without making one
  paper development depend on the other.

The umbrella module [`GenLimit.lean`](GenLimit.lean) imports all layers.
The numbered paper umbrellas [`GenLimit/Paper00_LanguageIdentification.lean`](GenLimit/Paper00_LanguageIdentification.lean),
[`GenLimit/Paper01_LanguageGeneration.lean`](GenLimit/Paper01_LanguageGeneration.lean),
[`GenLimit/Paper02_LearningTheory.lean`](GenLimit/Paper02_LearningTheory.lean),
[`GenLimit/Paper03_HallucinationAndModeCollapse.lean`](GenLimit/Paper03_HallucinationAndModeCollapse.lean),
[`GenLimit/Paper04_ExploringFacetsOfLanguageGeneration.lean`](GenLimit/Paper04_ExploringFacetsOfLanguageGeneration.lean),
[`GenLimit/Paper05_HallucinationsBreadthAndStability.lean`](GenLimit/Paper05_HallucinationsBreadthAndStability.lean),
[`GenLimit/Paper06_NoisyExamples.lean`](GenLimit/Paper06_NoisyExamples.lean),
[`GenLimit/Paper07_DensityMeasuresForLanguageGeneration.lean`](GenLimit/Paper07_DensityMeasuresForLanguageGeneration.lean),
[`GenLimit/Paper00A_PositiveDataInference.lean`](GenLimit/Paper00A_PositiveDataInference.lean),
[`GenLimit/Paper08_HallucinationDetection.lean`](GenLimit/Paper08_HallucinationDetection.lean),
[`GenLimit/Paper09_RepresentativeLanguageGeneration.lean`](GenLimit/Paper09_RepresentativeLanguageGeneration.lean),
[`GenLimit/Paper10_UnionClosednessOfLanguageGeneration.lean`](GenLimit/Paper10_UnionClosednessOfLanguageGeneration.lean),
[`GenLimit/Paper12_NoiseLossAndFeedback.lean`](GenLimit/Paper12_NoiseLossAndFeedback.lean),
[`GenLimit/Paper13_ParetoOptimalNonuniformGeneration.lean`](GenLimit/Paper13_ParetoOptimalNonuniformGeneration.lean),
[`GenLimit/Paper14_ListLanguageIdentification.lean`](GenLimit/Paper14_ListLanguageIdentification.lean),
[`GenLimit/Paper15_PartialEnumeration.lean`](GenLimit/Paper15_PartialEnumeration.lean),
[`GenLimit/Paper17_InfiniteContamination.lean`](GenLimit/Paper17_InfiniteContamination.lean),
[`GenLimit/Paper18_SafeLanguageGeneration.lean`](GenLimit/Paper18_SafeLanguageGeneration.lean),
[`GenLimit/Paper19_EffectOfNoise.lean`](GenLimit/Paper19_EffectOfNoise.lean),
[`GenLimit/Paper21_GenerationInMetricSpaces.lean`](GenLimit/Paper21_GenerationInMetricSpaces.lean),
[`GenLimit/Paper22_LanguageGenerationWithReplay.lean`](GenLimit/Paper22_LanguageGenerationWithReplay.lean),
[`GenLimit/Paper23_BanachDensityTopologyAndGeometry.lean`](GenLimit/Paper23_BanachDensityTopologyAndGeometry.lean),
[`GenLimit/Paper26_IdentificationWithComputationalTrace.lean`](GenLimit/Paper26_IdentificationWithComputationalTrace.lean),
[`GenLimit/Paper27_FeedbackQueriesAndMistakes.lean`](GenLimit/Paper27_FeedbackQueriesAndMistakes.lean),
[`GenLimit/Paper28_ContrastiveGeneration.lean`](GenLimit/Paper28_ContrastiveGeneration.lean),
[`GenLimit/Paper29_MistakeBoundedLanguageGeneration.lean`](GenLimit/Paper29_MistakeBoundedLanguageGeneration.lean),
[`GenLimit/Paper30_TimeSensitiveLanguageGeneration.lean`](GenLimit/Paper30_TimeSensitiveLanguageGeneration.lean),
[`GenLimit/Paper31_BoundedMemory.lean`](GenLimit/Paper31_BoundedMemory.lean),
[`GenLimit/Paper32_InfinitelyManyHallucinations.lean`](GenLimit/Paper32_InfinitelyManyHallucinations.lean), and
[`GenLimit/Paper39_DenseGeneration.lean`](GenLimit/Paper39_DenseGeneration.lean) can be used
independently.

## Build

From this directory:

```bash
lake exe cache get
lake build
lake build Examples
../scripts/check_lean_audit.sh
```

The unified audit command first checks every Lean declaration linked from the
claim registry using the generated `RegistryAudit.lean`, then runs the
additional hand-maintained dependency regressions in `Audit.lean`. The latter
is a curated regression suite, not the exhaustive claim-linked inventory.

Individual developments can also be built separately:

```bash
lake build GenLimit.Paper00_LanguageIdentification
lake build GenLimit.Paper00_LanguageIdentification.Abstract
lake build GenLimit.Paper00_LanguageIdentification.Text
lake build GenLimit.Paper00_LanguageIdentification.Informant
lake build GenLimit.Paper01_LanguageGeneration
lake build GenLimit.Paper01_LanguageGeneration.Semantic
lake build GenLimit.Paper01_LanguageGeneration.FiniteQuery
lake build GenLimit.Paper01_LanguageGeneration.FiniteFamily
lake build GenLimit.Paper01_LanguageGeneration.SetInterface
lake build GenLimit.Paper01_LanguageGeneration.Transport
lake build GenLimit.Paper01_LanguageGeneration.Results.Overview
lake build GenLimit.Paper02_LearningTheory
lake build GenLimit.Paper03_HallucinationAndModeCollapse
lake build GenLimit.Paper04_ExploringFacetsOfLanguageGeneration
lake build GenLimit.Paper05_HallucinationsBreadthAndStability
lake build GenLimit.Paper06_NoisyExamples
lake build GenLimit.Paper07_DensityMeasuresForLanguageGeneration
lake build GenLimit.Paper00A_PositiveDataInference
lake build GenLimit.Paper08_HallucinationDetection
lake build GenLimit.Paper09_RepresentativeLanguageGeneration
lake build GenLimit.Paper10_UnionClosednessOfLanguageGeneration
lake build GenLimit.Paper12_NoiseLossAndFeedback
lake build GenLimit.Paper13_ParetoOptimalNonuniformGeneration
lake build GenLimit.Paper14_ListLanguageIdentification
lake build GenLimit.Paper15_PartialEnumeration
lake build GenLimit.Paper17_InfiniteContamination
lake build GenLimit.Paper18_SafeLanguageGeneration
lake build GenLimit.Paper19_EffectOfNoise
lake build GenLimit.Paper21_GenerationInMetricSpaces
lake build GenLimit.Paper22_LanguageGenerationWithReplay
lake build GenLimit.Paper23_BanachDensityTopologyAndGeometry
lake build GenLimit.Paper26_IdentificationWithComputationalTrace
lake build GenLimit.Paper27_FeedbackQueriesAndMistakes
lake build GenLimit.Paper28_ContrastiveGeneration
lake build GenLimit.Paper30_TimeSensitiveLanguageGeneration
lake build GenLimit.Paper31_BoundedMemory
lake build GenLimit.Paper32_InfinitelyManyHallucinations
lake build GenLimit.Paper35_SpaceEfficientGeneration
lake build GenLimit.Paper39_DenseGeneration
lake build GenLimit.Paper39_DenseGeneration.Partial
lake build GenLimit.Paper43_NoRegretLanguageGeneration
lake build GenLimit.Bridges
```

Opening this directory in VS Code with the Lean 4 extension provides
interactive theorem goals and diagnostics.

## Suggested reading order

| Goal | Start with |
|---|---|
| Shared model and exact presentations | [`GenLimit/Core/Basic.lean`](GenLimit/Core/Basic.lean) |
| Shared element- and set-valued generation in the limit | [`GenLimit/Core/GenericGeneration.lean`](GenLimit/Core/GenericGeneration.lean), then [`GenLimit/Core/SetGeneration.lean`](GenLimit/Core/SetGeneration.lean) |
| Shared finite-noise and corruption interfaces | [`GenLimit/Core/FiniteContamination.lean`](GenLimit/Core/FiniteContamination.lean) |
| Shared turn-taking announcements and finite pairing | [`GenLimit/Support/TurnTaking/Announcements.lean`](GenLimit/Support/TurnTaking/Announcements.lean), then [`GenLimit/Support/TurnTaking/Pairing.lean`](GenLimit/Support/TurnTaking/Pairing.lean) |
| Shared discrete logarithm asymptotics | [`GenLimit/Support/Asymptotics/NatLog.lean`](GenLimit/Support/Asymptotics/NatLog.lean) |
| Ordered text prefixes and generic identification | [`GenLimit/Core/Text.lean`](GenLimit/Core/Text.lean), then [`GenLimit/Core/Identification.lean`](GenLimit/Core/Identification.lean) |
| Generic identification-to-fresh-generation implication | [`GenLimit/Core/IdentificationGeneration.lean`](GenLimit/Core/IdentificationGeneration.lean) |
| Consistency stabilization | [`GenLimit/Core/TargetStability.lean`](GenLimit/Core/TargetStability.lean) |
| Indexed language family and membership oracle | [`GenLimit/Core/OracleFamily.lean`](GenLimit/Core/OracleFamily.lean) |
| #0 Language Identification — main results | Start with [`Results/Overview.lean`](GenLimit/Paper00_LanguageIdentification/Results/Overview.lean) |
| #0 Language Identification — learner and model | [`GenLimit/Paper00_LanguageIdentification/Text/Model.lean`](GenLimit/Paper00_LanguageIdentification/Text/Model.lean) |
| #0 Language Identification — Theorem 7.1 | [`GenLimit/Paper00_LanguageIdentification/Abstract/Model.lean`](GenLimit/Paper00_LanguageIdentification/Abstract/Model.lean), then [`GenLimit/Paper00_LanguageIdentification/Abstract/Enumeration.lean`](GenLimit/Paper00_LanguageIdentification/Abstract/Enumeration.lean) |
| #0 Language Identification — finite-text learning | [`GenLimit/Paper00_LanguageIdentification/Text/Finite.lean`](GenLimit/Paper00_LanguageIdentification/Text/Finite.lean) |
| #0 Language Identification — locking and superfinite obstruction | [`GenLimit/Paper00_LanguageIdentification/Text/Locking.lean`](GenLimit/Paper00_LanguageIdentification/Text/Locking.lean), then [`GenLimit/Paper00_LanguageIdentification/Text/Superfinite.lean`](GenLimit/Paper00_LanguageIdentification/Text/Superfinite.lean) |
| #0 Language Identification — complete informants | [`GenLimit/Paper00_LanguageIdentification/Informant/Model.lean`](GenLimit/Paper00_LanguageIdentification/Informant/Model.lean), then [`GenLimit/Paper00_LanguageIdentification/Informant/Enumeration.lean`](GenLimit/Paper00_LanguageIdentification/Informant/Enumeration.lean) |
| #01 Language Generation — semantic proof | [`GenLimit/Paper01_LanguageGeneration/Critical.lean`](GenLimit/Paper01_LanguageGeneration/Critical.lean), then [`GenLimit/Paper01_LanguageGeneration/Semantic.lean`](GenLimit/Paper01_LanguageGeneration/Semantic.lean) |
| #01 Language Generation — observed-set proof | [`GenLimit/Paper01_LanguageGeneration/SetInterface.lean`](GenLimit/Paper01_LanguageGeneration/SetInterface.lean) |
| #01 Language Generation — finite-query algorithm | [`GenLimit/Paper01_LanguageGeneration/FiniteQuery.lean`](GenLimit/Paper01_LanguageGeneration/FiniteQuery.lean), following the NeurIPS 2024 proceedings |
| #01 Language Generation — finite-family uniform algorithm | [`GenLimit/Paper01_LanguageGeneration/FiniteFamily.lean`](GenLimit/Paper01_LanguageGeneration/FiniteFamily.lean), for Theorem 2.2 |
| #01 Language Generation — arbitrary countable universe | [`GenLimit/Paper01_LanguageGeneration/Transport.lean`](GenLimit/Paper01_LanguageGeneration/Transport.lean), after the finite-query algorithm |
| #01 Language Generation — main numbered results | [`GenLimit/Paper01_LanguageGeneration/Results/Overview.lean`](GenLimit/Paper01_LanguageGeneration/Results/Overview.lean) |
| #01 Language Generation — additional universe wrappers | [`GenLimit/Paper01_LanguageGeneration/Results/Transport.lean`](GenLimit/Paper01_LanguageGeneration/Results/Transport.lean) |
| #02 Learning Theory | [`GenLimit/Paper02_LearningTheory/Definitions.lean`](GenLimit/Paper02_LearningTheory/Definitions.lean), then [`Closure.lean`](GenLimit/Paper02_LearningTheory/Closure.lean), [`NonuniformCharacterization.lean`](GenLimit/Paper02_LearningTheory/NonuniformCharacterization.lean), the main-results [`Results/Overview.lean`](GenLimit/Paper02_LearningTheory/Results/Overview.lean), and the umbrella [`GenLimit/Paper02_LearningTheory.lean`](GenLimit/Paper02_LearningTheory.lean) |
| Gold/Angluin/KM → #02 bridges | [`GenLimit/Bridges/BasicToGeneric.lean`](GenLimit/Bridges/BasicToGeneric.lean), [`IndexedFamilyToClass.lean`](GenLimit/Bridges/IndexedFamilyToClass.lean), [`AngluinToPaper02.lean`](GenLimit/Bridges/AngluinToPaper02.lean), [`GoldToPaper02.lean`](GenLimit/Bridges/GoldToPaper02.lean), [`Paper01ToPaper02.lean`](GenLimit/Bridges/Paper01ToPaper02.lean), and [`Paper02IdentificationDiagnostics.lean`](GenLimit/Bridges/Paper02IdentificationDiagnostics.lean) |
| #03 Hallucination and Mode Collapse | [`GenLimit/Paper03_HallucinationAndModeCollapse/Definitions.lean`](GenLimit/Paper03_HallucinationAndModeCollapse/Definitions.lean), then [`OnlineReductions.lean`](GenLimit/Paper03_HallucinationAndModeCollapse/OnlineReductions.lean), [`PositiveBreadth.lean`](GenLimit/Paper03_HallucinationAndModeCollapse/PositiveBreadth.lean), [`StatisticalModel.lean`](GenLimit/Paper03_HallucinationAndModeCollapse/StatisticalModel.lean), [`IdentificationLowerBound.lean`](GenLimit/Paper03_HallucinationAndModeCollapse/IdentificationLowerBound.lean), [`UniversalRates.lean`](GenLimit/Paper03_HallucinationAndModeCollapse/UniversalRates.lean), [`OracleIdentification.lean`](GenLimit/Paper03_HallucinationAndModeCollapse/OracleIdentification.lean), [`StatisticalNecessity.lean`](GenLimit/Paper03_HallucinationAndModeCollapse/StatisticalNecessity.lean), [`AngluinWitnessRates.lean`](GenLimit/Paper03_HallucinationAndModeCollapse/AngluinWitnessRates.lean), [`FiniteWitnessRates.lean`](GenLimit/Paper03_HallucinationAndModeCollapse/FiniteWitnessRates.lean), [`FiniteIdentification.lean`](GenLimit/Paper03_HallucinationAndModeCollapse/FiniteIdentification.lean), [`GenerationModel.lean`](GenLimit/Paper03_HallucinationAndModeCollapse/GenerationModel.lean), [`GenerationWitnessRates.lean`](GenLimit/Paper03_HallucinationAndModeCollapse/GenerationWitnessRates.lean), [`KMGenerationRates.lean`](GenLimit/Paper03_HallucinationAndModeCollapse/KMGenerationRates.lean), [`GenerationLowerBound.lean`](GenLimit/Paper03_HallucinationAndModeCollapse/GenerationLowerBound.lean), [`OracleGeneration.lean`](GenLimit/Paper03_HallucinationAndModeCollapse/OracleGeneration.lean), [`BreadthModel.lean`](GenLimit/Paper03_HallucinationAndModeCollapse/BreadthModel.lean), [`BreadthIdentification.lean`](GenLimit/Paper03_HallucinationAndModeCollapse/BreadthIdentification.lean), [`ExactSampler.lean`](GenLimit/Paper03_HallucinationAndModeCollapse/ExactSampler.lean), [`SupportMembership.lean`](GenLimit/Paper03_HallucinationAndModeCollapse/SupportMembership.lean), [`BreadthConstruction.lean`](GenLimit/Paper03_HallucinationAndModeCollapse/BreadthConstruction.lean), [`StatisticalBreadth.lean`](GenLimit/Paper03_HallucinationAndModeCollapse/StatisticalBreadth.lean), [`RandomizedSupport.lean`](GenLimit/Paper03_HallucinationAndModeCollapse/RandomizedSupport.lean), [`TokenGeneration.lean`](GenLimit/Paper03_HallucinationAndModeCollapse/TokenGeneration.lean), [`TokenMembership.lean`](GenLimit/Paper03_HallucinationAndModeCollapse/TokenMembership.lean), [`UnambiguousModel.lean`](GenLimit/Paper03_HallucinationAndModeCollapse/UnambiguousModel.lean), [`StatisticalUnambiguous.lean`](GenLimit/Paper03_HallucinationAndModeCollapse/StatisticalUnambiguous.lean), [`ApproximateBreadthModel.lean`](GenLimit/Paper03_HallucinationAndModeCollapse/ApproximateBreadthModel.lean), [`StatisticalApproximateBreadth.lean`](GenLimit/Paper03_HallucinationAndModeCollapse/StatisticalApproximateBreadth.lean), [`SubsetIdentification.lean`](GenLimit/Paper03_HallucinationAndModeCollapse/SubsetIdentification.lean), [`SubsetIdentificationRates.lean`](GenLimit/Paper03_HallucinationAndModeCollapse/SubsetIdentificationRates.lean), [`FiniteIdentificationComputation.lean`](GenLimit/Paper03_HallucinationAndModeCollapse/FiniteIdentificationComputation.lean), [`LabeledIdentificationModel.lean`](GenLimit/Paper03_HallucinationAndModeCollapse/LabeledIdentificationModel.lean), [`LabeledEnumeration.lean`](GenLimit/Paper03_HallucinationAndModeCollapse/LabeledEnumeration.lean), [`LabeledIdentificationRates.lean`](GenLimit/Paper03_HallucinationAndModeCollapse/LabeledIdentificationRates.lean), [`LabeledIdentificationLowerBound.lean`](GenLimit/Paper03_HallucinationAndModeCollapse/LabeledIdentificationLowerBound.lean), [`LabeledIdentification.lean`](GenLimit/Paper03_HallucinationAndModeCollapse/LabeledIdentification.lean), [`OnlineComputation.lean`](GenLimit/Paper03_HallucinationAndModeCollapse/OnlineComputation.lean), [`OnlineBreadthConstruction.lean`](GenLimit/Paper03_HallucinationAndModeCollapse/OnlineBreadthConstruction.lean), [`OnlineResults.lean`](GenLimit/Paper03_HallucinationAndModeCollapse/OnlineResults.lean), [`Results/Overview.lean`](GenLimit/Paper03_HallucinationAndModeCollapse/Results/Overview.lean), [`Results/Additional.lean`](GenLimit/Paper03_HallucinationAndModeCollapse/Results/Additional.lean), and the umbrella |
| #03 → #04 breadth relationship | [`GenLimit/Bridges/Paper03ToPaper04.lean`](GenLimit/Bridges/Paper03ToPaper04.lean) |
| #03 ↔ #08 fresh-breadth/detection relationship | [`GenLimit/Bridges/Paper03ToPaper08.lean`](GenLimit/Bridges/Paper03ToPaper08.lean) |
| #04 Exploring Facets | [`GenLimit/Paper04_ExploringFacetsOfLanguageGeneration/Definitions.lean`](GenLimit/Paper04_ExploringFacetsOfLanguageGeneration/Definitions.lean), then [`Results/Detailed.lean`](GenLimit/Paper04_ExploringFacetsOfLanguageGeneration/Results/Detailed.lean), [`Results/Overview.lean`](GenLimit/Paper04_ExploringFacetsOfLanguageGeneration/Results/Overview.lean), and the default umbrella; audit Theorem 7 through [`MembershipQueryLowerBoundStatement.lean`](GenLimit/Paper04_ExploringFacetsOfLanguageGeneration/MembershipQueryLowerBoundStatement.lean) and [`MembershipQueryGlobalDiagonal.lean`](GenLimit/Paper04_ExploringFacetsOfLanguageGeneration/MembershipQueryGlobalDiagonal.lean) |
| #02 → #04 relationship | [`GenLimit/Bridges/Paper02ToPaper04.lean`](GenLimit/Bridges/Paper02ToPaper04.lean) |
| #05 Breadth and Stability | [`GenLimit/Paper05_HallucinationsBreadthAndStability/Definitions.lean`](GenLimit/Paper05_HallucinationsBreadthAndStability/Definitions.lean), then [`ExactBreadth.lean`](GenLimit/Paper05_HallucinationsBreadthAndStability/ExactBreadth.lean), [`ApproximateBreadth.lean`](GenLimit/Paper05_HallucinationsBreadthAndStability/ApproximateBreadth.lean), [`StabilityGap.lean`](GenLimit/Paper05_HallucinationsBreadthAndStability/StabilityGap.lean), and [`Results/Overview.lean`](GenLimit/Paper05_HallucinationsBreadthAndStability/Results/Overview.lean) |
| #04 → #05 breadth relationship | [`GenLimit/Bridges/Paper04ToPaper05.lean`](GenLimit/Bridges/Paper04ToPaper05.lean) |
| #06 Noisy Examples | Start with [`Results/Overview.lean`](GenLimit/Paper06_NoisyExamples/Results/Overview.lean); then read [`Quantitative.lean`](GenLimit/Paper06_NoisyExamples/Quantitative.lean), [`Definitions.lean`](GenLimit/Paper06_NoisyExamples/Definitions.lean), [`UniformIndependent.lean`](GenLimit/Paper06_NoisyExamples/UniformIndependent.lean), [`NoisyClosure.lean`](GenLimit/Paper06_NoisyExamples/NoisyClosure.lean), [`Nonuniform.lean`](GenLimit/Paper06_NoisyExamples/Nonuniform.lean), and [`NoiselessRobustification.lean`](GenLimit/Paper06_NoisyExamples/NoiselessRobustification.lean) |
| #07 Density Measures | Start with the qualified [`Results/Overview.lean`](GenLimit/Paper07_DensityMeasuresForLanguageGeneration/Results/Overview.lean); then read [`StrictCritical.lean`](GenLimit/Paper07_DensityMeasuresForLanguageGeneration/StrictCritical.lean), [`Feasible.lean`](GenLimit/Paper07_DensityMeasuresForLanguageGeneration/Feasible.lean), and [`Topology.lean`](GenLimit/Paper07_DensityMeasuresForLanguageGeneration/Topology.lean), followed by [`Fallback.lean`](GenLimit/Paper07_DensityMeasuresForLanguageGeneration/Fallback.lean) and the [`InfiniteRank/`](GenLimit/Paper07_DensityMeasuresForLanguageGeneration/InfiniteRank/) accounting chain |
| #0A semantic characterization | [`GenLimit/Paper00A_PositiveDataInference/Semantic/Definitions.lean`](GenLimit/Paper00A_PositiveDataInference/Semantic/Definitions.lean), then [`Necessity.lean`](GenLimit/Paper00A_PositiveDataInference/Semantic/Necessity.lean) and [`Characterization.lean`](GenLimit/Paper00A_PositiveDataInference/Semantic/Characterization.lean) |
| #0A effective Theorem 1 and Corollaries 1--3 | Start with [`Results/Overview.lean`](GenLimit/Paper00A_PositiveDataInference/Results/Overview.lean); implementation is in [`Effective/Definitions.lean`](GenLimit/Paper00A_PositiveDataInference/Effective/Definitions.lean), [`Sufficiency.lean`](GenLimit/Paper00A_PositiveDataInference/Effective/Sufficiency.lean), [`Stabilization.lean`](GenLimit/Paper00A_PositiveDataInference/Effective/Stabilization.lean), [`Necessity.lean`](GenLimit/Paper00A_PositiveDataInference/Effective/Necessity.lean), and [`Corollaries.lean`](GenLimit/Paper00A_PositiveDataInference/Effective/Corollaries.lean) |
| #0A effective Theorems 2–5 | [Separating families and the descriptive learner](PaperMaps/Paper00A_PositiveDataInference.md#separating-families-and-the-descriptive-learner) |
| #08 Hallucination Detection | Start with [`Results/Overview.lean`](GenLimit/Paper08_HallucinationDetection/Results/Overview.lean); then read [`Definitions.lean`](GenLimit/Paper08_HallucinationDetection/Definitions.lean), [`Reductions.lean`](GenLimit/Paper08_HallucinationDetection/Reductions.lean), [`AngluinCondition.lean`](GenLimit/Paper08_HallucinationDetection/AngluinCondition.lean), and [`Appendix.lean`](GenLimit/Paper08_HallucinationDetection/Appendix.lean) |
| #02 → #08 Appendix A.2 bridge | [`GenLimit/Bridges/Paper02ToPaper08.lean`](GenLimit/Bridges/Paper02ToPaper08.lean) |
| #09 Representative Generation | [`GenLimit/Paper09_RepresentativeLanguageGeneration/Definitions.lean`](GenLimit/Paper09_RepresentativeLanguageGeneration/Definitions.lean), then [`GroupClosure.lean`](GenLimit/Paper09_RepresentativeLanguageGeneration/GroupClosure.lean), [`NonuniformCharacterization.lean`](GenLimit/Paper09_RepresentativeLanguageGeneration/NonuniformCharacterization.lean), [`TailCounterexample.lean`](GenLimit/Paper09_RepresentativeLanguageGeneration/TailCounterexample.lean), [`ExactProfileSupport.lean`](GenLimit/Paper09_RepresentativeLanguageGeneration/ExactProfileSupport.lean), and [`Results/Overview.lean`](GenLimit/Paper09_RepresentativeLanguageGeneration/Results/Overview.lean) |
| Paper10 Union-Closedness | [`Definitions.lean`](GenLimit/Paper10_UnionClosednessOfLanguageGeneration/Definitions.lean) and [`WithoutAdversaryInput.lean`](GenLimit/Paper10_UnionClosednessOfLanguageGeneration/WithoutAdversaryInput.lean), then [`Results/Detailed.lean`](GenLimit/Paper10_UnionClosednessOfLanguageGeneration/Results/Detailed.lean), [`Results/Overview.lean`](GenLimit/Paper10_UnionClosednessOfLanguageGeneration/Results/Overview.lean), and the umbrella [`GenLimit/Paper10_UnionClosednessOfLanguageGeneration.lean`](GenLimit/Paper10_UnionClosednessOfLanguageGeneration.lean) |
| #12 Noise, Loss, and Feedback | Start with [`Results/Overview.lean`](GenLimit/Paper12_NoiseLossAndFeedback/Results/Overview.lean); for feedback, read [`TotalFeedback.lean`](GenLimit/Paper12_NoiseLossAndFeedback/TotalFeedback.lean), [`InfiniteFeedback.lean`](GenLimit/Paper12_NoiseLossAndFeedback/InfiniteFeedback.lean), [`FiniteFeedback.lean`](GenLimit/Paper12_NoiseLossAndFeedback/FiniteFeedback.lean), and [`FeedbackIdentification.lean`](GenLimit/Paper12_NoiseLossAndFeedback/FeedbackIdentification.lean) |
| #13 Pareto-optimal Non-uniform Generation | Start with [`Results/Overview.lean`](GenLimit/Paper13_ParetoOptimalNonuniformGeneration/Results/Overview.lean); then read [`GlobalInvariant.lean`](GenLimit/Paper13_ParetoOptimalNonuniformGeneration/GlobalInvariant.lean), [`ArbitraryScheduler.lean`](GenLimit/Paper13_ParetoOptimalNonuniformGeneration/ArbitraryScheduler.lean), [`ExactPareto.lean`](GenLimit/Paper13_ParetoOptimalNonuniformGeneration/ExactPareto.lean), and [`NoisyProcedure.lean`](GenLimit/Paper13_ParetoOptimalNonuniformGeneration/NoisyProcedure.lean) |
| #14 List Language Identification | Start with [`Results/Overview.lean`](GenLimit/Paper14_ListLanguageIdentification/Results/Overview.lean); then read [`Psi.lean`](GenLimit/Paper14_ListLanguageIdentification/Psi.lean), [`Algorithm.lean`](GenLimit/Paper14_ListLanguageIdentification/Algorithm.lean), [`GeneralNecessity.lean`](GenLimit/Paper14_ListLanguageIdentification/GeneralNecessity.lean), and [`Stratification.lean`](GenLimit/Paper14_ListLanguageIdentification/Stratification.lean) |
| #15 Partial Enumeration | Start with the qualified [`Results/Overview.lean`](GenLimit/Paper15_PartialEnumeration/Results/Overview.lean); then read [`FiniteScope.lean`](GenLimit/Paper15_PartialEnumeration/FiniteScope.lean), [`AlgorithmOneRun.lean`](GenLimit/Paper15_PartialEnumeration/AlgorithmOneRun.lean), [`WarmupPriorityRun.lean`](GenLimit/Paper15_PartialEnumeration/WarmupPriorityRun.lean), [`PodLimit.lean`](GenLimit/Paper15_PartialEnumeration/PodLimit.lean), and [`FullTextIdentification.lean`](GenLimit/Paper15_PartialEnumeration/FullTextIdentification.lean) |
| #17 Infinite Contamination | Start with [`Results/Overview.lean`](GenLimit/Paper17_InfiniteContamination/Results/Overview.lean); then read [`AlgorithmSixSeven.lean`](GenLimit/Paper17_InfiniteContamination/AlgorithmSixSeven.lean), [`AlgorithmEight.lean`](GenLimit/Paper17_InfiniteContamination/AlgorithmEight.lean), [`ElementDensity.lean`](GenLimit/Paper17_InfiniteContamination/ElementDensity.lean), and [`AlgorithmNine.lean`](GenLimit/Paper17_InfiniteContamination/AlgorithmNine.lean) for the later density results |
| #18 Safe Language Generation | Start with the qualified [`Results/Overview.lean`](GenLimit/Paper18_SafeLanguageGeneration/Results/Overview.lean); read [`Definitions.lean`](GenLimit/Paper18_SafeLanguageGeneration/Definitions.lean) for the model, [`SafeIdentification.lean`](GenLimit/Paper18_SafeLanguageGeneration/SafeIdentification.lean) and [`IdentificationReduction.lean`](GenLimit/Paper18_SafeLanguageGeneration/IdentificationReduction.lean) for Theorems 3.1 and 5.1, [`MachineEncoding.lean`](GenLimit/Paper18_SafeLanguageGeneration/MachineEncoding.lean) and [`DiffEmpty.lean`](GenLimit/Paper18_SafeLanguageGeneration/DiffEmpty.lean) for Theorem 6.1, [`CorollarySixOneDiagnostic.lean`](GenLimit/Paper18_SafeLanguageGeneration/CorollarySixOneDiagnostic.lean) and [`Impossibility.lean`](GenLimit/Paper18_SafeLanguageGeneration/Impossibility.lean) for the remaining Section 6 negative results, then [`InfiniteDifference.lean`](GenLimit/Paper18_SafeLanguageGeneration/InfiniteDifference.lean) for Theorem 6.3 |
| #19 Effect of Noise | Start with [`Results/Overview.lean`](GenLimit/Paper19_EffectOfNoise/Results/Overview.lean); then read [`FixedLevel.lean`](GenLimit/Paper19_EffectOfNoise/FixedLevel.lean), [`SquareRoot.lean`](GenLimit/Paper19_EffectOfNoise/SquareRoot.lean), [`Nonuniform.lean`](GenLimit/Paper19_EffectOfNoise/Nonuniform.lean), and [`EquivTransport.lean`](GenLimit/Paper19_EffectOfNoise/EquivTransport.lean) for the canonical proofs and exact-universe separation |
| #21 Generation in Metric Spaces | Start with [`Results/Overview.lean`](GenLimit/Paper21_GenerationInMetricSpaces/Results/Overview.lean); read `Definitions`, `UniformSufficiency`, `UniformNecessity`, and `NonuniformCharacterization` for the v2 characterizations; `FiniteUnion`, `DoublingGeneration`, and `BiLipschitzTransfer` for the revised separation and invariance results. See the [PaperMap](PaperMaps/Paper21_GenerationInMetricSpaces.md) for example coverage. |
| #22 Language Generation with Replay | Start with the qualified [`Results/Overview.lean`](GenLimit/Paper22_LanguageGenerationWithReplay/Results/Overview.lean); read [`Uniform.lean`](GenLimit/Paper22_LanguageGenerationWithReplay/Uniform.lean) and [`NonuniformSeparation.lean`](GenLimit/Paper22_LanguageGenerationWithReplay/NonuniformSeparation.lean) for Theorems 4.1 and 5.1, [`WitnessProtection.lean`](GenLimit/Paper22_LanguageGenerationWithReplay/WitnessProtection.lean), [`CarriedCutoff.lean`](GenLimit/Paper22_LanguageGenerationWithReplay/CarriedCutoff.lean), [`FiniteQueryTrace.lean`](GenLimit/Paper22_LanguageGenerationWithReplay/FiniteQueryTrace.lean), and [`CountableTransport.lean`](GenLimit/Paper22_LanguageGenerationWithReplay/CountableTransport.lean) for Theorem 6.1, [`LimitSeparation.lean`](GenLimit/Paper22_LanguageGenerationWithReplay/LimitSeparation.lean) for Theorem 6.6, and the two `Proper*` modules for Theorems 7.1 and 7.3 |
| #23 Banach Density | Start with the proved-claims [`Results/Overview.lean`](GenLimit/Paper23_BanachDensityTopologyAndGeometry/Results/Overview.lean); then read [`WindowDensity.lean`](GenLimit/Paper23_BanachDensityTopologyAndGeometry/WindowDensity.lean), [`Topology.lean`](GenLimit/Paper23_BanachDensityTopologyAndGeometry/Topology.lean), [`FiniteRankSequence.lean`](GenLimit/Paper23_BanachDensityTopologyAndGeometry/FiniteRankSequence.lean), [`FiniteTreeLCA.lean`](GenLimit/Paper23_BanachDensityTopologyAndGeometry/FiniteTreeLCA.lean), and [`Nice.lean`](GenLimit/Paper23_BanachDensityTopologyAndGeometry/Nice.lean) |
| #26 Identification with Computational Trace | The [Overview](GenLimit/Paper26_IdentificationWithComputationalTrace/Results/Overview.lean) states the four main theorems. The [PaperMap](PaperMaps/Paper26_IdentificationWithComputationalTrace.md) explains the machine representations and proof choices. |
| #27 Feedback Queries and Mistakes | Start with [`Results/Overview.lean`](GenLimit/Paper27_FeedbackQueriesAndMistakes/Results/Overview.lean); for Theorem 3.9 read [`FiniteWitnessConversion.lean`](GenLimit/Paper27_FeedbackQueriesAndMistakes/FiniteWitnessConversion.lean) and the [Appendix Lemma A.8 counterexample](GenLimit/Paper27_FeedbackQueriesAndMistakes/NoFeedbackLockingGap.lean); for Theorem 3.10 read [`NoFeedbackInnerCovers.lean`](GenLimit/Paper27_FeedbackQueriesAndMistakes/NoFeedbackInnerCovers.lean); for the feedback results continue with [`Definitions.lean`](GenLimit/Paper27_FeedbackQueriesAndMistakes/Definitions.lean), [`ElementMistake.lean`](GenLimit/Paper27_FeedbackQueriesAndMistakes/ElementMistake.lean), [`SourceSetMistake.lean`](GenLimit/Paper27_FeedbackQueriesAndMistakes/SourceSetMistake.lean), [`SourceQuery.lean`](GenLimit/Paper27_FeedbackQueriesAndMistakes/SourceQuery.lean), [`SourceQuerySeparation.lean`](GenLimit/Paper27_FeedbackQueriesAndMistakes/SourceQuerySeparation.lean), [`CountableUnion.lean`](GenLimit/Paper27_FeedbackQueriesAndMistakes/CountableUnion.lean), [`ZeroExamples.lean`](GenLimit/Paper27_FeedbackQueriesAndMistakes/ZeroExamples.lean), and [`EventuallyCorrect.lean`](GenLimit/Paper27_FeedbackQueriesAndMistakes/EventuallyCorrect.lean) |
| #28 Contrastive Generation — overview | Start with [`Results/Overview.lean`](GenLimit/Paper28_ContrastiveGeneration/Results/Overview.lean) for the headline endpoints and qualifications |
| #28 Contrastive Generation — identification | [`GenLimit/Paper28_ContrastiveGeneration/Geometry.lean`](GenLimit/Paper28_ContrastiveGeneration/Geometry.lean), [`IdentificationGeometry.lean`](GenLimit/Paper28_ContrastiveGeneration/IdentificationGeometry.lean), then [`IdentifierCharacterization.lean`](GenLimit/Paper28_ContrastiveGeneration/IdentifierCharacterization.lean) |
| #28 Contrastive Generation — generation and hierarchy | [`GenLimit/Paper28_ContrastiveGeneration/GenerationCores.lean`](GenLimit/Paper28_ContrastiveGeneration/GenerationCores.lean), [`ClosureDimension.lean`](GenLimit/Paper28_ContrastiveGeneration/ClosureDimension.lean), [`NonuniformClosure.lean`](GenLimit/Paper28_ContrastiveGeneration/NonuniformClosure.lean), then [`Hierarchy.lean`](GenLimit/Paper28_ContrastiveGeneration/Hierarchy.lean) |
| #28 Contrastive Generation — corruption and defect | [`GenLimit/Paper28_ContrastiveGeneration/CorruptedPresentations.lean`](GenLimit/Paper28_ContrastiveGeneration/CorruptedPresentations.lean), [`AbsenceCount.lean`](GenLimit/Paper28_ContrastiveGeneration/AbsenceCount.lean), [`CorruptedIncomparability.lean`](GenLimit/Paper28_ContrastiveGeneration/CorruptedIncomparability.lean), then [`DefectInfimum.lean`](GenLimit/Paper28_ContrastiveGeneration/DefectInfimum.lean) |
| #29 Mistake-Bounded Language Generation | Start with [`Results/Overview.lean`](GenLimit/Paper29_MistakeBoundedLanguageGeneration/Results/Overview.lean); then read [`CountableWeightedRun.lean`](GenLimit/Paper29_MistakeBoundedLanguageGeneration/CountableWeightedRun.lean), [`FiniteWeightedRun.lean`](GenLimit/Paper29_MistakeBoundedLanguageGeneration/FiniteWeightedRun.lean), [`PolynomialPrior.lean`](GenLimit/Paper29_MistakeBoundedLanguageGeneration/PolynomialPrior.lean), and [`ModifiedGreedy.lean`](GenLimit/Paper29_MistakeBoundedLanguageGeneration/ModifiedGreedy.lean); source repairs are summarized in [`PositiveTargetWeight.lean`](GenLimit/Paper29_MistakeBoundedLanguageGeneration/PositiveTargetWeight.lean) and [`TradeoffDiagnostic.lean`](GenLimit/Paper29_MistakeBoundedLanguageGeneration/TradeoffDiagnostic.lean) |
| #30 Time-Sensitive Language Generation | Start with the qualified [`Results/Overview.lean`](GenLimit/Paper30_TimeSensitiveLanguageGeneration/Results/Overview.lean); read [`Definitions.lean`](GenLimit/Paper30_TimeSensitiveLanguageGeneration/Definitions.lean) and [`DensityReduction.lean`](GenLimit/Paper30_TimeSensitiveLanguageGeneration/DensityReduction.lean) for the metrics and pathwise cores, [`DeadlineDiagonal.lean`](GenLimit/Paper30_TimeSensitiveLanguageGeneration/DeadlineDiagonal.lean), [`FeasibleProfileDiagonal.lean`](GenLimit/Paper30_TimeSensitiveLanguageGeneration/FeasibleProfileDiagonal.lean), and [`FlooredRateBudget.lean`](GenLimit/Paper30_TimeSensitiveLanguageGeneration/FlooredRateBudget.lean) for Appendix D, then [`GCGCommon.lean`](GenLimit/Paper30_TimeSensitiveLanguageGeneration/GCGCommon.lean) for shared GCG infrastructure and [`Diagnostics/PrintedStrictRiseGCG.lean`](GenLimit/Paper30_TimeSensitiveLanguageGeneration/Diagnostics/PrintedStrictRiseGCG.lean) for the printed strict-rise diagnostic; read [`TotalizedGCGMachine.lean`](GenLimit/Paper30_TimeSensitiveLanguageGeneration/TotalizedGCGMachine.lean), [`TotalizedGCGProgress.lean`](GenLimit/Paper30_TimeSensitiveLanguageGeneration/TotalizedGCGProgress.lean), and [`TotalizedGCGMain.lean`](GenLimit/Paper30_TimeSensitiveLanguageGeneration/TotalizedGCGMain.lean) for the repaired theorem, and [`AdaptivePresentation.lean`](GenLimit/Paper30_TimeSensitiveLanguageGeneration/AdaptivePresentation.lean), [`AdaptivePresentationExact.lean`](GenLimit/Paper30_TimeSensitiveLanguageGeneration/AdaptivePresentationExact.lean), and [`AdaptiveUpperBound.lean`](GenLimit/Paper30_TimeSensitiveLanguageGeneration/AdaptiveUpperBound.lean) for the concrete equality witness |
| #31 Bounded Memory — overview | Start with the qualified [`Results/Overview.lean`](GenLimit/Paper31_BoundedMemory/Results/Overview.lean) |
| #31 Bounded Memory — memoryless generation and separations | [`GenLimit/Paper31_BoundedMemory/Definitions.lean`](GenLimit/Paper31_BoundedMemory/Definitions.lean), [`ArbitraryRepetitions.lean`](GenLimit/Paper31_BoundedMemory/ArbitraryRepetitions.lean), [`FinitelyRepeating.lean`](GenLimit/Paper31_BoundedMemory/FinitelyRepeating.lean), then [`OutputSeparations.lean`](GenLimit/Paper31_BoundedMemory/OutputSeparations.lean) |
| #31 Bounded Memory — density, windows, and buffers | [`GenLimit/Core/OrderedDensity.lean`](GenLimit/Core/OrderedDensity.lean), [`GenLimit/Paper31_BoundedMemory/MemorylessDensity.lean`](GenLimit/Paper31_BoundedMemory/MemorylessDensity.lean), [`MinimaxClosure.lean`](GenLimit/Paper31_BoundedMemory/MinimaxClosure.lean), [`WindowHardInstance.lean`](GenLimit/Paper31_BoundedMemory/WindowHardInstance.lean), then [`AdaptiveBuffer.lean`](GenLimit/Paper31_BoundedMemory/AdaptiveBuffer.lean) |
| #31 Bounded Memory — incremental and Appendix results | [`GenLimit/Paper31_BoundedMemory/IncrementalIdentification.lean`](GenLimit/Paper31_BoundedMemory/IncrementalIdentification.lean), [`ExactIdentificationObstruction.lean`](GenLimit/Paper31_BoundedMemory/ExactIdentificationObstruction.lean), [`IncrementalIndexObstruction.lean`](GenLimit/Paper31_BoundedMemory/IncrementalIndexObstruction.lean), then [`IncrementalElementCoding.lean`](GenLimit/Paper31_BoundedMemory/IncrementalElementCoding.lean) |
| #32 Infinitely Many Hallucinations | Start with the qualified [`Results/Overview.lean`](GenLimit/Paper32_InfinitelyManyHallucinations/Results/Overview.lean); read [`Definitions.lean`](GenLimit/Paper32_InfinitelyManyHallucinations/Definitions.lean), [`ExhaustionOperations.lean`](GenLimit/Paper32_InfinitelyManyHallucinations/ExhaustionOperations.lean), [`SupremumCharacterizations.lean`](GenLimit/Paper32_InfinitelyManyHallucinations/SupremumCharacterizations.lean), [`BoundedPrecision.lean`](GenLimit/Paper32_InfinitelyManyHallucinations/BoundedPrecision.lean), [`TailPrecision.lean`](GenLimit/Paper32_InfinitelyManyHallucinations/TailPrecision.lean), [`Recall.lean`](GenLimit/Paper32_InfinitelyManyHallucinations/Recall.lean), and [`Diagnostics.lean`](GenLimit/Paper32_InfinitelyManyHallucinations/Diagnostics.lean) for the metric layer, then [`Exploration.lean`](GenLimit/Paper32_InfinitelyManyHallucinations/Exploration.lean), [`NoNoveltyExploration.lean`](GenLimit/Paper32_InfinitelyManyHallucinations/NoNoveltyExploration.lean), and [`Certificates.lean`](GenLimit/Paper32_InfinitelyManyHallucinations/Certificates.lean) for Section 4 |
| #35 Space-Efficient Generation | [`Results/Overview.lean`](GenLimit/Paper35_SpaceEfficientGeneration/Results/Overview.lean) for the main results, [`Definitions.lean`](GenLimit/Paper35_SpaceEfficientGeneration/Definitions.lean) for the memory model and the objectives, then [the paper map](PaperMaps/Paper35_SpaceEfficientGeneration.md) for the Level 1 decisions, the refutation of Lemma 12 as printed and the bridges to P04, P05, P16 and P31 |
| #38 Hallucination Rates | [`Results/Overview.lean`](GenLimit/Paper38_HallucinationRates/Results/Overview.lean), then [the paper map](PaperMaps/Paper38_HallucinationRates.md) for the alternative witnesses and actual reuse |
| #39 Dense Generation — arXiv v2 overview | Start with the edition-pinned [`Results/Overview.lean`](GenLimit/Paper39_DenseGeneration/Results/Overview.lean) |
| #39 Dense Generation — criticality and machine | [`GenLimit/Paper39_DenseGeneration/Critical.lean`](GenLimit/Paper39_DenseGeneration/Critical.lean), then [`GenLimit/Paper39_DenseGeneration/Patient/Machine.lean`](GenLimit/Paper39_DenseGeneration/Patient/Machine.lean) |
| #39 Dense Generation — proof chain | `Patient/Validity.lean`, `Patient/Fact313.lean`, `Patient/Charging.lean`, then [`Patient/Main.lean`](GenLimit/Paper39_DenseGeneration/Patient/Main.lean) |
| #39 Dense Generation — order partitions and densities | [Theorem 2.5](GenLimit/Paper39_DenseGeneration/MultiOrder/Partition.lean), [Definition 4.1](GenLimit/Paper39_DenseGeneration/Randomized/Density.lean), and [Definitions 5.1 and 5.8](GenLimit/Paper39_DenseGeneration/MultiOrder/Density.lean) |
| #39 Dense Generation — block-machine validity | [Single-order machines](GenLimit/Paper39_DenseGeneration/Randomized/PatientBlocks.lean) and [paired and grouped machines](GenLimit/Paper39_DenseGeneration/MultiOrder/PatientBlocks.lean) |
| #39 Dense Generation — partial-enumeration sharpness | [Optimality for each enumerated density](GenLimit/Paper39_DenseGeneration/Partial/Optimality.lean) |
| #39 Dense Generation — randomized upper bound | [Theorem 2.4](GenLimit/Paper39_DenseGeneration/Matching/UpperBound.lean), [Lemma 4.12](GenLimit/Paper39_DenseGeneration/Randomized/HardBlock.lean), and [Theorem 4.4](GenLimit/Paper39_DenseGeneration/Randomized/UpperBound.lean) |
| #39 Dense Generation — partial enumeration | [`Partial/Counterexample.lean`](GenLimit/Paper39_DenseGeneration/Partial/Counterexample.lean), then [`Core/PartialPresentation.lean`](GenLimit/Core/PartialPresentation.lean), [`Partial/Closure.lean`](GenLimit/Paper39_DenseGeneration/Partial/Closure.lean), [`Partial/Validity.lean`](GenLimit/Paper39_DenseGeneration/Partial/Validity.lean), and [`Partial/Main.lean`](GenLimit/Paper39_DenseGeneration/Partial/Main.lean) |
| #43 No-Regret Language Generation | [Numbered entry point](GenLimit/Paper43_NoRegretLanguageGeneration.lean) · [Results and source correspondence](PaperMaps/Paper43_NoRegretLanguageGeneration.md) |
| #0/#01/#39 comparison | [`GenLimit/Bridges/Paper00ToPaper01.lean`](GenLimit/Bridges/Paper00ToPaper01.lean), [`GenLimit/Bridges/Paper00ToPaper39.lean`](GenLimit/Bridges/Paper00ToPaper39.lean), and [`GenLimit/Bridges/Paper01ToPaper39.lean`](GenLimit/Bridges/Paper01ToPaper39.lean) |

## Paper maps and audit records

- [`PAPER_MAP.md`](PAPER_MAP.md) is the repository-level paper registry.
- [`PaperMaps/Paper00_LanguageIdentification.md`](PaperMaps/Paper00_LanguageIdentification.md) maps #0 Language Identification to Lean
  declarations and records the semantic/effective boundary.
- [`PaperMaps/Paper01_LanguageGeneration.md`](PaperMaps/Paper01_LanguageGeneration.md) maps #01 Language Generation to Lean declarations.
- [`PaperMaps/Paper02_LearningTheory.md`](PaperMaps/Paper02_LearningTheory.md) maps the ordinary,
  prompted, prediction-proxy, and EUC developments and their explicit gaps.
- [`PaperMaps/Paper03_HallucinationAndModeCollapse.md`](PaperMaps/Paper03_HallucinationAndModeCollapse.md)
  maps the probability-free semantic scope, cross-paper reuse, and remaining
  statistical/computability boundaries of #03.
- [`PaperMaps/Paper04_ExploringFacetsOfLanguageGeneration.md`](PaperMaps/Paper04_ExploringFacetsOfLanguageGeneration.md)
  maps the completed #04 results, reuse relationships, semantic boundaries,
  and the repaired Theorem 7 proof.
- [`PaperMaps/Paper05_HallucinationsBreadthAndStability.md`](PaperMaps/Paper05_HallucinationsBreadthAndStability.md)
  maps the pinned arXiv-v2 scope, completed semantic results, missing lower
  bounds, explicit reuse, and Lean-discovered stability convention gaps.
- [`PaperMaps/Paper06_NoisyExamples.md`](PaperMaps/Paper06_NoisyExamples.md) maps every
  paper-owned #06 result and its explicit source repairs.
- [`PaperMaps/Paper07_DensityMeasuresForLanguageGeneration.md`](PaperMaps/Paper07_DensityMeasuresForLanguageGeneration.md)
  maps the index minimax, element-density bounds, and source-proof diagnostics.
- [`PaperMaps/Paper08_HallucinationDetection.md`](PaperMaps/Paper08_HallucinationDetection.md)
  maps #08 Hallucination Detection, including its corrected Example 1 inference and formalization limits.
- [`PaperMaps/Paper09_RepresentativeLanguageGeneration.md`](PaperMaps/Paper09_RepresentativeLanguageGeneration.md)
  maps #09 Representative Language Generation, including the precise
  claim-coverage boundary, printed finite-support counterexample, and
  separately named exact-profile repairs.
- [`PaperMaps/Paper00A_PositiveDataInference.md`](PaperMaps/Paper00A_PositiveDataInference.md)
  records the #0A semantic/effective boundary used by #08 and #28.
- [`PaperMaps/Paper10_UnionClosednessOfLanguageGeneration.md`](PaperMaps/Paper10_UnionClosednessOfLanguageGeneration.md)
  maps the Paper10 overview, detailed witnesses, randomized appendix and column construction.
- [`PaperMaps/Paper13_ParetoOptimalNonuniformGeneration.md`](PaperMaps/Paper13_ParetoOptimalNonuniformGeneration.md)
  maps #13's standard and noisy Pareto constructions, source repairs,
  distinct-history boundary, and open representative branch.
- [`PaperMaps/Paper14_ListLanguageIdentification.md`](PaperMaps/Paper14_ListLanguageIdentification.md)
  maps #14's deterministic characterization, stratification theorem,
  behavioral-locking lower bound, shared reuse, and open statistical branch.
- [`PaperMaps/Paper15_PartialEnumeration.md`](PaperMaps/Paper15_PartialEnumeration.md)
  maps #15's finite-scope and concrete Algorithm 1 paths, warm-up priority
  execution, corrected pod accounting, full-text learner equivalences, and
  the remaining source-level barriers.
- [`PaperMaps/Paper17_InfiniteContamination.md`](PaperMaps/Paper17_InfiniteContamination.md)
  maps #17's completed semantic results, explicit specializations, source
  repair, open density theorems, and substantive roadmap.
- [`PaperMaps/Paper18_SafeLanguageGeneration.md`](PaperMaps/Paper18_SafeLanguageGeneration.md)
  maps #18's five numbered theorems, explicit source repairs, difference-
  emptiness encoding boundary, Corollary 6.1 diagnostic, and cross-paper reuse.
- [`PaperMaps/Paper19_EffectOfNoise.md`](PaperMaps/Paper19_EffectOfNoise.md)
  maps #19's four headline theorems, their supporting results, cross-paper
  reuse, and the remaining numerical-API and executability qualifications.
- [`PaperMaps/Paper21_GenerationInMetricSpaces.md`](PaperMaps/Paper21_GenerationInMetricSpaces.md)
  maps #21's arXiv v2 metric definitions, complete theorem and example
  coverage, interface qualifications, cross-paper reuse, and the Level 1
  human audit of all 20 Overview theorem statements.
- [`PaperMaps/Paper22_LanguageGenerationWithReplay.md`](PaperMaps/Paper22_LanguageGenerationWithReplay.md)
  maps #22's replay interfaces and six headline theorems, the carried-cutoff
  Witness Protection machine and finite-query realization, cross-paper reuse,
  the optional computability strengthening, the remaining Algorithm 3
  obligation, and the Level 1 human audit of Theorems 4.1, 5.1, 6.1, 6.6,
  and 7.3.
- [`PaperMaps/Paper23_BanachDensityTopologyAndGeometry.md`](PaperMaps/Paper23_BanachDensityTopologyAndGeometry.md)
  maps #23's absolute density, finite ranks, and finite-tree results through
  Claims 4.11, 4.18, and 4.20, and the Level 1 human audit of its eight
  Overview claims.
- [`PaperMaps/Paper27_FeedbackQueriesAndMistakes.md`](PaperMaps/Paper27_FeedbackQueriesAndMistakes.md)
  maps #27's seven feedback results, the equivalence in Theorem 3.9,
  all five Theorem 3.10 components, shared API reuse, auxiliary
  feedback models, the Appendix Lemma A.8 proof gap, and the Level 1 human
  audit of twelve Overview statements.
- [`PaperMaps/Paper28_ContrastiveGeneration.md`](PaperMaps/Paper28_ContrastiveGeneration.md)
  maps #28 Contrastive Generation, its remaining semantic/effective limits,
  and the Level 1 human audit of its 19 Overview statements.
- [`PaperMaps/Paper29_MistakeBoundedLanguageGeneration.md`](PaperMaps/Paper29_MistakeBoundedLanguageGeneration.md)
  maps #29's corrected weighted bounds, Modified-Greedy results, shared API
  reuse, open lower/noisy results, the Theorem 6.4 proof gap, and the Level 1
  human audit of seven Overview statements.
- [`PaperMaps/Paper30_TimeSensitiveLanguageGeneration.md`](PaperMaps/Paper30_TimeSensitiveLanguageGeneration.md)
  maps #30's deterministic and asymptotic cores, repaired full Theorem 4,
  adaptive exact-presentation equality witness, reusable dependencies, the
  open randomized/almost-sure layer, and the Level 1 human audit of Theorem 4.
- [`PaperMaps/Paper31_BoundedMemory.md`](PaperMaps/Paper31_BoundedMemory.md) maps #31 Bounded Memory,
  including native countable alphabets, fixed-order minimax values and the scope of the earlier human audit.
- [`PaperMaps/Paper32_InfinitelyManyHallucinations.md`](PaperMaps/Paper32_InfinitelyManyHallucinations.md)
  maps #32’s source algorithms, precision and recall guarantees, verified counterexamples and earlier human audit.
- [`PaperMaps/Paper35_SpaceEfficientGeneration.md`](PaperMaps/Paper35_SpaceEfficientGeneration.md)
  maps #35's upper and lower memory bounds, the memory model, the refutation
  of Lemma 12 as printed and the other printed errors.
- [`PaperMaps/Paper38_HallucinationRates.md`](PaperMaps/Paper38_HallucinationRates.md)
  maps #38 definitions, Lemma 2.5, all seven main theorems, alternative
  witnesses, shared infrastructure, and source-proof correspondence.
- [`PaperMaps/Paper39_DenseGeneration.md`](PaperMaps/Paper39_DenseGeneration.md) maps #39
  Dense Generation to arXiv v2 declarations, with an edition transition table,
  compatibility aliases, open claims, and the historical audit boundary.
- [`PaperMaps/RELATIONSHIPS.md`](PaperMaps/RELATIONSHIPS.md) records shared
  foundations and explicit bridges.
- [`AUDIT.md`](AUDIT.md) describes the kernel, generated registry, curated
  logical-dependency, and source checks.
- [`AuditRecords/`](AuditRecords/) is the authoritative home for audit records.
  Its numbered paper directories preserve checksum-verified ChatGPT Pro
  statement-faithfulness evidence.
- [`AuditRecords/Human/README.md`](AuditRecords/Human/README.md) records Peng Zhang's completed human
  audits at their exact levels and historical code anchors. It also gives the matching
  uniform table for the ChatGPT Pro checks of the added #01 paths and #02,
  #06, #08, #28, and #31. #06 has a Level 1 human audit of Section 3
  Theorems 3.1, 3.3, 3.9, and 3.10; its remaining scope still awaits human
  correspondence review. The #28 named-witness and #31 Lemma A.3 wrapper repairs are
  separately kernel-checked changes made after the checked baselines. #0A has
  a Level 1 human audit of its semantic characterization and no separate
  ChatGPT Pro statement-audit record.

P03 has a Level 1 human audit by Peng Zhang of Theorems 3.1--3.3 and their
defining interfaces, reported on 2 November 2026 at checkpoint `82c0869`.
The [human-audit ledger](AuditRecords/Human/README.md#03-limits-of-language-generation-theorems-31--33-level-1)
records the scope; other P03 results and construction/proof correspondence
remain outside it.

P05 has a Level 1 human audit by Peng Zhang, reported on 12 November 2026,
of semantic Theorem 3.3, Theorem 3.8 sufficiency, and the approximate-breadth
clause of Theorem 3.15 over `Nat`, including their defining interfaces. The
[human-audit ledger](AuditRecords/Human/README.md#05-hallucinations-breadth-and-stability-three-semantic-statements-level-1)
pins the current non-P38 snapshot. Other clauses, source-conflict findings,
and construction/proof correspondence remain outside this review.

P07 has a Level 1 human audit by Peng Zhang of the fixed-selector `theorem_2_1` and its relevant
definitions, reported on 12 November 2026. The public finite-history statement
now needs review.
The [human-audit ledger](AuditRecords/Human/README.md#07-density-measures-theorem-21-level-1)
records its eventual index validity and infinitely-often accuracy scope,
including the public and canonical statements. Other P07 results, density
conclusions, and construction/proof correspondence remain outside this review.

P08 has a Level 1 human audit by Peng Zhang of Theorems 2.1 and 2.3 and
their relevant definitions, reported on 12 November 2026 against the current
non-P38 tree. The [human-audit ledger](AuditRecords/Human/README.md#08-hallucination-detection-theorems-21-and-23-level-1)
records the detection/identification equivalence and complete labeled-domain
detection scope. Other statements and construction/proof correspondence
remain outside this review.

Paper10 has a Level 1 human audit by Peng Zhang of overview Theorems 3.1--3.3;
Theorems 4.1, 4.3, and 4.4 are noted as their detailed presentations.  The
3.3/4.4 mismatch and repaired first-Theorem-4.1-class witness are
Codex-assisted formalization findings.
Proof-correspondence and Appendix review remain pending, and there is no
checksum-verified ChatGPT Pro audit record.

P21 arXiv v2 has a Level 1 human audit by Peng Zhang of all 20 theorem
statements in `Results/Overview.lean` and their defining interfaces, reported
on 1 November 2026 at checkpoint `7bdc137`. The
[human-audit ledger](AuditRecords/Human/README.md#21-on-generation-in-metric-spaces-arxiv-v2-level-1)
records its exact scope.

P22 has a Level 1 human audit by Shuangping Li of the Overview statements of
Theorems 4.1, 5.1, 6.1, 6.6, and 7.3 and their defining interfaces, completed
on 12 November 2026 at checkpoint `6062058`. The
[human-audit ledger](AuditRecords/Human/README.md#22-language-generation-with-replay-theorems-41-51-61-66-and-73-level-1)
records its exact scope. The merged Theorem 6.1 awaits Level 1 human review.
Theorem 7.1 and construction/proof correspondence were outside the review.

P23 has a Level 1 human audit by Shuangping Li of the eight Overview claim
statements (Claims 3.3, 3.5, 3.6, 4.4, 4.11 in its repaired form, 4.18, 4.20,
and 7.1) and their defining interfaces, completed on 13 November 2026 at
checkpoint `6062058`. The
[human-audit ledger](AuditRecords/Human/README.md#23-banach-density-topology-and-geometry-arxiv-v2-overview-claims-level-1)
records its exact scope; the unformalized headline theorems and
construction/proof correspondence remain outside it.

P27 has a Level 1 human audit by Shuangping Li of twelve Overview statements
(Theorems 3.1--3.4, Corollaries 3.6--3.8, the set-to-element direction of
Theorem 3.9, the Appendix Lemma A.8 counterexample, and Theorem 3.10
components A.9, A.12, and A.13) and their defining interfaces, completed on
13 November 2026 at checkpoint `a19851f`. The
[human-audit ledger](AuditRecords/Human/README.md#27-language-generation-with-feedback-section-3-results-level-1)
records its exact scope; `theorem_3_9_of_selfLocking` and construction/proof
correspondence remain outside it.

P28 has a Level 1 human audit by Shuangping Li of all 19 Overview statements
and their defining interfaces, completed on 13 November 2026 at checkpoint `c828be2`.
The [human-audit ledger](AuditRecords/Human/README.md#28-contrastive-identification-and-generation-arxiv-v1-overview-level-1)
records its exact scope; construction/proof correspondence remains outside it.

P29 has a Level 1 human audit by Shuangping Li of seven Overview statements
(Theorems 4.1, 5.1 in its corrected form, and 6.1, and Lemmas 6.2--6.3) and
their defining interfaces, completed on 13 November 2026 at checkpoint `c828be2`. The
[human-audit ledger](AuditRecords/Human/README.md#29-mistake-bounded-language-generation-theorems-41-51-and-61-and-lemmas-62--63-level-1)
records its exact scope; `theorem_6_4_proof_diagnostic` and construction/proof
correspondence remain outside it.

P30 has a Level 1 human audit by Shuangping Li of the four totalized-GCG
Overview statements for Theorem 4 / Appendix Theorem 12 and their defining
interfaces, completed on 13 November 2026 at checkpoint `c828be2`. The
[human-audit ledger](AuditRecords/Human/README.md#30-time-sensitive-language-generation-theorem-4-and-appendix-theorem-12-level-1)
records its exact scope, including Lean's stricter `id` deadline; Theorems
1--3 and construction/proof correspondence remain outside it.

P31 has a Level 1 human audit by Shuangping Li of all 13 Overview statements
and their defining interfaces, completed on 13 November 2026 at checkpoint `c828be2`.
The [human-audit ledger](AuditRecords/Human/README.md#31-bounded-memory-arxiv-v1-overview-level-1)
records its scope at that checkpoint. The revised statements on native alphabets
and the fixed-order minimax game await human review.

P32 has a Level 1 human audit by Shuangping Li of ten Overview statements
and their defining interfaces, completed on 13 November 2026 at checkpoint `c828be2`.
The [human-audit ledger](AuditRecords/Human/README.md#32-infinitely-many-hallucinations-arxiv-v1-overview-level-1)
records its exact scope; the endgame and certificate wrappers and
construction/proof correspondence remain outside it.

P39 arXiv v2 has a Level 1 human audit by Peng Zhang of the two Overview
statements, Theorem 3.15 (achievability) and Theorem B.3, and their defining
interfaces, reported on 7 November 2026 at checkpoint `3f0aa55`. The
[human-audit ledger](AuditRecords/Human/README.md#39-dense-generation-arxiv-v2-theorems-315-and-b3-level-1)
records the scope. The separate optimality upper bound, other statements,
construction/proof correspondence, and renewal of historical broader audits
are excluded.

Bibliographic metadata is collected in [`CITATION.bib`](CITATION.bib), whose
P21 entry is pinned to arXiv:2602.07710v2, revised 24 October 2026, and whose
P39 entry is pinned to the supplied arXiv:2608.01320v2 PDF.
