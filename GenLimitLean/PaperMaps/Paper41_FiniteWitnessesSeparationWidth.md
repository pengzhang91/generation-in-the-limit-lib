# Characterizing Language Generation in the Limit: Finite Witnesses and a Separation-Width Hierarchy

Xiaoyu Li, Andi Han, Jiaojiao Jiang, and Junbin Gao.
[arXiv:2609.10525v2](https://arxiv.org/abs/2609.10525v2) (10 September 2026).
The library registers this paper as P41.

## Credit and provenance

The Lean proofs are the authors' own. Their development
[language-generation-characterization](https://github.com/xiaoyulics/language-generation-characterization)
(Apache-2.0) is a focused derivative of GenLimitLib at commit `de0d70c` and keeps
the library's `GenLimit.Generic` sequence-input model unchanged. The authors state
in the paper that OpenAI Codex assisted with mathematical exploration, proof
development, Lean formalization, and manuscript preparation.

- The six modules `GenLimit/FiniteWitness/{Basic,Characterization,Confirmation,Histories,Normalization,SampleSearch}.lean`
  were vendored earlier from the authors' revision `0b3178f0` for P27. They are
  byte-identical to the authors' current versions.
- On 8 December 2026 the remaining modules were imported from revision
  [`a8278829`](https://github.com/xiaoyulics/language-generation-characterization/tree/a8278829a00c74d264584ac7b50b450c9ed95290)
  (`a8278829a00c74d264584ac7b50b450c9ed95290`), byte-identical and under the
  authors' module names: `GenLimit/FiniteWitness.lean`,
  `GenLimit/FiniteWitness/{Separation,Simplified,Width}.lean`, the six files in
  `Simplified/`, and the 28 files in `Width/`. They compiled against the current
  Core without changes.
- The authors' six audit files were not copied: the five that print
  (`Simplified/Audit.lean` and `Width/{CoreAudit,HierarchyAudit,LandscapeAudit,SupplementAudit}.lean`)
  and the aggregator `Width/Audit.lean`. [`Audit.lean`](../GenLimit/Paper41_FiniteWitnessesSeparationWidth/Audit.lean)
  checks every theorem they listed, and the rest, outside the default build.
- GenLimitLib added only the numbered facade
  [`Results/Overview.lean`](../GenLimit/Paper41_FiniteWitnessesSeparationWidth/Results/Overview.lean),
  the umbrella module, the audit file, and the registry entry. The authors' NOTICE is
  kept in `GenLimit/FiniteWitness/NOTICE`, with an import record appended.

From `GenLimitLean/`, build and audit with

```sh
lake build GenLimit.Paper41_FiniteWitnessesSeparationWidth
lake env lean GenLimit/Paper41_FiniteWitnessesSeparationWidth/Audit.lean
```

The audit checks the 689 theorems of the `GenLimit.FiniteWitness` and
`GenLimit.FiniteWitnessesSeparationWidth` namespaces, public and private; all depend
only on `propext`, `Classical.choice`, and `Quot.sound`.

## Numbering: arXiv v2 and the authors' revision

The facade follows the public arXiv v2. The authors' repository also ships a revised
manuscript dated 25 September 2026 (`paper/characterizing-language-generation.pdf`),
and their `docs/STATEMENT_MAP.md` uses its numbering. The revision adds
Remark 4.1, Corollary 4.2, Propositions 5.4–5.5, Corollary 5.6, Remark 5.7,
Remark 7.3, and Lemma 7.4, which shifts later numbers:

| arXiv v2 | Revised manuscript |
| --- | --- |
| Theorem 2.3, Theorem 3.1, Corollary 3.2 | same numbers |
| Corollaries 5.1 and 5.3, Definition 5.2 | same numbers |
| Proposition 6.2 – Remark 6.7 | same numbers |
| Theorem 7.1, Lemma 7.2 | same numbers |
| Proposition 7.3 (exact finite levels) | Proposition 7.5 |
| Proposition 7.4 (the omega level) | Proposition 7.6 |
| Proposition 7.5 (cofinite and all-infinite endpoints) | Proposition 7.7 |
| Theorem 8.1 (countable-support obstruction) | Proposition 8.1 |
| Proposition 8.2, Appendices A–E | same numbers |

## Results

Overview names are in `GenLimit.FiniteWitnessesSeparationWidth.Results`. Authors'
declarations are in `GenLimit.FiniteWitness` unless a sub-namespace is written.

| arXiv v2 result | Page | Overview declaration | Authors' declarations |
| --- | --- | --- | --- |
| Theorem 2.3 (finite-witness characterization) | 6 | `theorem_2_3` | `Simplified.full_characterization`, `Simplified.ordinary_iff_finiteWitnesses`; definitions `HasFiniteWitnesses`, `SetDrivenGeneratable`, `active`, `activeCore` |
| Theorem 3.1 (universal normalization) | 6 | `theorem_3_1` | `Simplified.universal_normalization`, `Simplified.normalized_locks`, `Simplified.normalized`, `Locks` |
| Corollary 3.2 (computability preservation), executable part on ℕ | 8 | `corollary_3_2` | `Simplified.executable_universal_normalization`, `Simplified.executableNormalized_eq`, `Simplified.executableRun_eq` |
| Corollary 5.1 (countable families) | 9 | `corollary_5_1` | `countable_hasBoundedWitnesses_one`, `countable_ordinary` |
| Definition 5.2 and Corollary 5.3 (increasing EUC covers) | 9 | `corollary_5_3` | `EventuallyUnboundedClosure`, `euc_iff_eventual_on_texts`, `increasing_euc_cover`, `increasing_euc_cover_ordinary` |
| Definition 6.1 and Proposition 6.2 (separation equivalence) | 10 | `proposition_6_2` | `Separates`, `SetSeparates`, `valid_iff_positive_separates`, `finiteWitnesses_iff_separating`, `exists_countable_same_core`, `setSeparates_iff_countable` |
| Theorem 6.3 (singleton witnesses) | 11 | `theorem_6_3` | `countable_singleton_witnesses` |
| Definition 6.4 (positive separation width) | 11 | `definition_6_4` | `separationWidth`, `width_le_finite_iff`, `width_eq_omega_iff`, `width_eq_top_iff` |
| Corollary 6.5 (generation threshold) | 11 | `corollary_6_5` | `ordinary_iff_width` |
| Proposition 6.6 (basic properties) | 12 | `proposition_6_6` | `width_transport`, `width_mono`, `width_zero_iff` |
| Remark 6.7 (optimization formula) | 12 | `remark_6_7` | `width_isLeast_cost`, `assignmentCost`, `setCost` |
| Theorem 7.1 (separation-width hierarchy) | 12 | `theorem_7_1` | `countable_hasBoundedWitnesses_one`, `full_range`, `allInfinite_width` |
| Lemma 7.2 (bounded capture) | 12 | `lemma_7_2` | `Simplified.bounded_capture_indexed`, `Simplified.bounded_capture`; older proof `bounded_capture` |
| Proposition 7.3 (exact finite levels) | 14 | `proposition_7_3` | `Anchored.family`, `Anchored.lower_incidence`, `Anchored.lower_bound`, `Anchored.upper_bound`, `Anchored.exact_width`, `Anchored.realizes_every_finite` |
| Proposition 7.4 (the omega level) | 15 | `proposition_7_4` | `TwoCore.family`, `TwoCore.assignment_valid`, `TwoCore.no_finite_bound`, `TwoCore.exact_width`, `TwoCore.ordinary` |
| Proposition 7.5 (endpoints) | 16 | `proposition_7_5` | `cofinite_width`, `allInfinite_width` |
| Theorem 8.1 (countable-support obstruction) | 16 | `theorem_8_1` | `no_countably_supported_dimension` |
| Section 8, finite-level remark | 17 | `section_8_finite_level` | `finite_level_not_countably_determined` (existential form) |
| Proposition 8.2 (identical finite profiles) | 17 | `proposition_8_2` | `profiles_do_not_determine_ordinary`, `finiteTraces`, `positiveClosure` |
| Appendix A.1 (sorting fails) | 20 | `appendix_A_1` | `Sorting.sorting_counterexample`, `Sorting.sorted_output_zero` |
| Proposition B.1 (witness divergence) | 23 | `proposition_B_1` | `TwoCore.right_witness_tendsto`, `TwoCore.left_witness_tendsto` |
| Proposition C.1 (padding collapse) | 23 | `proposition_C_1` | `padding_collapse`, `padding_removes_finite_defects`, `paddedDimension` |
| Proposition D.1, first sentence | 24 | `proposition_D_1` | `densityOne_not_generatable` |

## Results of the revised manuscript that are also compiled

These modules come with the import but have no arXiv v2 counterpart, so they are not
in the facade or the claim cards. Numbers refer to the revised manuscript.

| Module (`Width/`) | Revised result | Declarations |
| --- | --- | --- |
| `CoverConditions` | the cover conditions of Theorems 42 and 44 of Li–Raman–Tewari, heredity, finite and countable classes | `IsFiniteEUCUnion`, `HasIncreasingEUCCover`, `IsFiniteEUCUnion.mono`, `HasIncreasingEUCCover.mono`, `euc_of_finite`, `countable_hasIncreasingEUCCover`, `EventuallyUnboundedClosure.preimage_image` |
| `FiniteEUCUnion` | Remark 5.7 (finite unions of EUC classes are generatable) | `IsFiniteEUCUnion.locks`, `IsFiniteEUCUnion.hasFiniteWitnesses`, `IsFiniteEUCUnion.generatable` |
| `TwoCoreCovers` | two-core and anchored classes satisfy both cover conditions | `TwoCore.isFiniteEUCUnion`, `TwoCore.hasIncreasingEUCCover`, `TwoCore.anchored_covered` |
| `ObservableCovers` | Remark 4.1 (covers indexed by observations) | `finiteWitnesses_iff_observableCover` |
| `CountablyCored` | Corollary 4.2 (generatable families are countably cored) and its consequences | `CountablyCored`, `HasFiniteWitnesses.countablyCored`, `generatable_countablyCored`, `countablyCored_iff_countable_union`, `CountablyCored.union`, `HasIncreasingEUCCover.countablyCored`, `IsFiniteEUCUnion.countablyCored`, `allInfinite_not_countablyCored`, `allInfinite_no_finiteWitnesses'`, `densityOne_not_countablyCored`, `densityOne_not_generatable` |
| `BeyondEUC` | Proposition 5.4 (a width-one class with no increasing EUC cover) | `BeyondEUC.width_eq_one`, `BeyondEUC.generatable`, `BeyondEUC.isFiniteEUCUnion`, `BeyondEUC.no_increasing_euc_cover_of_subset`, `BeyondEUC.not_hasIncreasingEUCCover_of_superset` |
| `ApproachTree` | Proposition 5.5 (a countable class that is not a finite union of EUC classes) | `ApproachTree.width_eq_one`, `ApproachTree.hasIncreasingEUCCover`, `ApproachTree.escape`, `ApproachTree.no_finite_euc_cover`, `ApproachTree.not_isFiniteEUCUnion_of_superset` |
| `DisjointSum`, `Landscape` | Corollary 5.6 (beyond both cover conditions) | `Valid.sum`, `HasIncreasingEUCCover.sum_left`, `IsFiniteEUCUnion.sum_right`, `Landscape.cover_conditions_incomparable`, `Landscape.beyond_both` |
| `GenericTails` | Lemma 7.4 (generic tails) | `typeCore`, `typeCore_countable`, `generic_tail_not_coactive` |

## Exact scope

### Model conventions

- Classes are `Set (Set α)` with no countability assumption; `Generic.UUS H` says that
  every member is infinite. The universe is a `[Countable α] [Infinite α]` type where the
  paper assumes a countably infinite universe. Several statements need less: Corollary
  5.1 and Theorem 6.3 need only `[Infinite α]`, and the definitions, Definition 6.4,
  Remark 6.7 and Lemma 7.2 hold over any type.
- `Generic.GeneratableInLimit` uses one total generator on ordered histories
  `Fin t → α`, exact streams (`Set.range stream = L`) with repetitions and delays, and
  freshness against the observed inputs only. Time is indexed from 0; the output at
  time `t` sees the first `t` inputs, as `G(x_{1:t})` does in (2.1).
- A witness assignment is a function `Set α → Finset α`, positive on members of the
  class; values off the class do not matter. `HasFiniteWitnesses` fixes one assignment
  before all samples and keeps the nonemptiness guard of (2.3).
- `SeparationValue = WithTop (WithTop ℕ)`; `omegaValue` is ω and `⊤` is ω + 1.
  `separationWidth` is defined by the three cases of Definition 6.4 using assignments
  that satisfy (2.3), which agree with finite positive separating assignments by
  Proposition 6.2.
- The anchored class `Anchored.family k` lives on `ℕ ⊕ ℕ`: `Sum.inl n` and `Sum.inr n`
  for `n < k` are the anchors `a_n` and `b_n`, and `Sum.inl (k + n)`, `Sum.inr (k + n)`
  are the tails, so `D, E ⊆ ℕ` index tail subsets. `k = 0` gives the empty class.
  `TwoCore.family` is the set of languages on `ℕ ⊕ ℕ` containing all left points or all
  right points; `TwoCore.rightChain n` is the paper's `K_n = B ∪ E_n`, and `rightPart`
  counts B-points.

### Statement choices in the facade

- `section_8_finite_level` names `Anchored.family (2 * d + 1)` and holds for every `d`,
  including `d = 0`. The authors' `finite_level_not_countably_determined` states the
  existential form.
- `corollary_3_2` states only the executable part on ℕ (see below).
- `proposition_D_1` states only the first sentence.
- `proposition_6_2` proves the countable reduction for every set-valued assignment,
  positive or not; `lemma_7_2` avoids any countably indexed family and ignores its
  finite members.

### Same conclusions, different proof details

These follow the authors' `docs/STATEMENT_MAP.md`.

- The v2 normalization (first-k checkpoints, exactly `|S|` rounds) is in `Simplified`.
  The older normalization of revision `0b3178f0` uses other checkpoints and a length
  cutoff; it is kept for P27 and is not used by the facade.
- `exists_confirming_witness` uses a finite superset of the confirming outputs of
  (3.5), not literal equality with that formula.
- The executable search on ℕ repairs a repeated output by the maximum observed value
  plus one instead of the least unseen point; the paper allows any fixed fresh fallback.
- The diagonal capture proof keeps a retained index larger than the stage instead of a
  strictly increasing sequence. The hierarchy proofs still use the older capture proof
  `bounded_capture` (induction on the size bound), which proves the same statement.
- The finite upper bound uses a balanced two-block assignment instead of the cyclic
  allocation of the paper; the optimum is the same.
- The all-infinite endpoint (Proposition 7.5) is proved by capture and the
  characterization, and again through countable coredness, not by the paper's direct
  generator diagonal. Proposition D.1's first sentence is proved through countable
  coredness (`densityOne_not_countablyCored`), the argument of the revised manuscript,
  not by the v2 diagonal construction.
- Corollary 5.1 follows from the stronger singleton theorem; the index-padding proof is
  not formalized separately.
- The finite-level and divergence proofs inline the generic-tail reasoning;
  `generic_tail_not_coactive` checks the revised manuscript's Lemma 7.4 separately.

### Not formalized

- Theorem 3.1's clause that `g` uses only finitely many evaluations of `G` on each input
  has no Lean statement for the v2 construction. The older construction has
  `normalized_finite_query_bound` (words of length at most `2|S|`).
- Corollary 3.2 as a computability statement: there is no Mathlib `Computable` or
  `Partrec` theorem. The executable search is proved equal to the least-code
  specification and proved to lock.
- The second sentence of Proposition D.1 (for the empty assignment, finite subfamilies
  of active families have infinite intersection while the full active intersection at
  `S` is `S`), and the quantifier discussions that follow it in Appendix D.
- Appendix E: Propositions E.1–E.2, Corollary E.3, and the oracle discussion of E.4.
- The worked trace of Appendices A.2–A.3 (Table 2 and display (A.1)), and the remark
  after Proposition 7.3 that the six empty-tail representatives have width one.
- Revised manuscript only: the non-sufficiency of countable coredness (cited from
  Li–Raman–Tewari, Lemma 16), the orientation and Delta-system remarks, and the
  identification example in the discussion.
