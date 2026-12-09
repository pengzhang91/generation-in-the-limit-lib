# Query Feedback and Teaching for Stable and Certifiable Language Generation

Farnam Mansouri, Alireza F. Pour, Grigoris Velegkas, and Sandra Zilles. [arXiv:2610.28918v1](https://arxiv.org/abs/2610.28918v1) (20 October 2026). The library registers this paper as P44.

Everything below is proved. The non-identifiability conjuncts of Theorems 3.7 and 3.8 rest on two results that the paper cites from Reidenbach (2006, 2008). Following the library's practice for cited external theorems, these are not formalized: they enter as the explicit hypotheses `Reidenbach2006` and `Reidenbach2008`, defined in [`Proofs/Reidenbach.lean`](../GenLimit/Paper44_StableCertifiableGeneration/Proofs/Reidenbach.lean). See "Cited results taken as hypotheses" below.

From GenLimitLean, build this development with

```sh
lake build GenLimit.Paper44_StableCertifiableGeneration
```

Page numbers are PDF pages of arXiv v1. Declarations in the tables are in the namespace `GenLimit.StableCertifiableGeneration.Results` (main results in [`Results/Overview.lean`](../GenLimit/Paper44_StableCertifiableGeneration/Results/Overview.lean), supporting results in [`Results/Supporting.lean`](../GenLimit/Paper44_StableCertifiableGeneration/Results/Supporting.lean)) unless stated otherwise.

## Conventions

- **Generators.** `Generator X` is a map `List X → Set X` whose outputs are all infinite; this is the paper's `G = (Gₙ)`. Success means `G σ ⊆ K`; outputs may contain observed examples, as in the paper. Library notions with freshness (`SetCorrectAt`, `CorrectAt`) are therefore not used directly.
- **Enumerations.** Enumerations are repetition-free and exact (`IsEnumeration e K`), and the prefix `σ̄ₙ` is `textPrefix e n`. Finite sequences are `List X`, with repetitions allowed; this matters for soundness (Definition 3.2) and for the teaching sets (Definitions 5.1 and 5.3).
- **Standing assumptions.** "Countable domain, infinite languages" is `[Countable X]` and `Generic.UUS H`. `[Infinite X]` is added wherever a generator must exist, because the set `B_X` of infinite subsets is empty for finite `X`.
- **Intersections.** `⋂_{L ∈ L : T ⊆ L} L` is `Generic.commonCore H T`, and `⋂ V` is `Generic.subclassCore V`. Both are `Set.univ` for an empty family.
- **Dimensions.** All dimensions take values in `ℕ∞`. An infimum over the empty set is `⊤`, and a supremum over an empty collection is `0`.
- **Separations.** Existential separations over the paper's `N = {1, 2, …}` are stated over Lean `ℕ`, with relabelled witnesses where the index is only a label.
- **Query model.** `QueryFeedbackGenerator` has `query : List X → List Bool → X` and `output : List X → List Bool → Set X`. In round `n ≥ 1` the query sees `σ̄ₙ` and the first `n − 1` answers; the output sees `σ̄ₙ` and the first `n` answers. Round 0 outputs `G([], [])`. The answer history is literally the P27 `sourceQueryFeedback` of the induced policy.
- **Alphabet.** The alphabet `Σ` is written `Γ`, since `Σ` is reserved. Variables of patterns are `ℕ`, a pattern is `List (Γ ⊕ ℕ)`, and an erasing substitution is any `ℕ → List Γ`.

## Results

| Paper | Page | Lean declaration | Status |
| --- | --- | --- | --- |
| Theorem 2.5 (Angluin; Mansouri and Zilles) | 4 | `theorem_2_5` | proved; cited background |
| Remark 3.3 | 5 | `remark_3_3` | proved |
| Theorem 3.4 | 6, 16 | `theorem_3_4` | proved; needs `[Infinite X]` |
| Theorem 3.5 | 7 | `theorem_3_5` | proved; needs `[Infinite X]` |
| Theorem 3.6 | 7, 16–17 | `theorem_3_6`; witnesses `theorem_3_6_dyadic`, `theorem_3_6_coSingleton`, `theorem_3_6_coSingletonNat` | proved; separations are countable; printed certificate corrected |
| Theorem 3.7 | 8, 17 | `theorem_3_7` | proved; the binary non-identifiability conjunct assumes `Reidenbach2006` |
| Theorem 3.8 | 8, 17–18 | `theorem_3_8` | proved; the non-identifiability conjunct for alphabets of size 2, 3, 4 assumes `Reidenbach2006` and `Reidenbach2008` |
| Theorem 4.5 | 9, 19 | `theorem_4_5` | proved; needs `[Infinite X]` |
| Theorem 4.6 | 9, 19–20 | `theorem_4_6` | proved; reading of "realizable finite interaction" |
| Theorem 4.7 | 9, 20 | `theorem_4_7`; witness `theorem_4_7_coSingleton_withQueries` | proved without Theorem 3.7 |
| Theorem 5.2 (Li, Huang, Jiang, Gao) | 10 | `theorem_5_2` | proved; `GTD ≤ 1` for countable classes proved directly |
| Theorem 5.7 | 11, 22–25 | `theorem_5_7`; witnesses `theorem_5_7_coSingletonNat`, `proposition_C_1_witness`, `corollary_C_3` | proved |
| Theorem 5.8 | 11, 26–27 | `theorem_5_8`; witness `theorem_5_8_witness` | proved |
| Theorem 5.9 | 12, 27 | `theorem_5_9` | proved; needs `[Infinite X]` |
| Theorem 5.10 (i), (ii) | 12, 27–28 | `theorem_5_10_i`, `theorem_5_10_ii`; witness `theorem_5_10_ii_witness` | proved |
| Proposition B.1 | 20 | `proposition_B_1` | proved |
| Proposition B.2 | 21 | `proposition_B_2`, `proposition_B_2_witness` | proved |
| Proposition C.1 | 22 | `proposition_C_1`, `proposition_C_1_witness` | proved |
| Theorem C.2 | 23 | `theorem_C_2` | proved, including the counting bound `SNC⁺ ≥ n` |
| Corollary C.3 | 25 | `corollary_C_3` | proved |

The claim cards, with source assessments and component coverage, are in [`registry/papers/P44.json`](../../registry/papers/P44.json).

### Bridges to shared definitions

In [`Bridges.lean`](../GenLimit/Paper44_StableCertifiableGeneration/Bridges.lean), namespace `GenLimit.StableCertifiableGeneration`. The first seven are stated for `Generic.UUS` collections over countably infinite `X`:

| Bridge | Connects to |
| --- | --- |
| `limitGeneratable_iff_setGeneratableInLimit` | `Generic.SetGeneratableInLimit` |
| `limitGeneratable_iff_generatableInLimit` | `Generic.GeneratableInLimit` |
| `uniformlyGeneratableAt_iff_mGeneratable` | P16 `MGeneratable` |
| `uniformlyGeneratable_iff_generic` | `Generic.UniformlyGeneratable` |
| `identifiableInLimit_iff_extensionallyIdentifiable` | `Angluin.ExtensionallyIdentifiable` |
| `stablyGeneratable_range_iff_p05` | P05 `IsStableGenerator` with `SampleAllowingInfiniteCoverage` |
| `limitGeneratableWithQueries_iff_sourceSetQueryGeneratable` | P27 set-valued query generation |
| `signedVersionSpace_eq_feedbackVersionSpace` | P04 `feedbackVersionSpace` |
| `eraseSubst_eq_patterns_eval` | pattern evaluation of the shared library (by `rfl`) |

The repetition-allowing directions go through deduplicating the history.

## Proof files

All proofs are in [`Proofs/`](../GenLimit/Paper44_StableCertifiableGeneration/Proofs/); the Overview, Supporting and Bridges files are thin wrappers.

| File | Content |
| --- | --- |
| `Basic`, `Dimensions` | supports, enumerations, constant generators, uniform generation on repetition-free lists, `ℕ∞` unfolding of the dimensions |
| `StableWitness` | Theorem 3.4, including the phase construction for the only-if direction, and teaching sets imply stable and limit generation |
| `Certifiable` | Theorem 3.5, Remark 3.3, the implications of Theorem 3.6, the repaired certificate `thresholdCertificate`, and the counterexample `printed_threshold_certificate_unsound` |
| `Identification` | Theorem 2.5, identification implies stable generation, `ITD ≤ NCTD⁺` |
| `Separations` | dyadic collection, cofinite singletons, the cofinite-singleton collection with the full set, and `evenCoreClass` |
| `QueryFeedback` | answer-history lemmas, Theorems 4.5 and 4.6, Proposition B.1 |
| `MarkedDeletion` | Proposition B.2 |
| `LimitBridges` | deduplication and the bridges to shared definitions |
| `Teaching` | Theorem 5.2 (with `gtd_le_one_of_countable`), the chain of Theorem 5.7, Theorem 5.9 |
| `TwoBlock`, `OddTail`, `MarkerClass`, `TaggedUnion` | Theorem 5.8, Proposition C.1, Theorem C.2, Corollary C.3 |
| `Regular` | Theorem 5.10 with explicit DFAs |
| `Patterns`, `PatternStable` | Theorem 3.7 generation parts and Theorem 3.8 stable and non-uniform parts |
| `Reidenbach` | the two cited results as propositions, Angluin's direction, and the variable-free transfer |
| `Figure1Proof` | Theorem 4.7 |

The definitions are in `Definitions`, `TeachingDimensions`, `QueryFeedback`, `Figure1`, `Examples`, and `PatternLanguages`. [`Probes.lean`](../GenLimit/Paper44_StableCertifiableGeneration/Probes.lean) contains non-vacuity checks and the counterexamples showing that `[Infinite X]` cannot be dropped.

## Printed errors and corrections

1. **Theorem 3.6, uniform implies certifiable.** The printed certificate `c(σ) = 1` iff `|σ| ≥ i` is unsound on sequences with repetitions, since Definition 3.2 quantifies over all `σ ∈ X*`. The counterexample `printed_threshold_certificate_unsound` (in `Proofs/Certifiable.lean`) takes `{ℕ ∖ {0}}` and the generator that outputs `ℕ ∖ {0}` on repetition-free input and `ℕ` otherwise. It is 2-uniform, but the length-2 certificate accepts `[1, 1]`. The repaired certificate `thresholdCertificate` (repetition-free and length at least `i`) is used in `certifiable_of_uniformAt`. The statement of Theorem 3.6 is unaffected.
2. **Degenerate domains.** Theorems 3.4, 3.5, 4.5–4.7, 5.7, 5.9, Proposition B.1 and the bridges need an infinite domain, because `B_X = ∅` for finite `X`. The probe `Probes.theorem_3_4_needs_infinite_domain` shows that Theorem 3.4 fails over `Unit` with the empty collection, and `Probes.identification_not_stable_over_unit` does the same for the identification arrow of Figure 1.
3. **Definition 2.3.** The codomain `A : X* → L` has no inhabitant when `L = ∅`; Lean uses `Set X`. The two agree for nonempty `L`.
4. **Definition 4.3.** "Realizable finite interaction" is undefined in the paper. Lean reads it as an interaction produced by the generator on an enumeration of some target in the collection. The proof of Theorem 4.6 also works for the broader reading.
5. **Theorem 3.8.** The paper states without proof that Reidenbach's non-identifiability argument survives the removal of variable-free patterns. The transfer does hold: if a language in the full class has no finite tell-tale there, it is infinite and also has none in the class without variable-free patterns, whose languages are exactly the infinite ones of the full class. Only Reidenbach's theorem itself remains cited.
6. **Citations proved directly.** Theorem 4.7 does not use Theorem 3.7: the uniform-but-not-identifiable witness is `evenCoreClass` (the collection of `ℕ` together with the languages made of the even numbers and finitely many odd ones). The cited bound "GTD ≤ 1 for countable classes" in Theorem 5.2 is proved directly by Venn regions (`gtd_le_one_of_countable`).
7. **Text extraction.** The plain-text extraction of Theorem 5.10 shows `2ℓ` and `2n` in place of `2^ℓ` and `2^{n^{|F|}}`. The PDF has the right exponents; this is not a paper error.
8. **Minor slips.** Definition 4.1 (p. 8) is labelled "([CP25])" although the preceding sentence attributes the set-output version to Hanneke et al. [HKMV26]. The proof sketch of Theorem 5.10 (p. 12) writes `l` for `ℓ` (`|w| < l`, `2^l − 1`). The proof of Theorem 5.9 (p. 27) writes "GTD(L) = SGTD(L) = SNC⁺(L) = CGTD(L) ≤ 1"; the chain of Theorem 5.7 gives only that each is at most 1.

Two proofs are formalized in full rather than cited: the phase construction for the only-if direction of Theorem 3.4, and the counting bound of Theorem C.2.

## Cited results taken as hypotheses

- `Reidenbach2006 Γ` (D. Reidenbach, *A non-learnable class of E-pattern languages*, Theoretical Computer Science 350(1):91–102, 2006): if `|Γ| = 2`, some terminal-free E-pattern language has no finite tell-tale within the class of terminal-free E-pattern languages. Hypothesis of `theorem_3_7` and `theorem_3_8`.
- `Reidenbach2008 Γ` (D. Reidenbach, *Discontinuities in pattern inference*, Theoretical Computer Science 397(1):166–193, 2008): if `|Γ| = 3` or `4`, some E-pattern language has no finite tell-tale within the class of all E-pattern languages, variable-free patterns included (`ePFullClass`). Hypothesis of `theorem_3_8`.
- Both are stated as failures of Angluin's tell-tale condition, the form in which they are proved. Non-identifiability then follows from Angluin's direction (`not_identifiable_of_no_tellTale`). The paper's remark that the 2008 argument survives removing variable-free patterns is proved as `ePClass_not_identifiable_of_full`.
- The conjuncts that do not depend on the cited results are also packaged without hypotheses as `eTFPClass_certifiable_uniform_two_not_one` and `ePClass_stable_not_uniform` in `Proofs/PatternSummary.lean`.
