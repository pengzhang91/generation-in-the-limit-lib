# Language Identification with Succinct Machine-Independent Traces

Moses Charikar, Jon Kleinberg, and Chirag Pabbaraju. [arXiv:2607.12443v1](https://arxiv.org/abs/2607.12443v1) (14 July 2026; COLT 2026, PMLR vol. 336, pp. 1–21). The library registers this paper as P36 [CKP 26a]. Its companion paper on terminal colors, *Globally Consistent Coloring Schemes for Language Identification* [CKP 26b], is #37.

Every numbered result is formalized and proved with no `sorry`, and every theorem depends only on `propext`, `Classical.choice` and `Quot.sound` ([`Audit.lean`](../GenLimit/Paper36_SuccinctTraces/Audit.lean)). Two printed claims are false as printed and are recorded with a Lean refutation and a corrected statement: the last sentence of Appendix B.1, and Lemma 4 read without footnote 2. Theorem 5 is trivial as printed (see the Level 1 decisions below). Nothing is assumed: the results the paper cites (Angluin 1980, Gold 1967, CPT25 Theorem 2 and Remark 3) are proved or reused from P00, P00A and P14.

From GenLimitLean, build this development with

```sh
lake build GenLimit.Paper36_SuccinctTraces
lake env lean GenLimit/Paper36_SuccinctTraces/Audit.lean
```

Page numbers are the printed ones, which equal the PDF pages of arXiv v1. Main results are in the namespace `GenLimit.SuccinctTraces.Results` ([`Results/Overview.lean`](../GenLimit/Paper36_SuccinctTraces/Results/Overview.lean)). Supporting results are in the same namespace ([`Results/Supporting.lean`](../GenLimit/Paper36_SuccinctTraces/Results/Supporting.lean)). The definitions are in `GenLimit.SuccinctTraces`: the model in [`Definitions.lean`](../GenLimit/Paper36_SuccinctTraces/Definitions.lean), the explicit colorings (4)–(7), (8)–(13) and (16)–(20) in [`Colorings.lean`](../GenLimit/Paper36_SuccinctTraces/Colorings.lean), and the example collections and automata in [`Examples.lean`](../GenLimit/Paper36_SuccinctTraces/Examples.lean).

## Conventions

- **Alphabet and strings.** The alphabet is a type `σ`; strings are `List σ`, and a language is a `Set (List σ)`. "Alphabet of size `k`" is `[Fintype σ]` with `k = Fintype.card σ`. Finiteness is assumed exactly where a statement uses it.
- **Collections.** A countable collection `L₁, L₂, …` is an indexed family `F : Generic.LanguageFamily (List σ) = ℕ → Set (List σ)`. Repeated languages are allowed, as in P00A and P14, so a finite collection repeats an entry. Lemmas 2 and 9 and Proposition 8 need no enumeration and use a set of languages `C`, which may be uncountable.
- **Trace colorings (p. 3, equation (1)).** A palette is a type `P`; the paper's palette `{1, …, m}` is `Fin m`, with colors shifted down by one, and two colors are `Bool`. A family `{c_L}` is a `ColoringScheme σ P = Set (List σ) → List σ → P`: the color of a prefix depends on the language and the string only, never on an automaton ("machine-independent"), and two indices of the same language get the same coloring. The color trace is `trace c x = x.inits.map c`, the colors of all `|x| + 1` prefixes.
- **Presentations and time (p. 1, footnote 1).** A presentation of `K` is a stream with range exactly `K` (Core's `Generic.Presents`), repetitions allowed. The learner sees the pairs `(x_t, trace_{c_K}(x_t))`; `textPrefix s t` is the history of the first `t` pairs, so Lean time `t` is the paper's time `t`.
- **Success (p. 1).** Identification is semantic: from some time on, every guessed index `i_t` has `F i_t = K` (`IdentifiesWithTraces`). The bridge `identifiableWithTraces_iff_semanticallyInferrable` shows this is P00A's `SemanticallyInferrable` of the annotated family, whose success notion uses one fixed index; the two agree because learners need not be computable.
- **Nonempty languages (footnote 2, p. 4).** The paper assumes every language is nonempty. Lean adds nonemptiness exactly where it is needed: Lemma 2, Lemma 4 (upper bound) and Lemma 9. Theorems 1 and 3 hold without it, so the Lean versions are stronger. For Lemma 9 nonemptiness is implied by the length hypothesis; it is kept because the paper prints it.
- **"Succinct".** Palette sizes depend only on the alphabet: `Fin (k + 1)` (Lemma 2, Theorem 3, Lemma 4), `Bool` (Theorem 5, Proposition 6), and `Fin (robustPaletteSize ℓ k)` with `robustPaletteSize ℓ k = max (8ℓ + 4) (8k^{2ℓ+1})` (Lemma 9). Lower bounds quantify over every finite palette type `P` and bound `Fintype.card P`.
- **Automata (Definition 12, p. 19).** A DFA is Mathlib's `DFA σ Q`. `FinDFA σ` bundles it with a finite state type, so that a collection of automata may have different state sets. Liveness, reachability, `liveReachableCount` and the state color trace (equation (2)) are defined on `FinDFA`. Regularity is Mathlib's `Language.IsRegular`.
- **Corrupted traces (Section 3.1, p. 10).** `traceDist` is the Hamming distance of two lists, counted over common positions; it is only used for lists of equal length. `IsCorruptedPresentation ℓ c K s` asks that the strings of `s` present `K` and that each observed trace has the true length and is within distance `ℓ` of the true trace. The corruption may differ between repeated occurrences of a string (see the Level 1 decisions).

## Results

| Paper | Page | Lean declaration | Status |
| --- | --- | --- | --- |
| Theorem 1 | 4 (proof 15–16) | `theorem_1` | proved; P00A's semantic Angluin theorem on the annotated family; no nonemptiness needed |
| Lemma 2 (Coloring Lemma) | 4 (proof 9–10) | `lemma_2`; `lemma_2_explicit` (Supporting) | proved, for the explicit collection-independent coloring (6) |
| Theorem 3 | 4 | `theorem_3`; `theorem_3_uniform` (Supporting) | proved; empty languages allowed; trivial as printed (`∀ C ∃ c`): a two-valued length code with finite tell-tales identifies every countable collection over a finite alphabet (audit Probe 2); the content is collection-independence, `theorem_3_uniform` |
| Lemma 4 (State Coloring Lemma) | 5 (proof 11–12) | `lemma_4`; `lemma_4_explicit`, `lemma_4_lower_witness` (Supporting) | proved, both bounds, with nonempty languages |
| Theorem 5 | 5 (proof 12–13) | `theorem_5` | proved by the length code; trivial as printed (Level 1 decision 1) |
| Proposition 6 | 7 | `proposition_6` | proved |
| Example 1 | 8 | `example_1`; `exampleOne_chain`, `exampleOne_trace`, `exampleOne_regular_infinite` (Supporting) | proved |
| Observation 7 | 9 | `observation_7` (Supporting) | proved |
| Colors of (6) lie in `{1, …, k + 1}` | 9 | `paperColorValue_bounds` (Supporting) | proved |
| Proposition 8 | 10 | `proposition_8`; `proposition_8_witness` (Supporting) | proved |
| Lemma 9 (Robust Coloring Lemma) | 11 (proof 17–18) | `lemma_9`; `lemma_9_explicit` (Supporting) | proved; the printed proof has a typo in Subcase 2b (printed errors, item 3) |
| Remark 10 | 16 | `remark_10` (Supporting) | proved |
| Equation (12) and the line after (13) | 17 | `robustColorValue_bounds` (Supporting) | proved, for every `k` |
| Observation 11 | 18 | `observation_11` (Supporting) | proved |
| Definition 12 | 19 | `FinDFA`, `FinDFA.language` (Definitions) | definition |
| Appendix B.1, equations (16)–(20) | 19 | `robustStateColoring_eval` (Supporting) | proved |
| Appendix B.1, last sentence | 19 | `section_B_1_corrected` (Supporting); `Probes.section_B_1_literal_false` | false as printed; corrected statement proved, literal statement refuted |
| Claim 13 | 20 | `claim_13` | proved, with an extra long-string conjunct (Level 1 decision 3) |
| Lemma 14 | 20–21 | `lemma_14` (Supporting) | proved, with exactly `n + k` live reachable states |
| Lemma 4 without footnote 2 | 4–5 | `Probes.lemma_4_needs_nonempty` | false; the registered Lemma 4 has nonempty languages |

Unnumbered claims that are formalized:

| Paper | Page | Lean declaration | Status |
| --- | --- | --- | --- |
| One color carries no trace information | 5 | `Bridges.identifiableWithTraces_subsingleton_iff`; `identifiableWithTraces_of_subsingleton` (Supporting) | proved |
| Two colors are optimal for Theorem 5 (Gold) | 5 | `two_colors_optimal_regular`, `gold_superfinite_two_colors` (Supporting) | proved, through Example 1 and through P00's superfinite theorem |
| State color traces coarsen P26's traces | 5 | `Bridges.dfaStateTrace_ofBinaryDFA`, `Bridges.dfaStateTrace_ofBinaryDFA_id` | proved, for P26's binary DFAs |
| `k`-list identifiable implies identifiable with `k` colors | 6–7 | `Bridges.identifiableWithTraces_of_listIdentifiable` | proved, through P14's Theorem 2 |
| The cofinite collection is not `k`-list identifiable (CPT25, Remark 3) | 7 | `Bridges.cofinite_not_listIdentifiable` | proved |
| The cofinite collection is identifiable with the accept-reject coloring | 7 | `cofinite_identifiable_acceptReject`, `cofinite_rejectExtendable` (Supporting) | proved |
| Finite collections need no traces (Angluin 1980) | 10 | `finite_identifiable_oneColor` (Supporting) | proved |
| Tell-tales plus trace distance more than `2ℓ` suffice for `ℓ`-corrupted traces | 10 | `corrupted_sufficient` (Supporting) | proved, against per-occurrence corruption |
| Lemma 9's colorings identify every collection from `ℓ`-corrupted traces | 11 | `corrupted_identification` (Supporting) | proved; the paper's argument needs tell-tales for sublanguages of short strings (printed errors, item 6) |
| Theorem 3's colorings do not depend on the collection | 13–14 | `theorem_3_uniform` (Supporting) | proved |

The steps of the proofs are also stated in `Results/Supporting.lean`: both directions of Theorem 1 (`identifiable_of_traceTellTaleCondition`, hypothesis-free, and `traceTellTaleCondition_of_identifiable`), the passage to Remark 10's condition (`traceTellTaleCondition_later`), Proposition 6's mechanism (`rejectExtendable_traceTellTaleCondition`), Example 1's facts (`exampleOne_prefixClosed`, `exampleOne_condition_fails`, `exampleOne_not_identifiable`), the agreement of the state coloring (7) with the trace coloring (6) (`paperStateColoring_eval`, `paperColoring_eq_of_eval_eq`, `stateTrace_paperStateColoring`) and Lemma 4's witnesses (`lowerBoundFinDFA_language`, `lowerBoundFinDFA_nonempty`).

The claim cards, with source assessments, are in [`registry/papers/P36.json`](../../registry/papers/P36.json).

## Level 1 decisions (9 December 2026)

1. **Theorem 5 is trivial as printed.** The length code `c_L(w) = [|w| = m(L)]`, where `m(L)` is the least index of `L` in the family, identifies every countable collection of infinite languages over a finite alphabet (with finite tell-tales, every countable collection over a finite alphabet; and the length code is a two-color state coloring of a DFA for each language, a product with a saturating length counter, so the state-coloring reading is trivial too; audit Probes 2 and 4): the trace of any string of length at least `m(K)` has its first `1` at position `m(K)`, and the learner outputs the position of the first `1` it has seen. Regularity is never used. `theorem_5` keeps the printed statement, including the unused hypothesis `hreg`, and is proved this way (`lengthCode_identifiable` in `Proofs/LengthCode.lean`); its docstring says so. The paper's own route (state colorings on automata given more and more live reachable states) is not needed; its key lemma is formalized separately as `lemma_14`, with the exact count `n + k`.
2. **Per-occurrence corruption.** The paper writes a corrupted trace as a function of the string, which reads as one fixed corruption per string. In Lean a repeated string may carry a fresh corruption at each occurrence. This adversary is stronger than the paper's, and every corrupted-trace result is a positive identification result, so each Lean statement implies the paper's reading. It is kept.
3. **Claim 13 carries an extra conjunct.** `claim_13` also asserts that every language of the witness collection has a string of length at least `2ℓ`. This strengthens the printed claim and shows that the lower bound is not an artifact of the missing hypothesis of Appendix B.1: under that hypothesis the condition is satisfiable (`section_B_1_corrected`).

## Bridges to shared definitions

In [`Bridges.lean`](../GenLimit/Paper36_SuccinctTraces/Bridges.lean), namespace `GenLimit.SuccinctTraces.Bridges`:

| Bridge | Connects to |
| --- | --- |
| `identifiableWithTraces_iff_semanticallyInferrable` | P00A `Angluin.SemanticallyInferrable` of the annotated family `{(x, trace_{c_L}(x)) : x ∈ L}`, by least-index normalization (`canonicalIndex`, the library's `Support.leastEquivalentIndex`) |
| `traceTellTaleCondition_iff_conditionTwo` | P00A `Angluin.ConditionTwo` of the annotated family; Theorem 1 is then `Angluin.semanticallyInferrable_iff_conditionTwo` |
| `identifiableWithTraces_subsingleton_iff` | P00A semantic identification of the family itself: one color carries no information |
| `unary_oneColor_iff_gold` | P00 `Gold.Text.IdentifiableWith`: over a one-letter alphabet, one-color identification is Gold's text identification of the lengths |
| `identifiableWithTraces_of_listIdentifiable` | P14 `ListIdentification.ListIdentifiable`, through `listIdentifiable_iff_stratification` |
| `cofinite_not_listIdentifiable` | P14 `ListIdentification.ListIdentifiable`: CPT25's Remark 3 |
| `dfaStateTrace_ofBinaryDFA`, `dfaStateTrace_ofBinaryDFA_id` | P26 `ComputationalTrace.BinaryDFA.trace`: the identity state coloring is P26's trace, and any state coloring coarsens it |
| `editScript_traceDist` | P26 `ComputationalTrace.EditScript`: two traces of equal length at Hamming distance `d` are related by an edit script of cost `d` |

## Proof files

All proofs are in [`Proofs/`](../GenLimit/Paper36_SuccinctTraces/Proofs/); `Results/Overview.lean` and most of `Results/Supporting.lean` are thin wrappers.

| File | Content |
| --- | --- |
| `Basic` | traces as lists indexed by prefix length; the trace distance (symmetry, triangle inequality, windows of agreement and disagreement); presentations and least indices through the library |
| `LengthCode` | Theorem 5 by the length code |
| `LeastIndex` | Remark 10 and the corrupted-trace sufficient condition, by least-index learners |
| `ColoringLemma` | Observation 7, the palette bound, Lemma 2 for the coloring (6) |
| `RobustColoring` | Observation 11, equation (12), Lemma 9 for the coloring (13), the corrupted-trace tell-tales of p. 11 |
| `StateColorings` | the state colorings (7) and (20) agree with the trace colorings (6) and (13) along runs; Lemma 4's lower bound |
| `AcceptReject` | Proposition 6, Example 1, the cofinite collection, finite collections |
| `Proposition8` | Proposition 8 (two colors fail on `{ε}, {ε,0}, {ε,1}, {ε,0,1}, {ε,0,1,01}`) |
| `Claim13` | Claim 13: Myhill–Nerode automata of `{s₁, …, s_i}Σ*`, whose accepting sinks need pairwise distinct colors |
| `Lemma14` | Lemma 14: split one transition at the first repeated state of a long accepted run; the new state copies the old target, and the count of live reachable states grows by exactly one |
| `ListIdentification` | P14 stratification to `k` colors; CPT25's Remark 3 by a diagonal argument over `k + 1` nested cofinite languages |

Two general files are new under [`GenLimit/Support/`](../GenLimit/Support/):

| File | Content |
| --- | --- |
| `StringLanguages` | `StringLanguages.inits_eq_map_take`; over a finite alphabet, `exists_mem_length_ge` (an infinite language has arbitrarily long strings) and `finite_of_forall_length_lt`; a language decided by its first `n` letters has finitely many left quotients and is regular (`prefix_iff_take_eq`, `finite_range_leftQuotient_of_take`, `isRegular_of_take`) |
| `LeastPassingIndex` | `LeastPassing.leastPassing` and `LeastPassing.eventually_leastPassing_eq`: the least index passing a test converges when the target index eventually always passes and every smaller index eventually always fails |

The development reuses `Support.leastEquivalentIndex` (least indices), `Generic.streamIn_of_presents`, `Generic.eventually_mem_sample_of_presents` and `Support.finite_eventually_subset_sample` (presentations).

[`Probes.lean`](../GenLimit/Paper36_SuccinctTraces/Probes.lean) contains non-vacuity checks: the shape of traces; the coloring (6) gives `ε` the top color `3` in `{0,1}*` and the bottom color `1` in `{ε}`, so it separates them at `ε`, while one color separates nothing; a one-language family is identifiable with any coloring, and a constant learner fails on `{ε}, {1}*`; an exact annotated presentation is `ℓ`-corrupted; Example 1's chain and Lemma 4's automata on short strings; and the two refutations below.

## Printed errors and corrections

1. **Appendix B.1, last sentence (p. 19).** "For any `M, M′ ∈ C` satisfying `L(M) ⊊ L(M′)`, there exists an `x ∈ L(M)` for which `d(trace_{c_M}(x), trace_{c_{M′}}(x)) > 2ℓ`." This is false as printed: it drops Lemma 9's hypothesis that `L(M)` contains a string of length at least `2ℓ`. For `L(M) = {ε} ⊊ L(M′) = {1}*` the only trace has length one, so the distance is at most `1 ≤ 2ℓ` for every pair of state colorings (`Probes.section_B_1_literal_false`, any `ℓ > 0`, any palette). The corrected statement, with the hypothesis, is proved as `section_B_1_corrected`. The final claim of B.1 (identification from `ℓ`-corrupted state traces) is still true, through tell-tales (item 6). The same slip appears on p. 11 ("trace coloring functions that always satisfy (2)"). The refutation is not counted as coverage.
2. **Lemma 4 without footnote 2 (pp. 4–5).** Lemma 4 is stated for "an automata collection" and does not restate nonemptiness; footnote 2 (p. 4) assumes it for language collections. Read without it, the upper bound is false: for `L(M₀) = ∅ ⊊ L(M₁) = {1}*` no state colorings separate the pair, since `L(M₀)` has no string (`Probes.lemma_4_needs_nonempty`). Lemma 4's proof reduces to Lemma 2, whose proof uses nonemptiness explicitly (p. 9), so this is footnote 2's standing convention extended to automata. The registered `lemma_4` assumes nonempty languages. The refutation is not counted as coverage.
3. **Lemma 9's proof, Subcase 2b (p. 18).** The proof says the suffix `y` satisfies "`w_{0:n−i} y ∉ Pref(L)` but `w_{0:n−i} y ∉ Pref(L′)`"; the second `∉` should be `∈` (since `z = w a t ∈ L′`). The subcase also never names the string `x`: it is `x = w t′` for any `t′` with `w t′ ∈ L`. In Case 1 the proof says `c_L(x) < c_{L′}(x)` "for every `x ∈ L`", but it needs this for every prefix of `x`, that is, for every `x ∈ Pref(L)`, which is what Observation 11 gives. The statement of Lemma 9 is correct; `robustColoring_distinguishes` in `Proofs/RobustColoring.lean` follows the corrected argument.
4. **Equation (12) (p. 17).** The derivation of the palette bound uses `k ≥ 1` at one intermediate step. The bound holds for every `k`: for `k = 0` each of the four counts is at most `1`, so every color is at most `3 ≤ 8ℓ + 4` (`robustColorValue_bounds`).
5. **Claim 13's proof, equation (22) (p. 20).** A string of `L(M_i)` is accepted as soon as its first `2ℓ − 1` letters form some `s_j`, so the run is in `q_F` after `2ℓ − 1` letters: the prefix tree contributes `2ℓ − 1` states before `q_F` (including `q₀`), not `2ℓ` as (22) shows. The conclusion is unaffected, since two traces then agree outside the first `2ℓ − 1 ≤ 2ℓ` positions when the sink colors agree (`traceDist_trace_le_of_agree`).
6. **Corrupted identification (p. 11).** "This will guarantee identifiability with corrupted traces having at most `ℓ` corruptions" does not follow from Lemma 9 alone, which says nothing about sublanguages all of whose strings are shorter than `2ℓ`. Tell-tales close the gap: the tell-tale of `L` is one string of `L` of length at least `2ℓ` if there is one, and all of `L` otherwise (then `L` is finite). `corrupted_identification` is proved this way for every countable collection (`robustColoring_corruptedCondition`).
7. **Theorem 5 (p. 5).** True, but trivial as printed; see Level 1 decision 1.
8. **Example 1 (p. 8), cosmetic.** The text says "x ∈ L_i" where it should say `x ∈ L_j`.
9. **The cofinite example (p. 7), cosmetic.** It needs Σ ≠ ∅; the Lean has `[Nonempty σ]`.

No other printed numbered statement is false.

### Modelling choices recorded for review

- **Theorem 1** assumes `[Finite σ] [Finite P]`, which P00A's "only if" direction needs for a countable universe; the paper's alphabet and palette are finite (a countable alphabet and palette suffice; audit Probe 1). The "if" direction (`identifiable_of_traceTellTaleCondition`) has no hypotheses.
- **Theorem 5** with repeated languages: the coloring is a function of the language, so two indices of the same language get the same coloring. The length code handles this through least indices (`leastIndexOf`).
- **Proposition 8**: "must use 3 colors" is read as `3 ≤ Fintype.card P`. This is equivalent to "the colorings take at least 3 values", by restricting to the image.
- **Claim 13**: "requires a palette of size `N`" is read as `N ≤ Fintype.card P`. The witnesses are Myhill–Nerode automata for `{s₁, …, s_i}Σ*`, not prefix trees; the languages are the printed ones.
- **Lemma 4**'s lower bound uses the chain `{ε} ⊊ {1}* ⊊ {1,2}* ⊊ …` of the paper, over `Fin k`; unreachable states are colored by (7) as well, and traces never visit them.
- **State colorings coarsen P26's traces** only for P26's binary DFAs, which are P26's finite-automaton model.

## Cited external results

All are proved, none assumed:

| Cited result | Where | Lean |
| --- | --- | --- |
| Angluin 1980, tell-tale characterization (non-effective) | pp. 4, 10, 15 | P00A `Angluin.semanticallyInferrable_iff_conditionTwo`, through the annotated-family bridges |
| Angluin 1980, finite collections are identifiable | p. 10 | `finite_identifiable_oneColor` |
| Gold 1967, simple regular collections are not identifiable | p. 5 | Example 1 with one color (`two_colors_optimal_regular`); P00 `Gold.Text.superfinite_not_identifiableWith` (`gold_superfinite_two_colors`) |
| CPT25, Theorem 2 (`k`-list identifiable iff a union of `k` identifiable collections) | pp. 6–7 | P14 `ListIdentification.listIdentifiable_iff_stratification` |
| CPT25, Remark 3 (the cofinite collection is not `k`-list identifiable) | p. 7 | `Bridges.cofinite_not_listIdentifiable` (not in P14; proved here) |
| DFA (Sipser; Hopcroft, Motwani and Ullman) | p. 19 | Mathlib `DFA` |

## Not formalized

- p. 3, "there is an algorithm `A` such that for any collection … there exists a choice of trace colorings for which `A` identifies": informal; the algorithm of Theorem 1 depends on the collection. The closest faithful content is `theorem_3_uniform`.
- Section 5's question about a constant palette: for collection-dependent colorings it is answered by two colors (audit Probe 2), so it is not a result of the paper.
- p. 6, implementability (membership oracles, access to every `c_L`): the paper is information-theoretic, and learners are arbitrary functions.
- The comparison with Bhattamishra, Hahn and Kanade (2026) on p. 6 is prose. The comparison with P26 on p. 5 is formalized only for P26's binary DFAs (bridges above).
- The Conclusion's announced results of [CKP 26b] (two terminal colors for all collections of infinite languages; non-constructive collection-independent colorings) belong to #37; its open problems are not results.
- "Machine-independent" and "succinct" are design properties, captured by the type `ColoringScheme` and by the palette types (see Conventions).
