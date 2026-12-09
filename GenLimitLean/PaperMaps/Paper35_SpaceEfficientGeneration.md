# Space-Efficient Language Generation in the Limit

Nicolas Flammarion, Chirag Pabbaraju, Hristo Papazov, Miltiadis Stouras, and Ola Svensson. [arXiv:2606.25777v1](https://arxiv.org/abs/2606.25777v1) (24 June 2026, cs.DS). The library registers this paper as P35 [FPPSS 26].

Every numbered result has a Lean counterpart, proved with no `sorry`, and every theorem depends only on `propext`, `Classical.choice` and `Quot.sound` ([`Audit.lean`](../GenLimit/Paper35_SpaceEfficientGeneration/Audit.lean)). Nothing is assumed: the results the paper cites (Kushilevitz 1997, Gawrychowski–Jeż–Maletti 2011, Kalavasis–Mehrotra–Velegkas 2024, Angluin 1980) are proved here or reused from P04, P05 and P16. **Lemma 12 is false as printed**; it is recorded with a Lean refutation, and the integer form its proof gives is proved. **Memory is modelled as the states kept between symbols** (Level 1 decision 1 below): the lower bounds are therefore at least as strong as the paper's, but the upper bounds do not bound the scratch space of a step, and Proposition 6 appears only as correctness plus a recursion-depth bound.

From GenLimitLean, build this development with

```sh
lake build GenLimit.Paper35_SpaceEfficientGeneration
lake env lean GenLimit/Paper35_SpaceEfficientGeneration/Audit.lean
```

Page numbers are the printed ones, which equal the PDF pages of arXiv v1. Main results are in the namespace `GenLimit.SpaceEfficientGeneration.Results` ([`Results/Overview.lean`](../GenLimit/Paper35_SpaceEfficientGeneration/Results/Overview.lean)). Supporting results are in the same namespace ([`Results/Supporting.lean`](../GenLimit/Paper35_SpaceEfficientGeneration/Results/Supporting.lean)). The definitions are in `GenLimit.SpaceEfficientGeneration`: the model, the orders, Algorithm 1, the traversal and `INDEX_n` protocols in [`Definitions.lean`](../GenLimit/Paper35_SpaceEfficientGeneration/Definitions.lean), and the small automata and the reduction languages of Lemma 12 in [`Examples.lean`](../GenLimit/Paper35_SpaceEfficientGeneration/Examples.lean).

## Level 1 decisions (9 December 2026)

1. **The memory model.** "Uses `m` bits" means at most `2^m` persistent states between symbols: `StreamingLearner.UsesAtMostBits m` is `Fintype.card Mem ≤ 2 ^ m`. Transitions, scratch space and computability are free: a transition `Mem → σ → Mem` may be any function. Consequences:
   - The lower bounds (Lemma 12, Theorem 4) are at least as strong as the paper's. A machine with `m` bits of working memory has at most `2^m` persistent states between symbols, up to the `O(log m)` bits of head positions and finite control, and the paper's own proof uses exactly the memory state that Alice sends to Bob (p. 12).
   - The upper bounds (Theorems 3 and 10, exponential-space identification, the unary identifier, the full-breadth variant) are weaker than the paper's: a learner that needs much scratch space for one transition would pass. Their claim cards are partial, with the working-memory component uncovered.
   - Proposition 6 appears only as correctness of Algorithm 1 plus `pathFrames ℓ ≤ ⌈log₂ ℓ⌉ + 1`, the number of frames of the Savitch-style search alive at once.
2. **The exponential-space budget is tightened.** The paper's `exp(s, k)` was first read as `2^{O(s (k+1))}`. `exponential_space_identification` uses `(k + 1)^{c s}` instead, which matches the `k^{Ω(s)}` lower bound of Theorem 4 at `ε = 1`. It is proved with `c = 8`.
3. **Explicit constants.** Theorem 3 and the unary identifier are proved with `c = 9` (and `C = 2` for the gap of Theorem 3); Theorem 10 and the full-breadth variant with `c = 4`; Theorem 4 with `c = 1/4` and `s₀(ε) = ⌈20/ε⌉`. Theorem 3 at `k = 1` goes through the unary identifier, since Theorem 10's learner has gap `2s − 1` there.
4. **Theorem 4 is read with `ε ∈ (0, 1]`**, and `s ≥ s₀(ε)` with `s₀` independent of `k` (printed errors, item 5).
5. **Lemma 12 is registered in the integer form its proof gives**, next to the refutation of the printed statement (printed errors, item 1).

## Conventions

- **Alphabet.** `σ : Type u` with `[Fintype σ] [DecidableEq σ]`, so `k = Fintype.card σ`. Upper bounds add `[Nonempty σ]`; lower bounds assume `k ≥ 2`, which the paper's reduction also needs (it uses the symbols `0` and `1`). The reduction languages are built over `Fin k` and transported along `σ ≃ Fin k` (`Proofs/Transport.lean`).
- **Automata and `C_{s,k}` (Definition 1).** Mathlib's `DFA σ Q` is Definition 1 exactly (total transition function, `eval = foldl`). `langOf M` is `M.accepts` as a `Set (List σ)`. `DFAAtMost s L` holds when some DFA on `Fin n` with `n ≤ s` recognizes `L`, and `dfaClass σ s` is `C_{s,k}`. A `FinDFA σ` is a DFA on `Fin size`, the type of hypotheses.
- **Learners (Definition 2).** `StreamingLearner σ Mem` has `init`, `readSymbol : Mem → σ → Mem`, `endOfString : Mem → Mem` and `hypothesis : Mem → FinDFA σ`. It reads each string symbol by symbol and then a delimiter; its whole state between symbols is `m : Mem`. `memoryAt stream t` is the memory after `t` strings and `hypLang stream t` is `L(A(t))`. Learners are deterministic, as in the paper. Upper bounds choose one learner for each `σ` and `s`; the paper's learner is one algorithm that receives `s`, which is stronger only in uniformity, a computability notion the model does not see.
- **Input.** A presentation is a stream with range exactly `K` (Core's `Generic.Presents`): any surjective enumeration, repetitions allowed. `K = ∅ ∈ C_{s,k}` has no presentation, so it is vacuous, as in the paper.
- **Objectives.** Gaps are `Set.encard`, so an infinite gap is `⊤`. `GeneratesWithGap C Δ`: eventually `L(A(t)) ⊆ K` and `|K \ L(A(t))| ≤ Δ` (Definition 2). `GeneratesWithSymmDiff C Δ`: eventually `|L(A(t)) △ K| ≤ Δ` (footnote 5). `GeneratesOmittingOnlyShort C n`: eventually `L(A(t)) ⊆ K` and every omitted string has length at most `n`. `CoversWithShortHallucinations C n`: the full-breadth variant. `IdentifiesInLimit C`: eventually `L(A(t)) = K`.
- **The orders.** `Prec1 A B` is `A ⊂ B` (equation (1)); `Prec2 A B` is `|A \ B| < ∞` and `|A \ B| < |B \ A|` in `ℕ∞` (equation (3)). `IsTopologicallySorted r langs` asks `i < j` whenever `r (langs i) (langs j)`.
- **Algorithm 1.** `rank r S a` is the longest chain below `a` through `S` (equation (2)); `pathCheck`, `computeRank`, `rankListing` and `rankIteration` follow Algorithm 1, with the base case fixed (printed errors, item 7). `pathFrames ℓ` counts the frames of the search alive at once.
- **`poly`, `exp`, `O` and `Ω`** are rendered with explicit constants: `poly(s, k)` bits is `c (s (k + 1))^c`, `O(k^{2s−2})` is `C k^{2s−2}`, `exp(s, k)` is `(k + 1)^{c s}`, and `k^{Ω(εs)}` is `k^{cεs}` for an absolute `c > 0` and `s ≥ s₀(ε)`. Real exponents use `Real.rpow`.

## Results

| Paper | Page | Lean declaration | Status |
| --- | --- | --- | --- |
| Theorem 3 | 4 | `theorem_3` | proved, `c = 9`, `C = 2`; memory model of decision 1 |
| Theorem 4 | 4, 13, 24–25 | `theorem_4`, `theorem_4_symmDiff` | proved for `ε ∈ (0, 1]`, `c = 1/4`, `s₀ = ⌈20/ε⌉`; both objectives |
| Observation 5 | 6 | `observation_5` (Supporting) | proved |
| Proposition 6, Algorithm 1 | 7 (proof 19–20) | `proposition_6_path`, `proposition_6_computeRank`, `proposition_6_rankListing`, `proposition_6_frames` (Supporting) | correctness and recursion depth proved; the space claim is a cost model (decision 1); Algorithm 1's base case fixed |
| Proposition 7 | 9 (proof 20–21) | `proposition_7` (Supporting) | proved, for arbitrary sets |
| Proposition 8, `SpaceEfficientTraversal` | 8–9 | `proposition_8`, `traversalLearner_card` (Supporting); `Bridges.traversalLearner_memoryAt` | proved on P31's last-guess learner; the streaming traversal runs it |
| Lemma 9 | 10 (proof 21–23) | `lemma_9`, `lemma_9_sharp` (Supporting) | proved for any alphabet, and with the sharper bound `\|Q_A\| + \|Q_B\| − 1` |
| Theorem 10, with the remark after it | 10 (proof 23–24) | `theorem_10` | proved, `c = 4`, hypotheses with at most `2s²` states |
| Lemma 11 | 11 (proof 24) | `lemma_11`, `lemma_11_bits` (Supporting) | proved (pigeonhole) |
| Lemma 12, corrected | 11–13 | `lemma_12` | proved in integer form |
| Lemma 12 as printed | 11 | `Lemma12AsPrinted`, `lemma_12_as_printed_false` (Supporting) | **false**; refuted (printed errors, item 1) |

Unnumbered claims that are formalized:

| Paper | Page | Lean declaration | Status |
| --- | --- | --- | --- |
| The bounds hold for the relaxed objective | 3 (fn. 5) | `generatesWithSymmDiff_of_generatesWithGap` (Supporting), `theorem_4_symmDiff` | proved |
| Without a bound `s`, no learner has a bounded gap on all regular languages (KMV24, Thm 3.10) | 4 | `Bridges.no_learner_bounded_gap_all_regular` | proved over `Bool`, for any memory type, through P04 and P05 |
| `C_{s,k}` is identifiable with unlimited memory (Angluin 1980) | 4 | `exponential_space_identification` | proved, with a memory bound |
| `C_{s,k}` has at most `2^s s^{ks}` languages | 5 (fn. 8) | `dfaClass_finite_card` (Supporting) | proved, counting languages after fixing the start state |
| `≺₁` is a strict partial order | 5 (fn. 9) | `prec1_isStrictOrder` (Supporting) | proved |
| With `≺₁`, the traversal identifies when every string recurs | 8 | `prec1_traversal_identifies_of_infinitely_often` (Supporting) | proved |
| With `≺₁`, the traversal can hallucinate forever | 8 | `prec1_traversal_can_hallucinate` (Supporting) | proved, explicit witness |
| Checking `≺₂`: infinite iff a long accepted string; finite differences are short | 9 | `dfa_language_infinite_iff` (Supporting); `Bridges.dfa_finite_language_short` | combinatorics proved; polynomial space not modelled |
| The product automaton | 10, 18–19 | `langOf_productDFA` (Supporting) | proved, for any Boolean rule |
| Exponential-space identification | 1, 10, 24 | `exponential_space_identification` | proved, `(k + 1)^{8s}` bits (decision 2) |
| The full-breadth variant | 10 | `full_breadth_variant` (Supporting) | proved, `c = 4` |
| `L_j` has a DFA with at most `p + ℓ + 2` states | 12 | `blockLanguage_mem_dfaClass` (Supporting) | off by one; `p + ℓ + 3` proved (printed errors, item 4) |
| `Base(i, q)` has a DFA with at most `2p + ℓ + 5` states (Figure 1) | 12, 26 | `baseLanguage_mem_dfaClass` (Supporting) | proved, with an explicit `2p + ℓ + 4`-state automaton |
| Unary alphabet: identification with `poly(s)` memory | 24 | `unary_identification` (Supporting) | proved, `c = 9` |
| `\|B_q △ B_{q'}\| = 2k^ℓ` | 24 | `baseLanguage_symmDiff_encard` (Supporting) | proved |
| Lemma 12 for the relaxed objective | 24–25 | `lemma_12_symmDiff` (Supporting) | proved in integer form |

The steps of the proofs are also stated in `Results/Supporting.lean`: the objectives (`generatesWithGap_zero_of_identifies`, `encard_shortStrings`, `geom_sum_le_two_mul`, `generatesWithGap_of_omittingOnlyShort`), the class `C_{s,k}` (`dfaClass_mono`, `dfaClass_one`), the topological relabeling of a finite family (`exists_topological_relabeling`), the reduction languages (`enc_length`, `enc_injective`, `blockLanguage_encard`) and the learner used by the refutation (`constLearner_univ_identifies`).

The claim cards, with source assessments, are in [`registry/papers/P35.json`](../../registry/papers/P35.json): 27 cards, 17 full, 8 partial (the upper bounds and Propositions 6 and 8, whose working-memory component is not modelled, and the `≺₂` check) and 2 none (Lemma 12 as printed, refuted; the `L_j` state count, corrected).

## Bridges to shared definitions

In [`Bridges.lean`](../GenLimit/Paper35_SpaceEfficientGeneration/Bridges.lean), namespace `GenLimit.SpaceEfficientGeneration.Bridges`:

| Bridge | Connects to |
| --- | --- |
| `dfaAtMost_isRegular`, `exists_dfaAtMost_of_isRegular` | Mathlib `Language.IsRegular` (via `DFA.reindex` and `Fintype.equivFin`) |
| `learnerDFA`, `encodeStream`, `learnerDFA_evalFrom_map`, `memoryAt_eq_foldl`, `memoryAt_eq_eval` | a streaming learner is a Mathlib `DFA (Option σ) Mem` read on the encoded stream |
| `dfaAtMost_bool_iff` | P16 `ComplexityBarriers.Blocks.DFAAtMost` (`Iff.rfl`) |
| `nfaAtMost_of_dfaAtMost` | P16 `ComplexityBarriers.Automata.NFAAtMost` |
| `dfa_finite_language_short` | P16 `Automata.short_of_finite`: finite DFA languages have only short strings (pp. 9–10) |
| `prec2_of_strictAlmostContained`, `strictAlmostContained_lt_of_prec2_sorted` | P31 `BoundedMemory.StrictAlmostContained` implies `≺₂` |
| `almostEquivalent_iff_symmDiff_finite` | P31 `AlmostEquivalent` is hyper-equivalence (Appendix B) |
| `incrementallyApproximatelyIdentifiable_of_prec2_sorted` | P31 `theorem_5_2_ordered` applies to `≺₂`-sorted lists |
| `traversalLearner_memoryAt` | the streaming traversal runs P31's `incrementalRun (orderedIncrementalLearner …)` |
| `regularRayFamily`, `regularRayFamily_isRegular`, `regularRayFamily_not_approximateBreadthGeneratable` | P04 `signedUnaryRay(Class)`, P05 `theorem_3_8_semantic`, `Bridge.Paper04ToPaper05` |
| `no_learner_bounded_gap_all_regular` | the p. 4 claim citing KMV24, Thm 3.10: no learner, with any memory type, has a bounded gap on all regular languages |

## Proof files

All proofs are in [`Proofs/`](../GenLimit/Paper35_SpaceEfficientGeneration/Proofs/), namespace `GenLimit.SpaceEfficientGeneration.Proofs`; `Results/Overview.lean` and most of `Results/Supporting.lean` are one-term wrappers.

| File | Content |
| --- | --- |
| `Automata` | products, the length-threshold automaton, padding to `Fin s` with start state `0`, the count of `C_{s,k}`, the count of short strings, the infinite-language test |
| `Lemma9` | Lemma 9 and its sharp form, from the stabilization of the agreement relations on the disjoint-union automaton |
| `Orders` | Proposition 7 (Venn regions in `ℕ∞`), convergence of P31's last-guess run, Proposition 8, the two `≺₁` remarks |
| `Rank` | Observation 5, `path`, `computeRank`, `rankListing` and the frame count of Proposition 6 |
| `Reduction` | the encodings, blocks and targets of Lemma 12, the automaton for `Base(i, q)`, and `\|B_q △ B_{q'}\| = 2k^ℓ` |
| `Transport` | pulling automata (Mathlib's `DFA.comap`) and learners back along a map of alphabets; invariance of `C_{s,k}` and of both objectives |
| `IndexReduction` | Lemma 11, the `INDEX_n` protocol built from a learner, Lemma 12 and its relaxed form |
| `Theorem4`, `LowerMain` | the arithmetic of Theorem 4 and its two parts |
| `Upper`, `UpperMain` | the sorted enumeration of all automata on `Fin s`, the traversal and buffer learners, the memory counts, Theorems 3 and 10, exponential-space and unary identification, the full-breadth variant |

Six general files are new under [`GenLimit/Support/`](../GenLimit/Support/):

| File | Content |
| --- | --- |
| `FiniteDFAs` | `dfa_triple_injective`; over a finite alphabet the automata on `Fin s` form a finite type (`finite_dfa_fin`) with at most `s^{ks} · s · 2^s` elements (`card_dfa_fin_le`); a DFA language is infinite iff it has a string at least as long as the number of states (`accepts_infinite_iff`, from Mathlib's pumping lemma) |
| `StringCounting` | `k^i` strings of length `i` (`encard_length_eq`); `1 + k + ⋯ + kⁿ ≤ 2kⁿ` for `k ≥ 2` and `≤ (k + 1)ⁿ` (`geom_sum_le_two_mul`, `geom_sum_le_succ_pow`) |
| `DFAAgreement` | the disjoint-union automaton `sumDFA`; `AgreeFrom M i p q` (right languages agree on strings of length at least `i`), an equivalence relation, monotone in `i`, with `agreeFrom_succ_iff` and stabilization by `\|Q\| − 1` (`agreeFrom_stable_at_card`) |
| `PatternDFA` | the automaton `patternDFA P` for a wildcard pattern `P : List (Option α)`, with `\|P\| + 2` states (`patternDFA_evalFrom`, `forall₂_pattern_code`) |
| `ShortStringDFA` | the type `Short σ n` of strings of length at most `n`, the tracker `extendShort` (`foldl_extendShort`), and the automaton `shortSetDFA n S` for a set of short strings (`eval_shortSetDFA_mem_accept_iff`) |
| `StrictOrderChains` | chains of a strict order through a finset `S` have length at most `\|S\|` (`chain_length_le`); every finite family has a topological relabeling (`exists_perm_topologicallySorted`) |

The development reuses Mathlib's `DFA.comap`, `DFA.reindex`, `DFA.pumping_lemma` and `List.finite_length_le`, P31's `incrementalRun`, `orderedIncrementalLearner` and their convergence lemmas, Support's `prependStream` (`Support/StreamPrefix`), and Core's `Generic.Presents`. The product automaton `productDFA`, the rank and Algorithm 1 (`rank`, `pathCheck`, `computeRank`, `rankListing`) and the short strings `shortStrings` are defined in the frozen `Definitions.lean`, so their lemmas stay in `Proofs/`.

[`Probes.lean`](../GenLimit/Paper35_SpaceEfficientGeneration/Probes.lean) contains non-vacuity checks: the constant learner uses `0` bits, and one-state automata recognize `Σ*` and `∅`; the `∅`-learner is hallucination-free on every target but has gap `⊤` on `Σ*` (the p. 4 remark that index-based generation alone is trivial); `≺₁` implies `≺₂`, and `{0} ≺₂ {1, 2}` without `≺₁`; the trivial `INDEX_n` protocol is correct with `kⁿ` messages, so Lemma 11 is tight; small evaluations of `enc`, `indexMap`, `lengthAtLeastDFA`, `pathCheck` and `pathFrames`. `lemma_12_hypotheses_satisfiable` checks only the arithmetic hypotheses of Lemma 12 (`k = 2`, `n = p = 1`, `s = 8`, `m = 0`); with `m = 0` no learner generates from `C_{8,2}`, so the real non-vacuity of `lemma_12` comes from the Theorem 10 learner with `p` large.

## Printed errors and corrections

1. **Lemma 12 as printed is false (p. 11).** It states `Δ_A(s, k) ≥ k^{s − 2 log_k((m(s)+1)/log₂ k) − 3}` with no side condition. At `k = 2`, `s = 1`, `m = 0` the one-state learner that always outputs `Σ*` identifies `C_{1,2} = {∅, Σ*}`, so its gap is `0`, while the printed bound is `2^{−2} > 0` (`lemma_12_as_printed_false`, with `Lemma12AsPrinted` the verbatim statement). The printed bound fails at every `s ≥ 1`, not only at `s = 1` (audit Probe 6, `lemma_12_as_printed_false_at_every_s`; the paper's own proof gives exponent `−7`, so the printed `−3` is an arithmetic slip). The printed bound is positive for every `s` and `m`, so every identifier refutes it, including the paper's own exponential-space identifier. The proof needs `ℓ = s − 2p − 5 ≥ 0`, which is implicit in "set `s := 2p + ℓ + 5`". The refutation shows only that this side condition is missing; it does not show that the exponent `−3` is wrong, which is unproved rather than refuted. With the paper's real `p = 1 + log_k n` and `n = (m + 1)/log₂ k` the proof gives `−7`; with the integer `p`, `n` and `m` the proof needs (item 2) it gives `−7` only up to rounding, and a real-exponent form that the proof does support is `Δ ≥ k^{s − 2 log_k((m+1)/log₂ k) − 11}` whenever that exponent is at least `0` (`−9` for `k = 2`). The registered `lemma_12` is the integer form: `k ≥ 2`, `n ≤ k^{p−1}`, `s ≥ 2p + ℓ + 5` and `2^m < kⁿ` give `Δ ≥ k^ℓ`. The printed lemma also omits `k ≥ 2`. The refutation is not counted as coverage.
2. **Lemma 12's proof (p. 12).** `p = 1 + log_k n` and `m = n log₂ k − 1` need ceilings: `p = 1 + ⌈log_k n⌉` and `m = ⌈n log₂ k⌉ − 1`.
3. **Lemma 12's proof (pp. 11–12).** "`L_0, …, L_{kn−1}` partition `U`" holds only when `kn = k^p`. In general the blocks `L_j` with `kn ≤ j < k^p` lie in every target and are never fed by Alice's and Bob's sets; Bob must feed them too. The Lean reduction (`Proofs/IndexReduction.lean`) does. The statement is unaffected.
4. **The blocks `L_j` need `p + ℓ + 3` states, not `p + ℓ + 2` (p. 12).** The `p + ℓ + 2` prefixes of one accepted string and the dead class are pairwise Myhill–Nerode inequivalent. `blockLanguage_mem_dfaClass` proves `p + ℓ + 3`. The count `2p + ℓ + 5` for `Base(i, q)` is still right: `baseLanguage_mem_dfaClass` uses an explicit automaton with `2p + ℓ + 4` states.
5. **Theorem 4, "for any `ε > 0`" (p. 4).** With an absolute `Ω`-constant this fails for large `ε`. For `ε > 1` the hypothesis `Δ ≤ k^{(1−ε)s} < 1` just says `Δ = 0`, which the exponential-space identifier achieves with `(k + 1)^{8s}` bits, while `k^{cεs}` grows without limit in `ε`. The statement holds for `ε ∈ (0, 1]`, the meaningful range (`ε = 1` already means `Δ ≤ 1`), which is how it is registered (decision 4). It also needs `s ≥ s₀(ε)`: at `s = 1` the `0`-bit learner of item 1 has `Δ = 0`. Both are refuted in Lean (`Probes.theorem_4_any_eps_false` and `Probes.theorem_4_needs_large_s`, adopted from the step-5 audit), and the hypotheses of Theorem 4 can be met (`Probes.theorem_4_hypotheses_satisfiable`, `Probes.theorem_4_symmDiff_hypotheses_satisfiable`). The refutations are not coverage.
6. **The derivation of Theorem 4 (p. 13).** Halving "`2 log_k(…) ≥ εs − 3`" gives `εs/2 − 3/2`, not `εs/2 − 3` (`−7/2` with the `−7` of item 1), and "`m(s) =`" should read "`m(s) + 1 ≥`". The asymptotic claim is unaffected.
7. **Algorithm 1 does not terminate (p. 7).** `path(C, D, 1)` with `C ⊀ D` falls through the `ℓ = 1` test, which has no else branch, and recurses with `m = ⌈1/2⌉ = 1` on `path(C, B, 1)` forever; `ℓ = 0` also loops. Lean's `pathCheck` returns `decide (C ≺ D)` at `ℓ = 1` and `false` at `ℓ = 0`; Proposition 6 is proved for this version.
8. **The proof of Theorem 10 (p. 23)** calls the intermediate states of the length counter `B` a "rejecting sink". They are rejecting states but not sinks.
9. **The proof of Lemma 9 (pp. 21–23)** says "`d ≤ 2s`"; the partition-refinement argument gives `d ≤ |Q_M| − 1 ≤ 2s − 1`, which is what the statement needs. `lemma_9_sharp` proves the bound `|Q_A| + |Q_B| − 1`.

No other printed numbered statement is false.

### Modelling choices recorded for review

- **`C_{s,k}` count (p. 5, fn. 8).** Lean counts automata on `Fin s` with the start state included (`s^{ks} · s · 2^s`, `card_dfa_fin_le`); the bound `2^s s^{ks}` of `dfaClass_finite_card` is on languages, after relabelling the start state to `0`.
- **Proposition 8** is stated on P31's `incrementalRun (orderedIncrementalLearner langs)` from index `0`, for any finite `≺₂`-sorted family of sets; the streaming traversal of the upper bounds runs it (`Bridges.traversalLearner_memoryAt`).
- **The identifiers** keep the buffer of short strings over `Fin k` and pull it back along `σ ≃ Fin k`, so that `Mem : Type` although `σ : Type u`.
- **Lemma 12's decoder** is classical: Bob picks the `q` whose block test holds eventually. No uniform convergence time is needed, which is the content of the paper's remark that Bob need not know when the learner converges (pp. 13, 25).
- **Theorem 4** takes `n = m + 1`, `p = ⌈εs/4⌉ + 1` and `ℓ = ⌊(1 − ε)s⌋ + 1` in Lemma 12.

## Cited external results

All are proved, none assumed:

| Cited result | Where | Lean |
| --- | --- | --- |
| Kushilevitz 1997, deterministic one-way `INDEX_n` needs `n log₂ k` bits (Lemma 11) | pp. 11, 24 | `lemma_11`, `lemma_11_bits` (pigeonhole) |
| Gawrychowski, Jeż and Maletti 2011, Lemma 5 (Lemma 9; the paper reproves it) | pp. 10, 21–23 | `lemma_9`, `lemma_9_sharp` |
| Kalavasis, Mehrotra and Velegkas 2024, Theorem 3.10 (no bounded gap on all regular languages) | p. 4 | `Bridges.no_learner_bounded_gap_all_regular`, through P04 and P05 |
| Angluin 1980, finite collections are identifiable | p. 4 | `exponential_space_identification` |
| Pumping lemma; finite DFA languages have short strings (Appendix B) | pp. 9–10 | Mathlib `DFA.pumping_lemma` (`dfa_language_infinite_iff`); P16 `Automata.short_of_finite` (`Bridges.dfa_finite_language_short`) |
| DFA (Definition 1) | p. 3 | Mathlib `DFA` |

Savitch 1970 (inspiration for Algorithm 1), Myhill–Nerode, Hopcroft minimization and Badr–Geffert–Shipman 2009 (Appendix B) are background and not used in any proof. The randomized `INDEX_n` bounds of footnote 7 (Bar-Yossef, Jayram, Kumar and Sivakumar 2002; Jayram, Kumar and Sivakumar 2008) are not stated.

## Not formalized

- The working-memory part of every upper bound: the scratch space of one transition and one algorithm uniform in `s` (decision 1). There is no space-bounded machine model in Mathlib or the library. This includes the polynomial-space claims of Proposition 6, Proposition 8 and the `≺₂` check (p. 9).
- The time claim that `C ≺₁ D` can be checked in polynomial time (p. 6).
- Appendix A (communicative languages, why space-bounded learners handle only finite regular classes): philosophy.
- Figure 1 as a picture; its content is `baseLanguage_mem_dfaClass`.
- The information-theoretic remark (p. 25); its content is built into the Lean reduction (Modelling choices).
- The recall of Angluin's full-history `≺₁` algorithm (pp. 5–6), "this compromise is unavoidable" (p. 10, a forward reference to Theorem 4), footnote 7 and the open directions of Section 5.
