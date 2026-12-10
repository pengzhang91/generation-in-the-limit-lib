# On the Sample Complexity of Language Generation in the Limit with Noise, Prompts, and Feedback

Alexandra Butoi and Ryan Cotterell. [arXiv:2611.39753v1](https://arxiv.org/abs/2611.39753v1) (29 November 2026, cs.CL). The library registers this paper as P47 [BC 26]. It counts the distinct examples a uniform generator needs before it can produce unseen strings of the target, in three extensions of the model: **noise** (at most `k` examples outside the target), **prompts** (outputs must continue a given prefix) and **feedback** (at most `f` membership queries). For finite collections of regular, locally threshold testable (LTT), partially-ordered (PO) and context-free languages it gives upper and lower bounds and uncomputability results, each built on the threshold characterization of Arenas et al. (P16).

Every numbered theorem, corollary and proposition is proved, and so are all numbered definitions except Definition 12 (Turing machines); Assumption 1, Examples 1–3 and the regular, PO and LTT left quotients of Appendix E.1 are formalized too. Every theorem depends only on `propext`, `Classical.choice` and `Quot.sound` ([`Audit.lean`](../GenLimit/Paper47_SampleComplexityNoisePromptsFeedback/Audit.lean)). The two cited results with a number, Theorem 1 (Li, Raman and Tewari; P02) and Proposition 1 (Arenas et al.; P16), are proved by reuse of the library. The cited Lemma 1 (Arenas et al. Lemma 3.2) is not stated: the results that cite it (Corollaries 3 and 9, Theorem 13) are proved through P16's own uncomputability theorem instead. No printed statement is false.

From GenLimitLean, build this development with

```sh
lake build GenLimit.Paper47_SampleComplexityNoisePromptsFeedback
lake env lean GenLimit/Paper47_SampleComplexityNoisePromptsFeedback/Audit.lean
```

Page numbers are PDF pages, which are also the printed ones (arXiv v1, SHA-256 `cb158985ee53736b97ed72b4e5c15d9fe21c17e072346b7f99d27f893f234d25`). Results stated twice (in the body and again in an appendix) are stated once. Main results are in the namespace `GenLimit.SampleComplexityNPF.Results` ([`Results/Overview.lean`](../GenLimit/Paper47_SampleComplexityNoisePromptsFeedback/Results/Overview.lean)). Cited results, examples, witnesses and proof ingredients are in the same namespace ([`Results/Supporting.lean`](../GenLimit/Paper47_SampleComplexityNoisePromptsFeedback/Results/Supporting.lean)). The definitions are in `GenLimit.SampleComplexityNPF`:

- partially-ordered automata (Definition 7): [`Definitions.lean`](../GenLimit/Paper47_SampleComplexityNoisePromptsFeedback/Definitions.lean);
- noise (Definition 13): [`Noise.lean`](../GenLimit/Paper47_SampleComplexityNoisePromptsFeedback/Noise.lean);
- prompts (Assumption 1, Definitions 9, 14 and 15): [`Prompts.lean`](../GenLimit/Paper47_SampleComplexityNoisePromptsFeedback/Prompts.lean);
- feedback (Definitions 10, 16 and 17): [`Feedback.lean`](../GenLimit/Paper47_SampleComplexityNoisePromptsFeedback/Feedback.lean);
- the witness languages of Theorems 6, 7, 9 and 13 and of Examples 1 and 3: [`Examples.lean`](../GenLimit/Paper47_SampleComplexityNoisePromptsFeedback/Examples.lean).

## Conventions

- **Noiseless threshold.** "`C` is `m`-generatable" (p. 5) is P16's set-driven `ComplexityBarriers.MGeneratable C m`: some `G : Finset α → α` returns, for every `L ∈ C` and finite `X ⊆ L` with `|X| ≥ m`, a string of `L ∖ X`. For collections of infinite languages it is Definition 4 with threshold `m` (`ComplexityBarriers.mGeneratable_iff_uniform_at`).
- **Time.** Core's `output G stream t` sees `stream 0, …, stream (t − 1)`, so the paper's time `t` (after `x₁ … x_t`) is Lean time `t`. Lean generators also answer at time `0`, on the empty history. This changes only the meaning of the threshold `m = 0`, which is then "correct from the start". Every statement that allows `m = 0` (Theorems 3–5, Propositions 2–4, Corollaries 3 and 9, Theorem 13 and `theorem_13_budget_one`) remains true in this reading, and for Corollary 3 and Theorem 13 it is needed: the paper's `t* ∈ ℕ` must include `t* = 0`, because if `t* ≥ 1` the threshold `m = 0` is vacuous and both fail (the constant algorithm `0`; `Probes.corollary_3_false_fromOne`, `Probes.theorem_13_false_fromOne`). Time-0 queries are needed for Theorem 5 at `f ≥ |C| − 1` (`Probes.no_time_zero_query_fails`, `Probes.large_budget_zero`).
- **Enumerations** are `Generic.Presents stream K`: every string of `K` occurs, nothing else occurs, and repetitions are allowed. Thresholds count distinct observations, `(Generic.sample stream t).card`.
- **Noise (Definition 13)** is Core's `Generic.OccurrenceContaminatedPresentationAtMost stream L k`: at most `k` positions of the stream lie outside `L` (counted with repetition), and the stream covers `L`. The noisy closure (Definition 8) is P06's `noisyVersionSpace` and `noisyCommonCore`.
- **Prompts** are prefixes. `L^p` is Mathlib's left quotient `Language.leftQuotient L p` (`quotient`). A prompted generator maps a history and a prompt `p` to a continuation `a`; it succeeds when `p ++ a ∈ K` and `p ++ a` has not been observed. Prompted thresholds count the distinct observed continuations of `p` (`observedContinuations`).
- **Feedback (Definition 16).** A `FeedbackGenerator` proposes the next query (or none) from the history and the transcript so far, and then outputs. Under budget `f` the run stops asking once `f` queries are answered (`Probes.transcript_length_le`). Several adaptive queries per step are allowed, as the paper says ("any number of queries"); Lean also allows queries, and an output, at time `0`. Answers are truthful (P12's `membershipAnswer`), and each transcript entry records its round. "Every generator with at most `f` queries" is every `FeedbackGenerator` run under budget `f`.
- **Collections.** Finite collections are `Finset (Set α)`, as in P16. The standing assumptions of Section 3 appear as `[Countable α]` where an adversary stream must exist, `[Nonempty α]` where a total generator must exist, and `∀ L ∈ F, L.Infinite` or `Generic.UUS C`.
- **Language classes** are P16's: `Automata.NFAAtMost s` (an NFA with at most `s` states), `Blocks.DFAAtMost s`, `LTT.Profile`, `LTT.LTTAtMost s` (a list of profiles of **total** size at most `s`, P16's size measure), `CFG.Description` and `CFG.language` (terminals `ℕ`), and "algorithm" is `Partrec`. The PO class is new: `POAtMost s` (a partially-ordered NFA with at most `s` states) and `POWith s` (exactly `s` states). Class-specific results use `σ : Type` with `[Fintype σ]` and `2 ≤ Fintype.card σ`, as P16 does.
- **Dimensions.** `promptedClosureDimension` (PC) and `feedbackClosureDimension` (FC) are suprema in `ℕ∞`: `0` when no `d` is admissible and `⊤` when the admissible `d` are unbounded.

## Scope

The 53 numbered items, as formalized (F), cited and not proved (C) or not stated (N):

| Paper | Page | Class | Lean declaration | Status / reason |
| --- | --- | --- | --- | --- |
| Definition 1 | 3 | F | Mathlib `NFA`; P16 `Automata.NFAAtMost` | reused |
| Definition 2 | 3 | F | Mathlib `DFA`; P16 `Blocks.DFAAtMost` | reused; Mathlib DFAs are total, which only changes the constant of Theorem 8 |
| Definition 3 | 3 | F | P16 `LTT.Profile`, `Profile.language`, `Profile.size`, `LTTAtMost` | reused; P16's size measure satisfies the paper's lower bound on size |
| Definition 4 | 4 | F | Core `Generic.IsUniformGeneratorAt`, `Generic.UniformlyGeneratable`; P16 `MGeneratable` | reused |
| Definition 5 | 4 | F | Core `Generic.versionSpace`, `Generic.closure` | reused |
| Definition 6 | 4 | F | Core `Generic.HasClosureDimension`, `Generic.HasFiniteClosureDimension` | reused |
| Theorem 1 | 5 | F | `theorem_1` (Supporting) | cited (Li, Raman and Tewari), proved by reuse of P02 |
| Proposition 1 | 5 | F | `proposition_1` (Supporting) | cited (Arenas et al. Proposition 2.3), proved by reuse of P16 `not_mGeneratable_iff` |
| Definition 7 | 6 | F | `Reaches`, `IsPartiallyOrdered`, `POWith`, `POAtMost` | partial order = antisymmetric reachability |
| Theorem 2 | 6, 14 | F | `theorem_2` | as printed |
| Definition 8 | 7 | F | P06 `noisyVersionSpace`, `noisyCommonCore` | reused |
| Proposition 2 | 7, 15 | F | `proposition_2` | as printed; the size clause is redundant |
| Theorem 3 | 7, 15 | F | `theorem_3` | any noiseless threshold `b` for `B(C)` |
| Definition 9 | 8 | F | `quotient`, `observedContinuations`, `promptedVersionSpace`, `promptedCore`, `promptedClosure` | faithful |
| Assumption 1 | 8 | F | `PromptRobust` | faithful |
| Corollary 1 | 8, 19 | F | `corollary_1` | as printed; Assumption 1 kept although not needed |
| Proposition 3 | 8, 19–20 | F | `proposition_3` | "a prompt" read as `p ∈ P` |
| Theorem 4 | 8, 20 | F | `theorem_4` | any `m` valid for every quotient family |
| Definition 10 | 9 | F | `feedbackConsistent`, `feedbackClosureCore`, `feedbackClosure` | through P04's `feedbackVersionSpace` and `feedbackCommonCore` |
| Proposition 4 | 9, 22–23 | F | `proposition_4` | as printed; "finite" and "size ≥ `m`" are redundant |
| Theorem 5 | 9, 23 | F | `theorem_5` | any bound function `B` valid on the subfamilies of size `|C| − f` |
| Theorem 6 | 10, 25 | F | `theorem_6`; `theorem_6_witness` (Supporting) | one profile per language |
| Definition 11 | 13 | F | P16 `CFG.Description`, `CFG.language` | reused; terminals `ℕ` |
| Example 1 | 13 | F | `example_1` (Supporting); `anbnGrammar` | `S → ε ∣ aSb` generates `{aⁿbⁿ}` |
| Definition 12 | 13 | N | none | Turing machines; not needed, since P16 proves the uncomputability results by another reduction |
| Theorem 7 | 14 | F | `theorem_7`; `theorem_7_witness` (Supporting) | `L₁ ≠ L₂` added |
| Definition 13 | 14 | F | `IsNoisyUniformGeneratorAt`, `NoisyMGeneratable`, `NoisyUniformlyGeneratable` | occurrence-counted noise; `t* = 0` must be allowed (`Probes.noisy_fromOne_iff`, `noisy_fromOne_zero`, `corollary_3_false_fromOne`, `not_noisy_zero_evens_odds`) |
| Corollary 2 | 15 | F | `corollary_2` | as printed |
| Example 2 | 15 | F | `example_2` (Supporting) | the noisy closure of the example |
| Lemma 1 | 16 | C | none | Arenas et al. Lemma 3.2; not used by any Lean proof |
| Corollary 3 | 16 | F | `corollary_3` | through P16 `theorem_3_1`, not Lemma 1 |
| Corollary 4 | 16 | F | `corollary_4` | as printed |
| Theorem 8 | 16–17 | F | `theorem_8` | on P16's `Blocks.family`, `c = 13` |
| Corollary 5 | 17 | F | `corollary_5` | total LTT size |
| Theorem 9 | 17 | F | `theorem_9`; `theorem_9_paper_profiles` (Supporting) | stronger: one pair for all `k`; `L₁ ≠ L₂` added; the printed profiles are not `(2ⁿ + 2k)`-generatable (`Probes.theorem_9_printed`) |
| Corollary 6 | 18 | F | `corollary_6` | as printed |
| Theorem 10 | 18 | F | `theorem_10` | stronger: one pair for all `k`; `L₁ ≠ L₂` added |
| Definition 14 | 18 | F | `PromptedGenerator`, `promptedOutput`, `IsPromptedUniformGeneratorAt`, `PromptedMGeneratable`, `PromptedUniformlyGeneratable` | faithful |
| Definition 15 | 18 | F | `IsPromptedClosureWitness`, `promptedClosureDimensionAt`, `promptedClosureDimension` | suprema in `ℕ∞` |
| Theorem 11 | 18–19 | F | `theorem_11` | any collection with `UUS` |
| Example 3 | 19 | F | `example_3` (Supporting); `exampleThreeLanguage`, `exampleThreePrompts` | `n ≥ 1` in the languages |
| Corollary 7 | 21 | F | `corollary_7` | any prompt domain |
| Corollary 8 | 21 | F | `corollary_8` | total LTT size (the per-profile reading also holds but is not stated); proved without `lttProfile_quotient` |
| Corollary 9 | 21 | F | `corollary_9`; `promptedMGeneratable_prefix_iff` (Supporting) | through P16 `theorem_3_1`, not Lemma 1 |
| Corollary 10 | 21 | F | `corollary_10` | any prompt domain |
| Definition 16 | 21 | F | `QueryRecord`, `FeedbackGenerator`, `queryPhase`, `transcript`, `feedbackOutput`, `IsFeedbackUniformGeneratorAt`, `FeedbackMGeneratable`, `FeedbackUniformlyGeneratable` | budget-enforced; queries at time `0` allowed, and needed (`Probes.theorem_13_false_fromOne`, `no_time_zero_query_fails`, `large_budget_zero`, `evens_odds_one_query`) |
| Definition 17 | 22 | F | `IsFeedbackClosureWitness`, `feedbackClosureDimension` | supremum in `ℕ∞` |
| Theorem 12 | 22 | F | `theorem_12` | `UUS`, `[Countable α]`, `[Nonempty α]` |
| Proposition 5 | 22 | F | `proposition_5` | for every budget `f` |
| Theorem 13 | 23–24 | F | `theorem_13`; `theorem_13_budget_one` | as printed, and the fixed budget `f = 1` of its proof (Level 1 decision 1) |
| Theorem 14 | 24 | F | `theorem_14` | as printed |
| Theorem 15 | 25 | F | `theorem_15` | total LTT size |
| Theorem 16 | 25 | F | `theorem_16` | as printed |

Unnumbered claims with their own cards:

| Paper | Page | Lean declaration | Status |
| --- | --- | --- | --- |
| Finite collections have finite closure dimension (Section 3) | 5 | `finite_collection_closure_dimension` (Supporting) | proved by reuse (Core) |
| The four-step recipe and the count `< |Σ|^{ℓ+1}` (Section 4, steps (iii)–(iv)) | 5 | `recipe` (Supporting) | proved |
| The proof of Theorem 13 with the fixed budget `f = 1` | 23–24 | `theorem_13_budget_one` (Overview) | proved, with three languages instead of four |
| Theorem 13's four languages and their adversary | 23–24 | `fourLanguages_facts`, `theorem_13_adversary` (Supporting) | proved |
| `C(C) = FC(C, 0)` and "more queries lower FC", in the proof of Proposition 5 | 22 | `feedbackClosureDimension_zero`, `feedbackClosureDimension_zero_eq_top`, `feedbackClosureDimension_antitone` (Supporting) | proved; `[Nonempty α]` (Level 1 decision 2) |
| Appendix E.1, regular languages: the quotient keeps the number of states | 20 | `nfaAtMost_quotient` (Supporting) | proved |
| Appendix E.1, PO languages: the shifted automaton is still partially ordered | 20 | `poAtMost_quotient` (Supporting) | proved |
| Appendix E.1, LTT languages: a finite union of profiles of size `< 2s` and strings shorter than `s` | 20 | `lttProfile_quotient` (Supporting), proof `Proofs.lttProfile_quotient_of_fintype` | proved over a finite alphabet (Level 1 decision 3) |
| Appendix E.1, context-free languages: the quotient of a CFL is a CFL | 20 | none | N: prose; Corollary 9 uses the prefix construction instead |
| The PO footnote: level 3/2 of Straubing–Thérien, R-trivial monoids, partially-ordered DFAs | 6 | none | N: cited background with no library support |
| The bounds of Theorems 2 and 7 match up to a factor `Θ(√s)` | 6–7 | none | N: informal asymptotic remark |

Table 1 (p. 3) summarizes the bounds, and Figure 1 (p. 6) draws two PONFAs and their product; neither has a card. Their content is in the results above and in `countNFA`.

`Results/Supporting.lean` also has the threshold monotonicity lemmas `noisyMGeneratable_mono`, `promptedMGeneratable_mono` and `feedbackMGeneratable_mono`, and the generic noisy obstructions `noisy_obstruction` and `pair_noisy_obstruction` that Theorems 8–10 use.

The claim cards, with source assessments, are in [`registry/papers/P47.json`](../../registry/papers/P47.json): 64 cards, 59 full and 5 none (Lemma 1, cited; Definition 12; the context-free quotient prose; the PO footnote; the `Θ(√s)` remark).

## Level 1 decisions (9 and 10 December 2026)

The user accepted the recommended answers of the step-2 review on 9 December 2026, and one statement change on 10 December 2026. The statements were frozen after exactly these changes.

1. **`theorem_13_budget_one` is a second main result.** As printed, with the budget `f` part of the input, Theorem 13 follows from P16's `theorem_3_1` at `f = 0`, since budget `0` is P16's noiseless threshold. The printed proof fixes `f = 1`, and `theorem_13_budget_one` states what it shows: no partial recursive procedure returns a valid one-query threshold for every finite list of grammars of infinite languages. It moved verbatim from `Results/Supporting.lean` to `Results/Overview.lean`, and `theorem_13` got a docstring note.
2. **`feedbackClosureDimension_zero` assumes `[Nonempty α]`.** Over the empty type no feedback generator exists, so `FC(∅, 0) = ⊤` while the closure dimension of `∅` is `0`. The paper's "`C(C) = FC(C, 0)`" (proof of Proposition 5) needs this; `theorem_12` and `proposition_4` already assume it.
3. **`lttProfile_quotient` (Appendix E.1) assumes `[Fintype σ]`**, as the paper does ("Let Σ be a finite alphabet"), approved by the user on 10 December 2026. The statement was first frozen for every alphabet type. Over `σ = ℕ` it is false, and `Proofs.lttProfile_quotient_false` proves this: a profile that forbids the factor `01`, quotiented by `0`, cannot be a finite union of profiles over an infinite alphabet. This was a formalization slip, found and fixed at step 3, not an error of the paper. `Proofs.lttProfile_quotient_of_fintype` follows the paper's proof. Corollary 8 does not use it: it uses `Proofs.exists_quotient_profile`, one shifted profile per long continuation.
4. **Theorems 9 and 10 put `∀ k` after the witness** (`∃ P Q, …, ∀ k, ¬ …`): one pair works for every noise level. This is stronger than printed (`∀ k ∃ C`); the printed pairs do not depend on `k`.

No other statement in `Results/`, the definition files, `Examples.lean` or `Bridges.lean` changed in steps 2–4.

## Bridges to shared definitions

In [`Bridges.lean`](../GenLimit/Paper47_SampleComplexityNoisePromptsFeedback/Bridges.lean), namespace `GenLimit.SampleComplexityNPF`:

| Bridge | Connects to |
| --- | --- |
| `noisyMGeneratable_toMGeneratable`, `noisyMGeneratable_zero_iff` | P16 `MGeneratable`: noise only makes generation harder, and noise level `0` is P16's threshold |
| `mGeneratable_toFeedback`, `feedbackMGeneratable_zero_iff` | P16 `MGeneratable`: feedback only helps, and budget `0` is P16's threshold |
| `promptedMGeneratable_nil_iff` | P16 `MGeneratable`: the single empty prompt |
| `isNoisyUniformGeneratorAt_iff_hasNoiseAtMost` | P06 `HasNoiseAtMost`, which does not require the stream to cover the target: the same generators under `UUS` |
| `noisyUniformlyGeneratable_of_uniformNoiseDependent` | P06 `UniformNoiseDependentGeneratable` (the route of Corollary 2) |
| `noisyUniformlyGeneratable_iff_uniformGeneratableAtNoiseLevel` | P19 `UniformGeneratableAtNoiseLevel` (injective streams, noise counted by distinct values, time thresholds), through P12's first-occurrence adapter |
| `roundResponse`, `ofOneQueryPerRound`, `ofOneQueryPerRound_output` | P12 `FeedbackGenerator` with one query per round: under P12's budget hypothesis the outputs agree, shifted by one round |
| `feedbackConsistent_nil` | P04 `feedbackVersionSpace` with no queries is Core's `versionSpace` |
| `robustPrompt_iff_promptRobust` | P01 `KM.Prompted.RobustPrompt`: Assumption 1 over a finite alphabet |

## Proof files

All proofs are in [`Proofs/`](../GenLimit/Paper47_SampleComplexityNoisePromptsFeedback/Proofs/). `Results/Overview.lean` and `Results/Supporting.lean` are short wrappers around them.

| File | Content |
| --- | --- |
| `Common` | threshold monotonicity, a threshold for every finite collection, the two-language obstruction, a presentation that starts with a given list |
| `Noise` | the noisy version space and core, and the generator and adversary behind Proposition 2, Theorem 3 and the noisy obstructions |
| `Prompts` | the prompted generator and adversary behind Theorem 11 and Proposition 3, and the quotient families of Theorem 4 |
| `Feedback` | transcripts, the generator and adversary behind Theorem 12 and Proposition 4, the query strategy of Theorem 5, and the facts about `FC(C, f)` |
| `PartialOrder` | Theorem 2: a run of a PONFA changes state at most `s − 1` times |
| `Witnesses` | the counting automata of Theorems 7 and 10 and the count `C(2s, s) − 1` |
| `Blocks` | Theorem 8 on P16's `Blocks.family`: the whole intersection is finite with at least `2^{n^{|F|}}` words, and each language misses infinitely many words of all the others |
| `ExactlyOnce` | Theorem 6 and the parity profiles of Theorem 9 |
| `ProfilePumping` | a verbatim copy of P16's private profile pumping bound, namespace `Proofs.Pumping` |
| `LTTQuotient` | Corollary 8: one shifted profile per long continuation (`exists_quotient_profile`) |
| `LTTQuotientFinite` | Appendix E.1 for LTT languages over a finite alphabet (`lttProfile_quotient_of_fintype`) |
| `QuotientCounterexample` | the same statement fails over `ℕ` (`lttProfile_quotient_false`) |
| `Prefix` | Corollary 9: the grammar `S' → p S`, primitive recursive in `(p, g)` |
| `ExampleThree` | Example 3 |
| `FourLanguages` | the four languages of Theorem 13 and the one-query adversary for any collection with the two-in/two-out property |
| `BudgetOne` | `theorem_13_budget_one`: three primitive recursive grammars `A c Bᴿ`, `B c Aᴿ` and `{u c uᴿ}` and the reduction to P16 `theorem_3_1` |
| `OneQueryPerRound` | the P12 bridge |
| `Dedup` | the P19 bridge, through P12's `firstOccurrenceStream` and `repetitionAdapter` |

Four general files are new under [`GenLimit/Support/`](../GenLimit/Support/), all in the namespace `GenLimit.Support`:

| File | Content |
| --- | --- |
| `NFARuns` | membership in `NFA.evalFrom` as the existence of a run indexed by `ℕ` (`mem_evalFrom_iff_run`), and composition of runs (`mem_evalFrom_append`); Mathlib has only `evalFrom_append_singleton` |
| `PrependedStreams` | samples and occurrence-counted noise of `Support.prependStream l e` (`sample_prependStream_of_prefix`, `occurrenceContaminated_prependStream`) |
| `WordCounting` | the binary words with at most `a` letters of one kind and `b` of the other, and their count `C(a + b + 2, a + 1) − 1` (`boundedWords_card`); the permutations of `[0, …, n − 1]` (`perm_finRange_iff`, `ncard_perm_finRange`); `2^m ≤ m!` for `m ≥ 4` |
| `ListSeparators` | a word `u ++ c :: v` is split uniquely at a separator `c` that does not occur in `u` (`map_some_append_none_inj`, `append_cons_inj_of_forall_lt`) |

The step-4 refactor moved these out of `Proofs/PartialOrder`, `Proofs/Noise`, `Proofs/Witnesses`, `Proofs/ExactlyOnce`, `Proofs/FourLanguages` and `Proofs/BudgetOne`, and replaced two local constructions by library code:

- the list-then-stream presentation `listThen` of Proposition 2's adversary is `Support.prependStream`;
- the first-occurrence de-duplication of the P19 bridge (`dedup`, `dedupGen` and their lemmas) is P12's `NoiseLossFeedback.firstOccurrenceStream` and `repetitionAdapter`.

Three duplicates are kept, with reasons:

- `Proofs.Pumping` copies P16's private `ProfilePumping` lemmas, because P16's files are outside this paper's folder. Making the P16 lemma public would remove the copy.
- `Proofs.encode_le_of_mem` (in `Prefix`) is P22's `Replay.ProperDiagonal.coordinate_le_code`, which lives in a heavy P22 module.
- `Proofs.wordsOfLength` (in `LTTQuotientFinite`) is stated with P16's `shortWords`, and the LTT occurrence lemmas and CFG derivation lemmas are about P16 objects, so they stay in `Proofs/`.

No statement in `Results/` or `Bridges.lean` changed in step 4.

[`Probes.lean`](../GenLimit/Paper47_SampleComplexityNoisePromptsFeedback/Probes.lean) contains non-vacuity checks:

- partial order is a real restriction: an NFA with one state is partially ordered, two states that swap on every letter are not, and Theorem 7's counting automata are;
- each of the three notions holds for a trivial collection and fails for a collection containing a finite language (`noisy_univ`, `not_noisy_singleton_zero`, `prompted_univ`, `not_prompted_singleton`, `feedback_univ`, `not_feedback_singleton_zero`);
- noise changes the answer: `{evens, odds}` is not `1`-generatable at noise level `1` (`not_noisy_evens_odds`);
- the budget is enforced and answers are truthful (`transcript_length_le`, `transcript_silent`, `transcript_ask_five`);
- Theorem 9's profiles have size exactly `7(n + 1)` in P16's measure (`parityProfile_size`).

Adopted from the independent audit (step 5, 10 December 2026; probe numbers are the audit's):

- **Time 0 for outputs (Probes 1a–1e):** `noisy_fromOne_iff` (for `m ≥ 1` the `t* ≥ 1` reading of Definition 13 agrees with Lean), `noisy_fromOne_zero`, `corollary_3_false_fromOne` and `theorem_13_false_fromOne` (under `t* ≥ 1` every collection is `0`-generatable and Corollary 3 and Theorem 13 are false), and `not_noisy_zero_evens_odds` (in Lean `m = 0` is a real condition). The definitions `NoisyMGeneratableFromOne` and `FeedbackMGeneratableFromOne` state the `t* ≥ 1` readings.
- **Time 0 for queries (Probes 2, 3a, 3b):** `no_time_zero_query_fails`, `large_budget_zero` and `evens_odds_one_query`.
- **Redundant clauses and printed forms (Probes 4–9):** `proposition_2_size_automatic` and `proposition_2_without_size`; `proposition_4_simplified`; `theorem_4_sup`; `theorem_13_of_budget_one`; `theorem_9_printed`; `theorem_8_noiseless`.
- **The four languages (Probes 10a, 10b):** `four_one_generatable_of_disjoint` and `four_card_summary_false` show that the four languages can be `(|H| + 1)`-generatable with one query (when `A ∩ B = ∅`), so the proof's conclusion is "not `|H|`-generatable", not "not `(|H| + 1)`-generatable"; `four_pair_sub_hBlocks` is the helper.

## Printed errors and qualifications

No printed *statement* is false (items 12–15 are slips in proofs, definitions and wording). The step-1 table, the step-2 pre-audit and the step-3 proofs found the following qualifications, recorded on the cards:

1. **Theorem 13 as printed is weaker than its proof** (Level 1 decision 1): with `f` part of the input it follows from P16 at `f = 0`. `theorem_13_budget_one` carries the content of the proof.
2. **Proposition 2.** The clause "size at least `m − k|C|`" follows from the other clauses. The (⇒) direction must pass to an `m`-element subset, because the paper's generator `G*` fails at a time with at least `m` distinct strings rather than exactly `m`; this works since the noisy family is antitone in the sample.
3. **Proposition 4.** "Finite" and "size at least `m`" follow from "contains only strings of `S_t`" and `|S_t| ≥ m`.
4. **Corollary 1** holds without Assumption 1, and **Proposition 3 and Theorem 11** need neither Assumption 1 nor `UUS` in their proofs. The hypotheses are kept as printed.
5. **Theorems 3, 4 and 5** use `B(C)`, which the paper describes through the recipe but does not define as a function. Lean takes any valid bound. With `f ≥ |C|` in Theorem 5 the bound is `B ∅`, still true.
6. **Proposition 5's proof** says `C(C) = FC(C, 0)`; this needs a nonempty domain (Level 1 decision 2). It also says that `FC(C, f)` decreases in `f` because "the consistent set shrinks"; the Lean proof uses instead that a budget-`f` run is the budget-`f′` run of the generator truncated at `f`.
7. **Appendix E.1, LTT languages** is a paragraph-long argument. It checks in P16's size measure: `size(P_y) ≤ size(P) + λ − 1 < 2·size(P)`, and the finite alphabet is needed (Level 1 decision 3).
8. **LTT size.** Corollary 8 says "profiles of size at most `s`", while Corollary 5 and Theorem 15 say "an LTT of size at most `s`". Lean uses P16's total size throughout, as P16's Theorem 5.1 does; Lean states only the total-size reading; the bound also holds in the per-profile reading by the same argument, which is not formalized.
9. **Example 3** writes `n ∈ ℕ` in the languages (14)–(15); Lean uses `n ≥ 1`. If `ℕ` contains `0`, the paper's `L₁` also contains `#aᵏ`, which changes no quotient by a prompt `pₙ` with `n ≥ 1` and no claim.
10. **Definition 16** does not say whether queries may be asked before `x₁`. Lean allows queries and an output at time `0`; they can be postponed to time `1`, and only the threshold `m = 0` is affected.
11. **Theorems 7, 9 and 10** add `L₁ ≠ L₂`, since the collection has two languages; **Theorems 9 and 10** are stronger than printed (Level 1 decision 4).
12. **`t* ∈ ℕ` at `m = 0` (Definitions 4, 13 and 16).** The thresholds are equalities `|{x₁, …, x_{t*}}| = m`. If `t* ≥ 1`, then `m = 0` is vacuous, every collection is `0`-generatable, and Corollary 3 and Theorem 13 are false (`Probes.noisy_fromOne_zero`, `corollary_3_false_fromOne`, `theorem_13_false_fromOne`). The statements need `t* = 0` allowed, which Lean uses; the (⇐) directions of Propositions 2–4 at `m = 0` and the remark that a collection can "trivially become `0`-generatable" rely on it too. Definition 16 must also allow queries before `x₁`, for that remark and for Theorem 5 at `f ≥ |C| − 1` (`Probes.no_time_zero_query_fails`, `large_budget_zero`, `evens_odds_one_query`).
13. **Theorem 2's proof (p. 14)** says "the longest accepting path of each PONFA is at most `s − 1`". This is false for an infinite PO language, whose PONFA has a self-loop on an accepting path; it should say longest simple path (the sentence is not used later). The p. 6 sketch's "any transition strictly increases" likewise fails for self-loops of the product; it holds along simple paths, as the appendix proof argues. Minor, p. 3: "FAs recognizing finite languages do not have cycles" should say "on accepting paths".
14. **Theorem 5's proof (p. 23)** takes `D ⊆ C'` with `|C'| = |C| − f`. At `f ≥ |C|` querying stops at a singleton `D` and no such `C'` exists; at `f > |C|` the family in the statement is empty and the `max` is undefined. The statement is fine once `|C| − f` is truncated: the bound is `B(∅)`, and `theorem_5` proves it.
15. **Typos.** Definition 13 (p. 14) says "there exists `t ∈ ℕ`" but then uses `x_{t*}`; Definition 17 (p. 22) has "feedback-augumented".

### Construction changes recorded for review

The statements are unchanged; these are differences between the Lean proofs and the paper's.

- **Theorem 8** is proved on P16's `Blocks.family ℓ n` with `c = 13`, not on the construction printed by Arenas et al.: its whole intersection is finite with at least `2^{n^{|F|}}` words, and each language misses infinitely many words of all the others (`Proofs.family_private_infinite`).
- **`theorem_13_budget_one`** uses three grammars, `A c Bᴿ`, `B c Aᴿ` and the marked palindromes `{u c uᴿ}`, where the paper uses four languages. Three distinct languages always have the two-in/two-out property, so the one-query adversary applies. The paper's four languages and their adversary are proved separately (`fourLanguages_facts`, `theorem_13_adversary`).
- **Corollaries 3 and 9 and Theorem 13** reduce to P16's `theorem_3_1` rather than to Lemma 1.
- **Corollary 8** is proved with one shifted profile per long continuation (`Proofs.exists_quotient_profile`) and the copied P16 pumping bound, not through the finite union of Appendix E.1.

## Cited external results

| Cited result | Where | Lean |
| --- | --- | --- |
| Jiaxun Li, Vinod Raman and Ambuj Tewari (P02): finite closure dimension implies uniform generation | Theorem 1 | **proved** by reuse: `theorem_1`, from `LiRamanTewari.finite_closure_dimension_implies_uniform` |
| Marcelo Arenas, Pablo Barceló, Luis Cofré and Alexander Kozachinskiy (P16), Proposition 2.3: the threshold characterization | Proposition 1, every upper and lower bound | **proved** by reuse: `proposition_1`, from `ComplexityBarriers.not_mGeneratable_iff` |
| Arenas et al. (P16), Lemma 3.2: a Turing machine halting in exactly `t` steps gives two grammars whose intersection has `2^t` words | Lemma 1; Corollaries 3 and 9, Theorem 13 | **not stated**: the three results are proved through P16's `theorem_3_1`, which P16 proves by another reduction |
| Arenas et al. (P16): the regular, LTT and context-free bounds | Corollaries 3–5, 7–9, Theorems 8, 9, 13–15 | reused (`regular_upper`, `profile_upper`, `Blocks.family`, `theorem_3_1`) |
| Ananth Raman and Vinod Raman (P06): noisy closure and noise-dependent generation | Definition 8, Corollary 2 | reused (`noisyVersionSpace`, `noisyCommonCore`, a bridge) |
| Moses Charikar and Chirag Pabbaraju (P04): the feedback version space | Definition 10 | reused (`feedbackVersionSpace`, `feedbackCommonCore`) |

## Not formalized

- **Lemma 1** (Arenas et al. Lemma 3.2), cited; no Lean proof needs it.
- **Definition 12** (Turing machines) and the decidability of finiteness of context-free languages, used only in the printed proofs of Corollaries 3 and 9 and Theorem 13.
- **The context-free quotient** of Appendix E.1 ("the quotient of a CFL is a CFL"), prose used by no proof; Corollary 9 uses the prefix construction.
- **The PO footnote** (level 3/2 of the Straubing–Thérien hierarchy, R-trivial monoids, partially-ordered DFAs), cited background.
- **The `Θ(√s)` remark** after Theorem 2 and the discussion of better strategies, informal.
- **Prose and figures.** The introduction, the related work, the conclusion, proof sketches, Table 1 and Figure 1.
- **No human correspondence audit** has been recorded.
