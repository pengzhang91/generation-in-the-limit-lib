# Polynomial-Time Mistake-Bounded Language Generation

Héctor Jimenez, Alexander Kozachinskiy, and Vicente Opazo. [arXiv:2606.16077v3](https://arxiv.org/abs/2606.16077v3) (3 December 2026, cs.CC). The library registers this paper as P34 [JKO 26]. It builds on the mistake-bounded framework of Kleinberg, Peale and Reingold, #29 [KPR 26].

This is a partial formalization by design (class D, combinatorial core only). The library has no model of running time, circuits, one-way functions or PAC learning, so the polynomial-time and cryptographic claims are not formalized, and each is recorded with its reason. Everything that is stated is proved with no `sorry`, and every theorem depends only on `propext`, `Classical.choice` and `Quot.sound` ([`Audit.lean`](../GenLimit/Paper34_PolynomialTimeMistakeBounded/Audit.lean)). Nothing is assumed: the cited finite bound of Kleinberg, Peale and Reingold, Shamir's trick and footnote 1 are proved. No printed statement is false; the slips are in proofs and are listed below.

From GenLimitLean, build this development with

```sh
lake build GenLimit.Paper34_PolynomialTimeMistakeBounded
lake env lean GenLimit/Paper34_PolynomialTimeMistakeBounded/Audit.lean
```

Page numbers are the printed ones, which equal the PDF pages of arXiv v3. Main results are in the namespace `GenLimit.PolynomialTimeMistakeBounded.Results` ([`Results/Overview.lean`](../GenLimit/Paper34_PolynomialTimeMistakeBounded/Results/Overview.lean)). Supporting results are in the same namespace ([`Results/Supporting.lean`](../GenLimit/Paper34_PolynomialTimeMistakeBounded/Results/Supporting.lean)). The definitions are in `GenLimit.PolynomialTimeMistakeBounded`: the model and the two selection rules in [`Definitions.lean`](../GenLimit/Paper34_PolynomialTimeMistakeBounded/Definitions.lean), and the families of Boolean functions in [`Examples.lean`](../GenLimit/Paper34_PolynomialTimeMistakeBounded/Examples.lean).

## Conventions

- **Words and languages.** `Word n := Fin n → Bool`, bits numbered `0, …, n − 1`. The inclusion order `⪯` of Section 5 is Lean's pointwise order (`false < true`). A language is a `Set (Word n)` and a family is a `Generic.LanguageClass (Word n)`; a Boolean function is its set of 1-inputs.
- **Generators.** `Generic.Generator (Word n)`; `Generic.output G x i = G i (x 0, …, x (i − 1))` is the paper's `G(1ⁿ, x₁ … xᵢ)`. A sequence of generators is `SeqGenerator := ∀ n, Generic.Generator (Word n)`. Lean generators are also defined on histories with repeated words; those values never matter, but the selection rules are required on every history (harmless: `proposition_7_on_plays`, …, `proposition_10_on_plays` and `theorem_11_on_plays` in `Results/DistinctHistories` show the same bounds for a generator that follows the rule only on histories of distinct words, the only ones that occur in a play; step-5 audit Probes 1 and 9).
- **Plays (Definition 5).** `ListsExactly x L m` says that `x` is injective on the rounds below `m` and lists exactly `L`, so `m = |L|` (`listsExactly_ncard`). Round `i < m` is a mistake iff `¬ Generic.CorrectAt G L x i`, that is, the output is not in `L ∖ {x 0, …, x (i − 1)}`. `mistakes G L x m` is P29's `mistakeCount` of this trace.
- **Mistake bounds.** `MistakeBoundedOn G F e` bounds the mistakes on every language of `F` and every listing; `MakesAtMostMistakes G F e := ∀ n, MistakeBoundedOn (G n) (F n) (e n)` is Definition 5.
- **Lower bounds.** "The minimal number of mistakes is at least `B`" reads: for every generator there are `L ∈ F` and a listing with at least `B` mistakes. By the bridge `mistakes_le_worstCase` this is a lower bound on P29's worst case.
- **Families.** Conjunctions of literals are subcubes `subcube ρ` for partial assignments `ρ : Fin n → Option Bool`; parities are `parityLanguage I c = {x | xorOn I x ≠ c}` with `I` nonempty; symmetric functions are the languages invariant under every permutation of the variables; a 2-clause is an ordered pair of literals and a 2-CNF a finite set of them; disjunctions of 3 literals allow repeated literals; `maxterms L` are the maximal words outside `L`; `monotoneFamily n q` are the upper sets with at most `q` maxterms; decision-tree size is the number of leaves.

## Scope

The 24 numbered items, as formalized (F), core only (C) or not formalizable (N):

| Paper | Page | Class | Lean declaration | Status / reason |
| --- | --- | --- | --- | --- |
| Theorem 1 | 4 | C | `theorem_1` | rule form, bound `p(n)(n + 1)`; running time dropped |
| Corollary 2 | 4 | C | `corollary_2` | rule form, bound `p(n)(n + 1)`, size = leaves; running time dropped |
| Theorem 3 | 4 | N | none | needs polynomial time and one-way functions; without time it fails (`disjunction3_log_mistakes`) |
| Remark 4 | 4 | N | none | about running time only; its counting part is `disjunction3_log_mistakes` |
| Definition 5 | 5 | F | `MakesAtMostMistakes`, `MistakeBoundedOn` (Definitions) | faithful |
| Definition 6 | 5 | C | `PolyMistakeGeneratable` (Definitions) | time-free form only; automatic for families of size `2^poly(n)` (`polyMistakeGeneratable_of_hasExpPolySize`) |
| Proposition 7 | 6 | C | `proposition_7`; `proposition_7_sharp` (DistinctHistories) | rule form, bound `n + 1`; the paper's `n` is `proposition_7_sharp`; running time dropped |
| Proposition 8 | 6 | C | `proposition_8` | rule form, bound `n`; running time dropped |
| Proposition 9 | 6–7 | C | `proposition_9`; `proposition_9_sharp` (DistinctHistories) | rule form, bound `n + 1`; the paper's `n` is `proposition_9_sharp`; running time dropped |
| Proposition 10 | 7 | C | `proposition_10` | rule form, bound `4n² + 1`; running time dropped |
| Theorem 11 | 8–9 | C | `theorem_11`; `minCountRule_exists` (Supporting) | rule form, bound `q(n + 1)`; running time dropped |
| Lemma 12 | 8–9 | F | `lemma_12` (formalizes), `lemma_12_board` (Supporting) | proved; `lemma_12` covers a number created and erased in the same step, `lemma_12_board` only numbers that survive the step |
| Lemma 13 | 9 | C | `lemma_13`; `mistakeBoundedOn_iInter` (Supporting) | same generator, bound `(2n)³ · e`; running time not modelled. The hypothesis bounds the mistakes on `disjunction3Family`, which also contains the shorter disjunctions and the tautologies (so `univ`); if the paper means exactly three literals on distinct variables, a bound on that smaller family does not obviously bound the mistakes on `univ`, so `lemma_13` is weaker than the printed lemma in that reading |
| Lemma 14 | 9 | N | none | needs circuits and Circuit-SAT → 3-SAT; without time the open regime is trivial (`open_regime_zero_mistakes`) |
| Lemma 15 | 9–10 | N | none | needs signatures, PPT forgers and Katz's Theorem 3.5; the counting step is `exists_correct_of_mistakes_le` |
| Assumption 16 | 10–11 | N | none | a statement about PPT algorithms |
| Lemma 17 | 11–12 | N | none | probability analysis needs PPT; the number-theoretic steps `shamir_trick`, `pow_bijective_of_coprime_totient` and the counting step are proved |
| Proposition 18 | 12 | N | none | purely computational: without time, unions of `2^poly(n)` families are again MBLG |
| Definition 19 | 13 | N | none | no PAC or time framework |
| Corollary 20 | 13 | N | none | needs PAC learning and polynomial time |
| Definition 21 | 13 | N | none | no PPT framework |
| Proposition 22 | 13–14 | N | none | the MBLG half without time is `open_regime_zero_mistakes`; the rest is cryptographic |
| Proposition 23 | 14–15 | F | `proposition_23`; `proposition_23_harmonic` (Supporting) | proved, `(p/2) ln(Q/p)` for `1 ≤ p ≤ Q`, any finite universe |
| Corollary 24 a–e | 15–16 | F | `corollary_24_a` … `corollary_24_e`; `corollary_24_a_literals`, `corollary_24_b_explicit` | proved, explicit constants |

Polynomial running time and circuit claims are out of scope. In the registry the C items have a full component (the mistake bound of the selection rule) and a none component (polynomial running time), and the N items have none coverage with the reason; a provides-core link on an N card (for example `open_regime_zero_mistakes`) shows what the time-free content is and is not counted as coverage.

Unnumbered claims that are formalized:

| Paper | Page | Lean declaration | Status |
| --- | --- | --- | --- |
| Kleinberg, Peale and Reingold [15]: `⌈log₂ s⌉` mistakes on `s` languages | 2–3 | `kpr_finite_mistake_bound` (Supporting) | proved, with the stronger `⌊log₂ s⌋`, from P29's weighted step |
| Without time every `2^poly(n)`-size family is learnable | 3 | `mistakeBoundedOn_of_ncard_le`, `polyMistakeGeneratable_of_hasExpPolySize` (Supporting) | proved |
| Maxterms of a monotone decision-tree function ≤ 0-leaves | 4 | `maxterms_ncard_le_zeroLeaves`, `zeroLeaves_le_leaves`, `decisionTreeMonotoneFamily_subset` (Supporting) | proved, for every decision tree (see printed errors, item 9) |
| Monotone functions with one maxterm are the disjunctions of variables | 4 | `monotone_one_maxterm_iff` (Supporting) | proved |
| KPR makes `O(log n)` mistakes on disjunctions of 3 literals | 4 | `disjunction3Family_ncard_le`, `disjunction3_log_mistakes` (Supporting) | proved, `⌊log₂((2n)³)⌋` |
| Shamir's trick [21] | 11 | `shamir_trick` (Supporting) | proved, in any commutative group |
| Footnote 1: `x ↦ xᵖ` permutes `Z_N^*` when `gcd(p, φ(N)) = 1` | 12 | `pow_bijective_of_coprime_totient` (Supporting) | proved |

The steps of the proofs are also stated in `Results/Supporting.lean`: `mistakeBoundedOn_mono`, `mistakes_le`, `listsExactly_ncard`; the safe guess is realizable and correct (`exists_versionSpaceGuess`, `versionSpaceGuess_correctAt`) and errs only at exhausted moments (`versionSpaceGuess_mistakes_le_exhausted`); the paper's search sets are Core's `commonCore` (`commonCore_conjunctionFamily`, `commonCore_parityFamily`, `mem_symmetricFamily_iff`, `commonCore_symmetricFamily`, `commonCore_twoCNFFamily`); the analysis of Proposition 23 (`harmonic_tail_ge_half_log`, `harmonic_tail_ge_ratio`); and the richness claims of Corollary 24 (`isRich_monotoneConjunctionFamily`, `isRich_monotoneFamily`, `isRich_symmetricFamily`, `isRich_twoCNFFamily`).

The claim cards, with source assessments, are in [`registry/papers/P34.json`](../../registry/papers/P34.json): 31 cards, 11 full, 9 partial (the C items) and 11 none (the N items).

## Level 1 decisions (9 December 2026)

1. **Rule form of the upper bounds.** Propositions 7–10, Theorem 11, Theorem 1 and Corollary 2 say that a family is polynomial-time MBLG. Each is stated about the paper's algorithm, written as a selection rule: the rule is realizable, and every generator following it meets an explicit bound. Running time is dropped. The rules are `VersionSpaceGuess F G` (whenever the core `⋂{L ∈ F : S ⊆ L}` of the seen words `S`, Core's `Generic.commonCore`, has an unseen word, output one) for Propositions 7–10, and `MinCountRule G` (a safe guess above a seen word when possible; at a crucial moment, a maximal unseen word output the fewest times at earlier crucial moments) for Theorem 11, Theorem 1 and Corollary 2. The bare existence form ("some generator makes `O(·)` mistakes") would follow from the Kleinberg–Peale–Reingold bound (`mistakeBoundedOn_of_ncard_le`) and would say nothing about the paper.
2. **Propositions 7 and 9 keep `n + 1`.** The Lean bound is `n + 1`, within the paper's `O(n)`. The paper's own count `n` is also correct, so it is not a slip: in Proposition 7, if `L` fixes `k` coordinates, the exhausted rounds `i ≥ 1` give at most `n − k` mistakes and a round-0 mistake forces `k ≥ 1`; in Proposition 9, with `L` the union of a set `W` of weight levels, they give at most `|W| − 1` and a round-0 mistake forces `|W| ≤ n`. The Lean proofs use the simpler count: at most one mistake at round 0 plus at most `n` exhausted rounds afterwards. The paper's count `n` is proved as `proposition_7_sharp` and `proposition_9_sharp` (`Results/DistinctHistories`, adopted from step-5 audit Probe 8); the frozen Overview stays at `n + 1`.

In step 2, `theorem_1` and `corollary_2` were aligned with decision 1 (from "some generator following the rule has the bound" to the rule form); no other statement changed.

## Bridges to shared definitions

In [`Bridges.lean`](../GenLimit/Paper34_PolynomialTimeMistakeBounded/Bridges.lean), namespace `GenLimit.PolynomialTimeMistakeBounded.Bridges`:

| Bridge | Connects to |
| --- | --- |
| `truncatedTrace`, `mistakes_eq_mistakeCount_truncated` | P29 `MistakeBounded.mistakeCount` at any horizon `≥ m` |
| `mistakes_le_iff_totalMistakesAtMost` | P29 `MistakeBounded.TotalMistakesAtMost` |
| `Play`, `worstCase`, `mistakeBoundedOn_iff_worstCase_le` | P29 `MistakeBounded.worstCaseMistakes`: Definition 5 is a bound on P29's worst case |
| `mistakes_le_worstCase` | lower bounds of Section 9 as lower bounds on P29's worst case |
| `corollary_24_a_worstCase` | Corollary 24 a in P29's terms |
| `wordToList_mem_binaryWords`, `wordToList_injective` | Support `binaryWords` |

Core is reused directly: `Generic.CorrectAt` defines mistakes, `Generic.commonCore` defines the safe guess, Core's `commonCore_subset_of_mem_versionSpace` proves `versionSpaceGuess_correctAt`, and Core's padded history `Generic.historyThenFallback` lists a finite list in the adversaries of Section 9. P29 is reused for the mistake count and for the finite KPR bound (`updateWeight`, `weightedScore`, `updated_active_weight_le`).

## Proof files

All proofs are in [`Proofs/`](../GenLimit/Paper34_PolynomialTimeMistakeBounded/Proofs/); `Results/Overview.lean` and most of `Results/Supporting.lean` are thin wrappers.

| File | Content |
| --- | --- |
| `Plays` | listings and the mistake count: listed words lie in the language, the seen words, the count as a filtered count, dependence on a prefix only, extension of a listing of a sublanguage |
| `SafeGuessBounds` | Propositions 7–10: a rank of the seen words that grows at every exhausted round (positions of disagreement, the dimension of the affine span, occupied weight levels, 2-clauses false on some example) |
| `ParityAlgebra` | words as vectors over `ZMod 2`; parity languages as affine hyperplanes; the affine-span rank and the core of the parity family |
| `Families` | weights and permutations (Proposition 9), the `(2n)²` ordered 2-clauses (Proposition 10), 3-CNFs as intersections of at most `(2n)³` disjunctions (Lemma 13) |
| `Maxterms` | maxterms and decision trees (p. 4, monotonicity not needed), disjunctions of variables, intersections of `q` disjunctions have at most `q` maxterms |
| `Game` | Lemma 12 with the potential `Λ(B) = Σ_{a ∈ B} (2^a − 1)` |
| `MinCountExists` | a generator following `MinCountRule`, by recursion on the history length |
| `MinCountBound` | Theorem 11: mistakes only at crucial moments on maxterms; the counters follow the game with numbers |
| `KPR` | the finite Kleinberg–Peale–Reingold generator and its `⌊log₂ |F|⌋` bound from P29's weighted step |
| `Staged` | ST5: a list without repetitions, as Core's padded history, lists the set of its entries |
| `RichAdversary` | Proposition 23: the chains `A_k = ⋂_{l ≥ k} B_{π l}` of the random-permutation adversary, listed stage by stage |
| `LowerBounds` | Corollary 24 a–d from Proposition 23, and the constant `c = 1/8` of part b |
| `ParityAdversary` | Corollary 24 e: the random-parity adversary and the count over `r ∈ {0,1}ⁿ` |

Three general files are new under [`GenLimit/Support/`](../GenLimit/Support/):

| File | Content |
| --- | --- |
| `CountingEstimates` | harmonic tails (`log_succ_ratio_le_harmonic_tail`, `half_log_le_log_succ_ratio`, `sum_stages_eq_harmonic_tail`); the middle binomial coefficient `2ⁿ ≤ (n + 1) C(n, ⌊n/2⌋)` (`two_pow_le_succ_mul_choose_half`); `C (n+1)^(k+1) e^{n/4} ≤ 2ⁿ` eventually (`eventually_poly_mul_exp_le_two_pow`); a rank that strictly grows at selected rounds (`card_filter_add_le_of_rank`) |
| `PermutationPositions` | `card_perm_late_mul`: an index determined by the first `i` positions of a permutation and not among them lies in the last `p` positions for exactly `p · Q!/(Q − i)` permutations (the conditional-uniformity step of Proposition 23, as counting) |
| `StagedHistories` | `sample_succ_eq_insert`; Core's padded history on prefixes (`historyThenFallback_of_lt`, `historyThenFallback_prefix_eq`, `sample_historyThenFallback_prefix`); the staged listing `stagedList` of a growing chain and its four lemmas |

The step-4 refactor moved these lemmas out of `Proofs/` (the former `Proofs/Analysis.lean` and parts of `Plays`, `Staged` and `RichAdversary`) and replaced the paper-local padded list `listStream` by Core's `Generic.historyThenFallback`. No statement in `Results/` changed.

[`Probes.lean`](../GenLimit/Paper34_PolynomialTimeMistakeBounded/Probes.lean) contains non-vacuity checks: a constant generator errs once on `{1} ⊆ {0,1}¹`, so a zero mistake bound can fail; the constant-1 function is a conjunction, a symmetric function, a 2-CNF and a monotone function with no maxterm; `x₁` is a parity and `{10}` is not symmetric; the constant 0 has the single maxterm `1ⁿ` and `x₁ ∨ ⋯ ∨ xₙ` the single maxterm `0ⁿ`; the coordinate sets are pierceable and conjunctions of two variables are `(1, 2)`-rich; a two-step play of the game with numbers attains Lemma 12; and "query `x₁`" is a monotone 2-leaf decision tree.

## Printed errors and corrections

No printed numbered statement is false. The slips are in proofs and prose:

1. **Corollary 24 e (p. 16).** The averaging charges a probability-½ mistake to every stage `k = 1, …, n − 1`, but when `r₁ = ⋯ = r_k = 0` the set `S_k(r)` is empty and those stages are all round 0, so round 0 is counted more than once. Recounting (round 0 once, with mistake probability at least `½ − 2⁻ⁿ`, plus `½ · P[r₁ … r_k ≠ 0]` for each stage) gives exactly `(n − 1)/2` on average, so the printed bound stands; `r = 0` gives the empty language, which is not in the family. `corollary_24_e` follows the recount (`Proofs/ParityAdversary.lean`).
2. **Lemma 13's proof (p. 9).** It counts only outputs outside `ϕ` and forgets repeated outputs. This is harmless: a repeated output is a mistake for every `D_j` and can be charged to `D₁` (`m ≥ 1`). The proof also silently uses that a listing of `ϕ` extends to a listing of each `D_j`, which holds over the finite universe (`mistakeBoundedOn_iInter` has `[Finite α]`).
3. **Lemma 13 with no clause.** For `ϕ` with no clause the reduction needs a tautological 3-clause `(ℓ, ¬ℓ, ℓ)` in the family; the Lean family has it because repeated literals are allowed.
4. **Proposition 9's proof (pp. 6–7).** "At most `n` connected components" is loose: `L = {0,1}ⁿ` has `n + 1`. The conclusion "at most `n` mistakes" is still correct (Level 1 decision 2).
5. **Lemma 12's proof (pp. 8–9).** The coin argument is loose at the end ("each 0-level coin can be converted into a 1-level coin only one at a time"). A rigorous potential is `Λ(B) = Σ_{a ∈ B} (2^a − 1)`: each step raises `Λ` by at most one, which gives `2^{pick j} ≤ j + 1` exactly (`Proofs/Game.lean`).
6. **Proposition 23's proof (pp. 14–15).** Typos: "pearcable" and "piearcable" for "pierceable".
7. **Corollary 24 a, c, d (pp. 15–16).** The proofs use `p = n/2` and leave odd `n` implicit; `p = ⌊Q/2⌋` gives `p(Q − p)/Q ≥ (Q − 1)/4` for both parities of `Q`.
8. **Conclusion (p. 16).** "The suggestion of Kleinberg, Peale, and Reingold does take into account the computational complexity of generation" reads as a slip for "does not": the next sentence says the paper "fills this gap". Prose, not a claim card.
9. **Unused hypothesis (Lean, p. 4 remark).** `maxterms_ncard_le_zeroLeaves` keeps the frozen hypothesis `hT` (the function is monotone), but the proof does not use it: the bound holds for every decision tree (`Proofs/Maxterms.lean`). The build shows one unused-variable linter warning for it.
10. **Lemma 17's proof (p. 12).** The good round `i` is said to lie in `1, …, n`; it ranges over `0, …, p(n)` (at most `p(n)` of the first `p(n) + 1` rounds are wrong). Cosmetic.
11. **Proposition 22 (p. 13).** The language consists of pairs `(i, y) ∈ {1, …, n} × {0,1}^{p(n)}`, so its words have length `⌈log₂ n⌉ + p(n)`, not `n`; a re-indexing of the family is needed to fit Definition 6. Cosmetic, not formalized.
12. **Conclusion (p. 16), second slip.** Generation is said to be impossible in polynomial time "unless" one-way functions exist; it should be "if" (item 8 is the "does take into account" slip in the same paragraph). Prose.
13. **Theorem 11's proof (p. 8).** The claim that every element of `M` has a seen word directly above it fails for `1ⁿ` while it is unmarked (it is in `M` and has nothing above it); the count becomes `|M| ≤ n·i + 1`. The running-time claim is unaffected and not formalized.

Minor notes, not errors: the proof of Theorem 11 also gives `q · n` mistakes when `q ≥ 1` (then there are at most `2ⁿ − 1` crucial moments); the paper quotes Kleinberg, Peale and Reingold as `⌈log₂ s⌉`, and Lean proves the stronger `⌊log₂ s⌋`.

### Modelling choices recorded for review

- **Explicit constants** replace `O(·)` and `Ω(·)`: `n + 1`, `n`, `n + 1`, `4n² + 1` (Propositions 7–10), `q(n + 1)` (Theorem 11), `(p/2) ln(Q/p)` with `1 ≤ p` (Proposition 23), and `(n − 1)/4`, `c · n · p(n)` with `c = 1/8` for large `n`, `(n − 1)/4`, `(C(n,2) − 1)/4`, `(n − 1)/2` (Corollary 24 a–e).
- **"For any polynomial `p(n)`"** is any function `p` in Theorems 1 and 11 and Corollary 2 (one generator works for every `p`, as the paper's algorithm does not depend on `p`), and a function with `p n ≤ C (n + 1)^k` in Corollary 24 b.
- **Decision-tree size** is the number of leaves. This is at most the number of nodes, so the upper bound covers either convention.
- **Disjunctions of 3 literals** allow repeated literals, so shorter disjunctions and tautologies are in the family; only `lemma_13` and `disjunction3_log_mistakes` use the family.
- **The selection rules are required on all histories,** including histories with repeated words; realizability is unaffected, and the requirement is harmless (`bound_of_rule_on_injective_histories`, `theorem_11_on_plays`). `MinCountRule` reads the generator's own earlier outputs, so `minCountRule_exists` uses recursion on the history length.
- **Proposition 23** is stated over any finite universe and in existence form: the paper's expectation over a random permutation becomes a count over all `Q!` permutations, and some permutation attains the average.
- **Corollary 24 e** assumes `n ≥ 1` (for `n = 0` the parity family is empty). Corollary 24 a is for conjunctions of variables, as printed; `corollary_24_a_literals` transfers it to Proposition 7's family.

## Cited external results

| Cited result | Where | Lean |
| --- | --- | --- |
| Kleinberg, Peale and Reingold [15]: `⌈log₂ s⌉` mistakes on `s` languages | pp. 2–4 | proved as `kpr_finite_mistake_bound` (`⌊log₂ s⌋`), from P29's `updated_active_weight_le` |
| Shamir [21], the gcd trick | p. 11 | proved as `shamir_trick` |
| `x ↦ xᵖ` permutes `Z_N^*` (footnote 1) | p. 12 | proved as `pow_bijective_of_coprime_totient`, via Mathlib's `powCoprime` |
| `C(n, ⌊n/2⌋) ≥ 2ⁿ/(n + 1)` | p. 15 | proved as `Support.CountingEstimates.two_pow_le_succ_mul_choose_half` |
| Rompel [20] / Katz [12, Theorem 3.5]: one-way functions give strongly unforgeable signatures | Lemma 15, Theorem 3 | not stated (no PPT framework); not assumed |
| Strong RSA [5] (Assumption 16) | Lemma 17 | not stated; not assumed |
| Circuit-SAT → 3-SAT, Horn-SAT [9], Littlestone [17, 18], Blum [6], Valiant [22] | Lemma 14, Proposition 18, Corollary 20, Proposition 22 | not used by any formalized statement |

## Not formalized

- **Running time.** Every "polynomial-time" requirement: the paper's search procedures (subcube enumeration, Gaussian elimination, the swap search, 2-SAT calls, the maintenance of `M` in Theorem 11).
- **Theorem 3, Remark 4, Lemmas 14, 15 and 17, Assumption 16.** The cryptographic lower bound and its reductions need polynomial time, circuits, one-way functions or strong RSA. Without time, 3-literal disjunctions need only `⌊log₂((2n)³)⌋` mistakes and the open regime needs none, so these statements have no time-free content beyond the steps listed above.
- **Section 8 (Proposition 18, Definitions 19 and 21, Corollary 20, Proposition 22).** Closure under union and the comparison with PAC learning are computational statements.
- **Prose.** The introduction, the comparison of PAC, online and mistake-bounded models in Section 1, Section 10 and its open question on polynomial-size monotone circuits.
