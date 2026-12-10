# Private Uniform Language Generation

Di Wang and Peng Ye. [arXiv:2611.00797v1](https://arxiv.org/abs/2611.00797v1) (31 October 2026, cs.LG). The library registers this paper as P45 [WY 26]. A uniform generator receives `n` distinct examples from an unknown language of a class `C` on a countable set and must output, with probability 1, an infinite subset of the language that avoids the examples. The paper characterizes when this is possible under approximate differential privacy: exactly when the closure dimension `CDim(C)` and the new nested branching dimension `NBDim(C)` are both finite (Theorem 1.1).

Every numbered item is stated. Every one is proved except two cited lower bounds for private interior point, both from Mark Bun, Kobbi Nissim, Uri Stemmer and Salil Vadhan (arXiv:1504.07553v2, Lemmas B.3 and B.4). They are **cited results assumed, not proved**:

- Lemma 6.4 for `n ≥ 2` is the explicit hypothesis `Lemma64InteriorPoint`;
- Lemma 6.9 is the explicit hypothesis `BNSV15Lemma69`.

Only `lemma_6_4`, `lemma_6_5`, `lemma_6_10`, `theorem_6_1`, `theorem_1_3`, `theorem_1_1_mp` and `theorem_1_1` take them. These are conditional results, not unconditional ones. Lemma 6.4 for `n = 1` is proved. Theorem 1.1 (⇐), the upper bound (Theorems 1.2, 5.16 and 5.17) and every other result need neither hypothesis. Algorithm 1 is defined in its two halves, not as one object, and Section 7 is stated in its Littlestone form. Every theorem depends only on `propext`, `Classical.choice` and `Quot.sound` ([`Audit.lean`](../GenLimit/Paper45_PrivateUniformGeneration/Audit.lean)). No printed error was found.

From GenLimitLean, build this development with

```sh
lake build GenLimit.Paper45_PrivateUniformGeneration
lake env lean GenLimit/Paper45_PrivateUniformGeneration/Audit.lean
```

Page numbers are the printed ones, which equal the PDF pages of arXiv v1 (SHA-256 `ef1c46d52e498b36ab3ac28296d9b8b655dd5fb9b9fa96e59bdde7a9d86babbb`). Main results are in the namespace `GenLimit.PrivateUniformGeneration.Results` ([`Results/Overview.lean`](../GenLimit/Paper45_PrivateUniformGeneration/Results/Overview.lean)). Supporting results are in the same namespace ([`Results/Supporting.lean`](../GenLimit/Paper45_PrivateUniformGeneration/Results/Supporting.lean)). The definitions are in `GenLimit.PrivateUniformGeneration`:

- the model, privacy, uniform generation, the signed closure dimension, `C∞∩` and `log*`: [`Definitions.lean`](../GenLimit/Paper45_PrivateUniformGeneration/Definitions.lean);
- nested branching trees, ranks, `NBDim` and `h_fin`: [`NestedBranching.lean`](../GenLimit/Paper45_PrivateUniformGeneration/NestedBranching.lean);
- cores, profiles, `Ξ_d`, `⪯_d` and barred profiles: [`Profiles.lean`](../GenLimit/Paper45_PrivateUniformGeneration/Profiles.lean);
- robust closures and profile blocks: [`RobustClosure.lean`](../GenLimit/Paper45_PrivateUniformGeneration/RobustClosure.lean);
- interior-point mechanisms and the two cited hypotheses: [`InteriorPoint.lean`](../GenLimit/Paper45_PrivateUniformGeneration/InteriorPoint.lean);
- the example classes of Appendices A, C and D: [`Examples.lean`](../GenLimit/Paper45_PrivateUniformGeneration/Examples.lean).

## Conventions

- **Example space.** `X : Type u` with `[Countable X]` in every result about mechanisms, the paper's standing assumption. Classes are Core's `Generic.LanguageClass X`. "Nonempty class of infinite languages" is `C.Nonempty` and `Generic.UUS C`.
- **Datasets.** A dataset is `S : Fin n → X`, repetitions allowed. `Ŝ` is Core's `sequenceSample S`. "`n` distinct examples from `L`" is an injective `S` with range in `L`.
- **Randomized algorithms.** A `SetMechanism X n` gives a probability measure on `Set X` for every dataset. `Set X` carries Mathlib's product (cylinder) σ-algebra. For countable `X` every output event used is measurable (`GenLimit.Support.RandomSetEvents`).
- **Privacy (Definition 3.4).** `IsPrivate ε δ A` is the library's `Privacy.DifferentiallyPrivate ε (ENNReal.ofReal δ)`, also used by P25:
  - neighbours differ in at most one coordinate, over all of `Xⁿ` (equal datasets count as neighbours: harmless for `ε ≥ 0`, and the only statement with `ε` unrestricted, Theorem 5.17, is proved for every `ε`);
  - the inequality is required for measurable events, as in the paper.
  - `ENNReal.ofReal` sends a negative `δ` to 0, so a sign hypothesis on `δ` is explicit where it matters (Theorem 5.17).
- **Private uniform generatability (Section 3.2).** `ε = 1` and `δₙ = o(1/n)`, read as `n·δₙ → 0` with `δₙ ≥ 0`, for all `n ≥ n₀ ≥ 1`.
- **Signed closure dimension.** `CDimLT C n` means `CDim(C) < n`; `CDimLT C 0` is the case `CDim = −1` (`⋂C` infinite). Core's `HasClosureDimension` merges −1 and 0, and the bridges relate the two. "`n ≥ CDim(C) + 1`" is `CDimLT C n`.
- **Depth.** A nested branching tree's depth counts the nodes on a root-to-leaf path, so a single leaf has depth 1 (Definition 4.1). P02's Littlestone trees, used for `Ldim` in Appendix C, count internal levels.
- **Trees.** `LTree X` has an arbitrary child index type in `Type u`, so infinitely and uncountably branching trees are allowed. Child labels may repeat; the arity bound counts children.
- **Ranks and dimensions** are suprema in `ℕ∞`; `⊤` is `∞`. `h_fin` is the least admissible `h ≥ 1`, `⊤` if none.
- **Profiles and iterated cores** are fuelled recursions on the rank. `profile_spec` proves that they satisfy the printed equations when `NBDim(C) < ∞`. Profiles are `List ℕ`, and `⪯_d` is the Boolean recursion `profLEb`.
- **Constants.** `O(·)` and `Ω(·)` are explicit absolute constants quantified before `X`, `C` and all parameters:
  - `K` in Theorem 1.2;
  - `c` in Theorems 1.3 and 6.1 and in Lemma 6.10;
  - `K = 48` in the threshold form of Theorem 5.16;
  - `K = 96` in the proof of Theorem 1.1 (⇐).
- **Logarithms.** Theorem 1.2 uses `log₂`, Theorem 5.16 natural `ln`. `log*` counts applications of `⌈log₂⌉` (`Nat.clog 2`) until the value is at most 1. This equals the printed `log*` (iterated real `log₂`) for every `n ≥ 1`, so the ceiling is not a deviation.
- **Parameters.** `h_fin` is a natural-number parameter `h` in Section 5 (finite by Lemmas 4.7 and 4.8). Theorem 1.2 holds for every `n` at or above its bound. The kernel of Theorem 5.17 works for every infinite `K`.
- **Lower bounds.** Theorems 1.3 and 6.1 use the generator's guarantee only on injective datasets, as in Definition 3.1; privacy is over all of `Xⁿ`.

## Scope

The 50 numbered items and the unnumbered claims, as formalized (F), core only (C) or not formalized (N):

| Paper | Page | Class | Lean declaration | Status |
| --- | --- | --- | --- | --- |
| Theorem 1.1 | 3 | F | `theorem_1_1`, `theorem_1_1_mp`, `theorem_1_1_mpr`, `Bridges.privatelyUniformlyGeneratable_of_finite`, `Bridges.nbdim_ne_top_of_finite` | proved; `theorem_1_1_mp` and `theorem_1_1` are conditional on the cited `h64`, `h69`; `theorem_1_1_mpr` (⇐) is unconditional |
| Theorem 1.2 | 3 | F | `theorem_1_2` | proved; explicit `K`, every `n` above the bound |
| Theorem 1.3 | 3 | F | `theorem_1_3` | proved, **conditional** on the cited `h64`, `h69`; explicit `c`; `NBDim < ∞` explicit |
| Definition 3.1 | 8 | F | `IsUniformGenerator`, `SetMechanism`, `UniformlyGeneratableRand` | defined |
| Definition 3.2 | 8 | F | `CDimLT`, `Bridges.cdimLT_iff_closureDimensionAtMost`, `Bridges.hasFiniteClosureDimension_iff_exists_cdimLT`, `Bridges.commonCore_empty`, `Bridges.cdimLT_zero_iff`, … | signed form `CDimLT`; bridges to Core's `HasClosureDimension` |
| Theorem 3.3 [RLT25] | 9 | F | `theorem_3_3`, `Bridges.uniformlyGeneratableRand_iff_uniformlyGeneratable`, `Bridges.uniformlyGeneratable_of_private` | cited [RLT25]; proved here in the randomized one-shot model |
| Definition 3.4 | 9 | F | `IsPrivate`, `Bridges.privateAt_iff_differentiallyPrivate` | the library's `Privacy.DifferentiallyPrivate` |
| Privately uniformly generatable (§3.2) | 9 | F | `PrivatelyUniformlyGeneratable` | defined |
| `log*` (§3) | 8 | F | `logStar` | defined |
| `C∞∩` (§4) | 9 | F | `infClosure` | defined |
| Facts about `C∞∩` (§§2, 4, 6) | 4 | F | `subset_infClosure`, `commonCore_mem_infClosure`, `commonCore_subset_of_mem_infClosure`, `sInter_mem_infClosure` | proved |
| Definition 4.1 | 9 | F | `IsNBTree`, `LTree` | defined |
| Definition 4.2 | 9–10 | F | `krank`, `rank` | defined |
| Fact 4.3 | 10 | F | `fact_4_3` | proved |
| Definition 4.4 | 10 | F | `NBDimK`, `NBDim` | defined |
| Lemma 4.5 | 10 | F | `lemma_4_5` | proved (Lemmas A.1, A.2) |
| Definition 4.6 | 10 | F | `hfin`, `HellyAtMost` | defined |
| Lemma 4.7 | 10–11 | F | `lemma_4_7` | proved |
| Lemma 4.8 | 11 | F | `lemma_4_8` | proved, for classes of infinite languages |
| Definition 5.1 | 11 | F | `core` | defined |
| Lemma 5.2 | 11–12 | F | `lemma_5_2` | proved with the standing `NBDim(C) < ∞` explicit |
| Lemma 5.3 | 12 | F | `lemma_5_3` | proved |
| Definition 5.4 | 12 | F | `profile`, `profile_spec` | defined |
| Definition 5.5 | 12 | F | `iteratedCore` | defined |
| `core*(K) ∈ C∞∩` (§5.1) | 12 | F | `iteratedCore_mem` | proved |
| `Ξ_d` and `⪯_d` (§5.1) | 12–13 | F | `Xi`, `profLEb`, `ProfLE` | defined |
| `|Ξ_d| = 2^d`, total order, `profile(K) ∈ Ξ` (§5.1) | 12–13 | F | `Xi_ncard`, `profLE_total_order`, `profile_mem_Xi` | proved |
| Fact 5.6 | 13 | F | `fact_5_6` | proved |
| Lemma 5.7 | 13 | F | `lemma_5_7` | proved |
| Lemma 5.8 | 13–14 | F | `lemma_5_8` | proved |
| Definition 5.9 | 14 | F | `robustClosure`, `robustFamily`, `robustLength` | defined |
| `h_fin ≥ 2` (§5.2) | 14 | F | `two_le_hfin` | proved |
| Lemma 5.10 | 14–15 | F | `lemma_5_10` | proved |
| Lemma 5.11 | 15 | F | `lemma_5_11`, `robustClosure_succ_subset` | proved; the hypothesis `t + 1 < N(C, m)` is kept but not needed |
| Barred profiles and `Ξ` (§5.3) | 15–16 | F | `XiAug`, `augProfile`, `augCore` | defined |
| `|Ξ| = 2^NBDim + 1` (§5.3) | 16 | F | `XiAug_ncard` | proved |
| Lemma 5.12 | 16 | F | `lemma_5_12` | proved |
| Definition 5.13 | 16 | F | `blockLength`, `blockCore` | defined |
| Fact 5.14 | 16 | F | `fact_5_14` | proved |
| Lemma 5.15 | 16–17 | F | `lemma_5_15` | proved |
| Theorem 5.16 | 17–19 | F | `theorem_5_16`, `theorem_5_16_threshold`, `selectionLaw` | proved; the O-form threshold adds `D ≥ 1` (K = 48) |
| Theorem 5.17 | 20 | F | `theorem_5_17`, `exclusionKernel` | proved; `0 ≤ δ` explicit (implicit in the paper) |
| Algorithm 1 | 20 | C | `selectionLaw`, `exclusionKernel` | both halves defined; the composite is built inside the proof of Theorem 1.2, not named |
| Case `CDim = −1` (§5) | 11 | F | `private_generator_of_infinite_intersection` | proved |
| Theorem 6.1 | 21 | F | `theorem_6_1` | proved, **conditional** on the cited `h64`, `h69` |
| Lemma 6.2 | 21 | F | `lemma_6_2` | proved |
| Lemma 6.3 [RLT25] | 21 | F | `lemma_6_3` | proved |
| Lemma 6.4 [BNSV15] | 21 | C | `Lemma64InteriorPoint`, `lemma_6_4_one`, `lemma_6_4`, `FinMechanism`, `interiorProb` | `n = 1` proved (`lemma_6_4_one`); `n ≥ 2` is the cited hypothesis `Lemma64InteriorPoint`; `lemma_6_4` is conditional on it |
| Lemma 6.5 | 21–23 | F | `lemma_6_5` | proved, **conditional** on the cited `h64` |
| Lemma 6.6 | 23 | F | `lemma_6_6`, `NodeWithin` | proved |
| Lemma 6.7 | 24 | F | `lemma_6_7` | proved |
| Corollary 6.8 | 24 | F | `corollary_6_8`, `rank_eq_krank_hfin` | proved; adds `C` nonempty with infinite languages; uses no cited result |
| Lemma 6.9 [BNSV15] | 24 | N | `BNSV15Lemma69` | cited result assumed, not proved: the hypothesis `BNSV15Lemma69` |
| Lemma 6.10 | 25 | F | `lemma_6_10` | proved, **conditional** on the cited `h69` |
| Private learning (§7) | 26 | C | `Bridges.privatelyUniformlyGeneratable_of_littlestone`, `Bridges.private_not_imp_littlestone` | Littlestone form only; private PAC learning not modelled |
| Pure privacy fails (§1.1) | 3 | F | `pure_private_impossible` | proved |
| Non-private size `CDim + 1` (§1.1) | 3 | F | `uniform_generator_exists_iff` | proved |
| Lemma A.1 | 30 | F | `lemma_A_1`, `Examples.intervalClass` | proved |
| Lemma A.2 | 30 | F | `lemma_A_2`, `Examples.spineClass`, `Examples.spineLanguage` | proved |
| Lemma C.1 | 31 | F | `lemma_C_1`, `Examples.omitRowClass`, `Examples.omitRowLanguage` | proved |
| Lemma C.2 | 31–32 | F | `lemma_C_2`, `Examples.finiteExtensionClass` | proved |
| Lemma C.3 | 32 | F | `lemma_C_3` | proved; `hℓ` unused, kept as printed |
| Lemma D.1 | 32–33 | F | `lemma_D_1`, `Examples.prefixClass`, `Examples.prefixLanguage` | proved |
| Lemma D.2 | 33 | F | `lemma_D_2`, `Examples.omitClass`, `Examples.omitLanguage` | proved |

The claim cards, with source assessments, are in [`registry/papers/P45.json`](../../registry/papers/P45.json): 64 cards, 60 full, 3 partial (Lemma 6.4, Algorithm 1 and the Section 7 claims) and 1 none (Lemma 6.9). The "in particular" threshold of Theorem 5.16 is a component of its card.

## Level 1 decisions (9 December 2026)

1. **The two cited interior-point lower bounds are explicit hypotheses** (`InteriorPoint.lean`), following the library's convention for cited external theorems (the P37 Galvin–Prikry and P46 ε-net cards):
   - `Lemma64InteriorPoint`: Lemma 6.4 as printed, for `n ≥ 2`. Lemma 6.4 is attributed to [BNSV15] but is not stated there; it is the paper's own derivation from Lemma B.4 (p. 43 of arXiv:1504.07553v2).
   - `BNSV15Lemma69`: Lemma 6.9 as printed (`∃ c > 0, …, c · log* N ≤ m`), which is Lemma B.3 combined with Lemma B.4 (p. 43).
   - **Lemma 6.4 for `n = 1` is proved** (`lemma_6_4_one`, `N = 2`, `η = (1 − δ)/(2(1 + e^ε))`, any real `ε`). `lemma_6_4` keeps the printed statement for every `n ≥ 1` and is assembled from the two cases.
2. **Theorem 1.1 is split.** `theorem_1_1_mp` is (⇒) and takes both hypotheses; `theorem_1_1_mpr` is (⇐) and takes neither; `theorem_1_1` is the equivalence, with both hypotheses.
3. **Which results carry which hypothesis.**

| Result | `Lemma64InteriorPoint` | `BNSV15Lemma69` | Why |
| --- | --- | --- | --- |
| `theorem_1_1_mp`, `theorem_1_1` | yes | yes | (⇒) needs `NBDim < ∞`: Corollary 6.8 with `h_fin < ∞` (Lemma 6.5) and `NBDim₂ < ∞` (Lemma 6.10) |
| `theorem_1_3`, `theorem_6_1` | yes | yes | `h_fin ≤ n` (Lemma 6.5) and the `log*` bound (Lemma 6.10) |
| `lemma_6_4` | yes | no | the case `n ≥ 2` |
| `lemma_6_5` | yes | no | applies Lemma 6.4 |
| `lemma_6_10` | no | yes | applies Lemma 6.9 with `m = n − 1` |
| every other result, including `theorem_1_1_mpr`, `theorem_1_2`, `theorem_5_16`, `theorem_5_16_threshold`, `theorem_5_17`, `corollary_6_8`, `lemma_4_5` and `lemma_C_3` | no | no | Corollary 6.8 is pure combinatorics |

4. **`theorem_5_17` assumes `0 ≤ δ`.** This was fixed at the step-2 pre-audit, before Level 1 (see the printed-errors section).

No statement changed in steps 3 and 4.

## Bridges to shared definitions

In [`Bridges.lean`](../GenLimit/Paper45_PrivateUniformGeneration/Bridges.lean), namespace `GenLimit.PrivateUniformGeneration.Bridges`:

| Bridge | Connects to |
| --- | --- |
| `cdimLT_iff_closureDimensionAtMost`, `hasFiniteClosureDimension_iff_exists_cdimLT`, `cdimLT_zero_iff`, `cdimLT_iff_lt`, `commonCore_empty` | Core's closure dimension (`ClosureDimensionAtMost`, `HasFiniteClosureDimension`, `HasClosureDimension`) and closure `commonCore` |
| `uniformlyGeneratableRand_iff_uniformlyGeneratable`, `uniformlyGeneratable_of_private` | Core's stream notion `Generic.UniformlyGeneratable` (P02); the second uses only Lemma 6.3 |
| `privateAt_iff_differentiallyPrivate` | P24's PMF-based `PrivateAt` on lists, for discrete outputs and `ε, δ ≥ 0` (`0 ≤ ε` is needed at `n = 0`) |
| `cdimLT_of_subcollectionClosureBound`, `nbdim_ne_top_of_finite`, `privatelyUniformlyGeneratable_of_finite` | P25: its subcollection closure bound, and every finite class is privately uniformly generatable here |
| `privatelyUniformlyGeneratable_of_littlestone`, `private_not_imp_littlestone` | P02's Littlestone trees: the Littlestone form of Section 7 |

The library is reused directly:

- Core for languages, `UUS`, `sequenceSample`, `versionSpace`, `commonCore` and the closure dimension;
- `GenLimit.Support.DifferentialPrivacy` for `Privacy.Neighbors`, `Privacy.DifferentiallyPrivate` and group privacy;
- P02 (`LiRamanTewari`) for Littlestone trees, `commonCore_mono_sample` (closure monotonicity) and `littlestoneShattered_mono`;
- Mathlib for measures on `Set X`, `Measure.bind`, Markov kernels, `Nat.clog` and Hall's theorem.

## Proof files

All proofs are in [`Proofs/`](../GenLimit/Paper45_PrivateUniformGeneration/Proofs/). `Results/Overview.lean` and most of `Results/Supporting.lean` are thin wrappers.

| File | Content |
| --- | --- |
| `PrivacyTools` | the paper-facing names of the privacy tools (exported from `Support.ApproximatePrivacy`) and `IsPrivate.mono` |
| `Closure` | facts about `C∞∩`, the measurable output events (exported from `Support.RandomSetEvents`), Lemmas 6.2 and 6.3 |
| `Trees` | leaves, arity, truncation and relabelling of nested branching trees; Fact 4.3, Lemmas 4.7 and 4.8 |
| `Cores` | `core(K) ⊆ K`, finite ranks under `NBDim < ∞`, Lemma 5.2, and fuel independence of profiles |
| `ProfileOrder` | the recursion `Ξ_{d+1} = Ξ_d ∪ (d+1) :: Ξ_d` and the behaviour of `profLEb` under it |
| `UpperBound` | `selectionLaw` (Algorithm 1, lines 1–3), Theorem 5.16, its threshold form, Theorem 1.2 and Theorem 1.1 (⇐) |
| `Exclusion` | `exclusionKernel` (Algorithm 1, lines 4–5) and Theorem 5.17 |
| `LogStar` | arithmetic of `log*` |
| `InteriorPointOne` | Lemma 6.4 for `n = 1` |
| `HellyObstruction` | Lemma 6.5: a union bound for a finite subfamily with finite intersection (`n ≥ 1`); the other case applies `lemma_6_4` with `h64` |
| `BinaryBranching` | Lemmas 6.6, 6.7 and 6.10 and the pruning step of Corollary 6.8 |
| `LowerBound` | Corollary 6.8, Theorems 6.1, 1.3 and 1.1 (⇒) |
| `StrictChains` | strict chains of labels in nested branching trees, Littlestone trees from strict chains (Lemma C.3), and the `NBDim` bounds by a strictly monotone measure |
| `AppendixExamples` | the trees and facts behind Lemmas A.1, A.2, C.1, C.2, D.1 and D.2 |

Where the proofs differ from the paper:

- **Lemma 5.11** (`robustClosure_succ_subset`) holds for any two supports with `|Ŝ ∖ Ŝ′| ≤ 1` and `h ≥ 1`, without Lemma 5.10.
- **Lemma 5.15** is a direct count of the interior of the σ-block instead of prefix sums.
- **Lemma 6.5**: the union bound covers only the first case (a finite subfamily with finite intersection, `n = 1` and `n ≥ 2`); the second case uses `lemma_6_4` with the hypothesis `h64`.
- **Lemma 6.7** needs no minimal family: when a partial intersection is finite, the next child label takes its role.
- **Lemma 6.10** regroups the binary tree into 16-ary symbols along 4-bit words, takes distinct points from Hall's theorem, and gets privacy from a public-seed mixture (`dp_mixture`).

Four general files are new under [`GenLimit/Support/`](../GenLimit/Support/):

| File | Content |
| --- | --- |
| `ApproximatePrivacy` | for `Privacy.DifferentiallyPrivate`: post-processing (`dp_map`), re-encoding of inputs (`dp_comp`), monotonicity (`dp_mono`), the bound on expectations of `[0, 1]`-valued functions (`dp_lintegral`), composition with a Markov kernel (`dp_bind`), mixtures over a public seed (`dp_mixture`); `|Ŝ ∖ Ŝ′| ≤ 1` for neighbours (`neighbors_sdiff_card`); splitting `List.ofFn` (`ofFn_eq_split`) |
| `RandomSetEvents` | for a random subset `Z` of a countable type: the events `{Z ⊆ L}` and `{Z infinite, Z ⊆ L}` are measurable, `Z ⊆ L` almost surely when every `x ∉ L` is avoided almost surely, and the intersection of two almost-sure events is almost sure |
| `SetFamilies` | strict chains are antitone, and a ℕ-valued measure that strictly decreases along a chain drops by its length; nested families indexed by words, and the finiteness of diverging branches; distinct representatives of infinite sets by Hall's theorem (`exists_injective_mem`) |
| `LogarithmEstimates` | `ln 2 ≤ 1`, `ln x ≤ log₂ x`, and `a + b log₂(2n²) ≤ n` eventually |

The step-4 refactor moved these lemmas out of `Proofs/PrivacyTools`, `Closure`, `UpperBound`, `BinaryBranching`, `Bridges` and `Results/Supporting`. The paper-facing files keep the old names through `export`, so no proof changed. It also replaced two local lemmas by the library's P02 versions (`commonCore_anti` by `LiRamanTewari.commonCore_mono_sample`, `littlestoneShattered_mono` by `LiRamanTewari.littlestoneShattered_mono`). The helpers of `Results/Supporting.lean` that are not in the Level-1 table moved to `Proofs/ProfileOrder`, `Proofs/StrictChains` and `Proofs/AppendixExamples`. No statement in the Level-1 table changed.

[`Probes.lean`](../GenLimit/Paper45_PrivateUniformGeneration/Probes.lean) contains non-vacuity checks:

- `log*` at 1, 2, 3, 16 and 17;
- the order `⪯_d` on `Ξ₁`, `Ξ₂` and `Ξ₃`, and membership in `Ξ_d`;
- a binary nested branching tree of depth 2, so ranks can exceed 1;
- private constant mechanisms, a uniform generator at `n = 0`, and a non-generator;
- both signs of the signed closure dimension;
- `1 ≤ h_fin`, the first case of Definition 5.9, and the interior-point predicate;
- the audit probes (step 5): the cited hypotheses unfolded; the random-entry mechanism, which is `(0, 1/n)`-private and always interior, so `Lemma64InteriorPoint` with `δ ≤ 1/n` (`lemma64_with_le_false`) and `BNSV15Lemma69` with `δ ≤ 1/m` (`lemma69_with_large_delta_false`) are false; the `ε = 0` slices of both hypotheses are proved (`lemma64_eps_zero`, `bnsv69_eps_zero_slice`); the premise of `BNSV15Lemma69` is satisfiable, so its constant is at most 1 (`bnsv69_premise_satisfiable`, `bnsv69_constant_le_one`); and `theorem_5_17` is false without `0 ≤ δ` (`theorem_5_17_needs_nonneg_delta`).

## Printed errors and corrections

No printed error was found, and nothing in the paper is refuted. The step-2 pre-audit agreed. One Lean statement was wrong before Level 1 and was corrected. The other items are qualifications of printed statements, recorded so that a reader can check the Lean forms.

1. **Theorem 5.17 (p. 20): the Lean statement, not the paper.** The draft Lean statement had no sign hypothesis on `δ`. Because `IsPrivate` uses `ENNReal.ofReal δ`, a `δ` with `δ + η ≤ 0` turns both privacy levels into pure privacy.
   - **The counterexample** (by hand, pre-audit): `X = ℕ`, `n = 1`, `ε = 0`, `δ = −1`, `η = 1/2`, `A = Dirac(ℕ)`. The hypotheses hold, but no `(0, 0)`-private `B` can output an infinite subset of `ℕ ∖ {S 0}` almost surely.
   - **Checked in Lean:** `Probes.theorem_5_17_needs_nonneg_delta` proves the statement false without `0 ≤ δ`.
   - **The correction:** `theorem_5_17` assumes `0 ≤ δ`, which is implicit in the paper. Every use has `δ ≥ 0`.
2. **Lemma 5.2 (p. 11): standing hypothesis.** The lemma's statement omits Section 5's standing assumption `NBDim(C) < ∞` (p. 11), and it fails without it. In the rational-interval class of Lemma A.1 every subinterval of `(0, 1)` has infinite rank, so `core((0, 1)) = ∅`. `lemma_5_2` (and the other Section 5 lemmas) state the hypothesis.
3. **Theorems 1.3 and 6.1 (pp. 3, 21): presupposed finiteness.** `Ω(log* NBDim(C))` presupposes `NBDim(C) < ∞`. The Lean statements conclude `NBDim C ≠ ⊤` as well.
4. **Theorems 1.3 and 6.1: different parameter ranges.** Theorem 1.3 has `0 < ε ≤ 1, 0 ≤ δ ≤ 1/(12n)`; Theorem 6.1 has `0 ≤ ε ≤ 1, 0 < δ ≤ 1/(12n)`. Each is stated as printed. The case `δ = 0` of Theorem 1.3 follows from Theorem 6.1, since `(ε, 0)`-privacy implies `(ε, 1/(12n))`-privacy. It is also vacuous by `pure_private_impossible` (claim on p. 3).
5. **Theorem 5.16, "in particular" (p. 17).** The `O`-form threshold fails at `NBDim = 0`: its bracket `NBDim + log 1/ε + log 1/δ` tends to 0 as `ε, δ → 1`, while the explicit threshold stays at least `16h·ln 4`, so no absolute constant works. `theorem_5_16_threshold` adds `D ≥ 1`, which always holds: `NBDim(C) ≥ 1` for every nonempty class of infinite languages. `K = 48` works.
6. **Lemma 6.4 (p. 21): attribution.** It is attributed to [BNSV15] but is not stated there. It is the paper's own derivation (Appendix B) from Lemma B.4 of BNSV15. The pre-audit re-checked the derivation, and it is true. Lemma 6.9 is exactly Lemma B.3 combined with Lemma B.4.
7. **Theorem 1.1 (p. 3) and Section 3.2: `ε = 1` versus `ε < 1`.** Section 3.2 fixes `ε = 1`, while Theorem 1.2 requires `ε < 1`. The (⇐) direction applies Theorem 1.2 at `ε = 1/2` with `δₙ = 1/n²`, and privacy at `ε = 1/2` implies privacy at `ε = 1`. This is harmless.
8. **Lemma 5.11 (p. 15).** The printed hypothesis `t + 1 < N(C, m)` is kept in `lemma_5_11` but is not needed: the inclusion holds for every `t` (`robustClosure_succ_subset`).
9. **Corollary 6.8 (p. 24).** It needs the standing hypotheses that `C` is nonempty with infinite languages (for `h_fin(C) = h_fin(C∞∩)`); they are explicit.
10. **Lemmas 6.2 and 6.3 (p. 21): sample size `n = 0`.** Definition 3.1 does not exclude `n = 0`, and the proofs do not treat it (for `CDim = 0` no nonempty `T` with finite closure exists, and `⟨∅⟩_C` is undefined in Section 3.1). The statements still hold, since the output lies almost surely in `⋂C`. The Lean covers it: `CDimLT` includes `T = ∅`, and `lemma_6_3` holds for all `n`.
11. **The AI-use disclosure (pp. 26–27)** mentions a countable-choice remark. It is irrelevant in Lean, which is classical.

Not paper errors:

- The step-1 table said `0 ≤ ε` was not needed in `privateAt_iff_differentiallyPrivate`. It is needed at `n = 0`, where `PrivateAt` is vacuous but privacy on `Fin 0` fails for `ε < 0` and small `δ`. The hypothesis is kept, so the bridge is correct.
- The step-1 table first described Theorem 5.17 as true with no sign hypotheses (item 1).

### Modelling choices recorded for review

- **Countability.** `[Countable X]` everywhere the paper uses it. Lemma 4.5's "countable class" is read as a countable class on a countable type.
- **Randomness.** Outputs are measures on `Set X` with the cylinder σ-algebra, and privacy is over measurable events, as in Definition 3.4. The paper's own mechanisms have countable support, so nothing is lost.
- **Algorithm 1** is not one Lean object. Its two halves are `selectionLaw` and `exclusionKernel`, and the proof of Theorem 1.2 composes them with `Measure.bind`.
- **"First samples `K = A(S)`, then outputs"** in Theorem 5.17 is `Measure.bind` with a dataset-dependent Markov kernel.
- **Lemma C.2** is stated for any partition of a countable type into three infinite sets `A`, `B`, `D`, which is the printed setting.
- **Lemma C.3**'s "`Ldim(C∞∩) = ℓ`" is "shattered at depth `ℓ` and not at `ℓ + 1`" with P02's trees; only the second half is used.
- **Section 7** is stated only in its Littlestone form.

## Cited external results

| Cited result | Where | Lean |
| --- | --- | --- |
| Interior-point lower bound with margin (paper's derivation from Lemma B.4 of Mark Bun, Kobbi Nissim, Uri Stemmer and Salil Vadhan, *Differentially private release and learning of threshold functions*, FOCS 2015, arXiv:1504.07553v2, p. 43) | Lemma 6.4, `n ≥ 2` | **cited result assumed, not proved**: the explicit hypothesis `h64 : Lemma64InteriorPoint` of `lemma_6_4`, `lemma_6_5`, `theorem_6_1`, `theorem_1_3`, `theorem_1_1_mp` and `theorem_1_1`; the case `n = 1` is proved (`lemma_6_4_one`) |
| Interior-point lower bound `m = Ω(log* N)` (Lemmas B.3 and B.4 of the same paper, p. 43) | Lemma 6.9 | **cited result assumed, not proved**: the explicit hypothesis `h69 : BNSV15Lemma69` of `lemma_6_10`, `theorem_6_1`, `theorem_1_3`, `theorem_1_1_mp` and `theorem_1_1` |
| Raman, Li and Tewari [RLT25]: Theorem 3.3 and Lemma 6.3 | Sections 3.1 and 6 | proved here, in the randomized model (`theorem_3_3`, `lemma_6_3`) |
| Exponential mechanism, post-processing, group privacy | Sections 5.4, 5.5 and the claim on p. 3 | proved (the exponential selection in `Proofs/UpperBound`; `Support.ApproximatePrivacy`; group privacy from `Support.DifferentialPrivacy`) |
| Hall's theorem | Lemma 6.10 | Mathlib |
| Alon, Livni, Malliaris and Moran (2019); Bun, Livni and Moran (2020): private learnability is finite Littlestone dimension | Section 7 | not stated; not assumed |

## Not formalized

- **Lemmas B.3 and B.4 of BNSV15** (interior-point fingerprinting codes), and hence Lemma 6.4 for `n ≥ 2` and Lemma 6.9: explicit hypotheses, as above.
- **Private PAC learning (Section 7).** Only the Littlestone form is stated.
- **Algorithm 1 as one named object.** Both halves are defined.
- **Prose:** the classical Helly number before Definition 4.6, the remaining-gap discussion of Section 7, the related work, and the AI-use disclosure.
