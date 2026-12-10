# Language Generation Beyond Adversarial Examples

Debmalya Panigrahi, Fan Wei and Ian Zhang. [arXiv:2612.00881v1](https://arxiv.org/abs/2612.00881v1) (1 December 2026, cs.DS). The library registers this paper as P48 [PWZ 26b]. It introduces two models of language generation in the limit besides the adversarial one: in **active** generation the enumeration of the target is chosen in favour of the generator, and in **neutral** generation it is induced by a fixed global ordering of the universe. It proves the hierarchy `Adv_NR = Adv_R ⊊ Neu_NR ⊊ Neu_R ⊊ Act_NR ⊊ Act_R = All`, with and without repeated outputs, and strict active and neutral `k`-generation hierarchies.

Every numbered theorem, corollary and definition is formalized and proved, except the cited Theorem B.8 (stated as a proposition, not proved) and the proof-internal Claim B.7 and Lemmas B.9–B.11 (proof steps, not stated as theorems); Lemmas 3.3, 3.10 and B.4–B.6 are proved too. Every theorem depends only on `propext`, `Classical.choice` and `Quot.sound` ([`Audit.lean`](../GenLimit/Paper48_BeyondAdversarialGeneration/Audit.lean)). Two cited theorems are proved in the library rather than assumed: the infinite hypergraph Ramsey theorem (Theorem B.3) and the Erdős–Hajnal free-set theorem. The third, the Erdős–Rado canonical Ramsey theorem (Theorem B.8), is not proved; it is the proposition `ErdosRado1950`, and no Lean result uses it: Lemma B.6 and Theorem B.1 are proved without it (`Proofs.lemma_B_6_core`), and their statements take no hypothesis for it. No printed statement is false.

From GenLimitLean, build this development with

```sh
lake build GenLimit.Paper48_BeyondAdversarialGeneration
lake env lean GenLimit/Paper48_BeyondAdversarialGeneration/Audit.lean
```

Page numbers are the printed ones; the PDF page is the printed page plus one (arXiv v1, SHA-256 `7dc710eff1c236ccb932fd64ecd9130813631b584b45b4353fe8067f3eb27210`). Main results are in the namespace `GenLimit.BeyondAdversarialGeneration.Results` ([`Results/Overview.lean`](../GenLimit/Paper48_BeyondAdversarialGeneration/Results/Overview.lean)). Supporting results are in the same namespace ([`Results/Supporting.lean`](../GenLimit/Paper48_BeyondAdversarialGeneration/Results/Supporting.lean)). The definitions are in `GenLimit.BeyondAdversarialGeneration`:

- the three models, repetition, identification and density: [`Definitions.lean`](../GenLimit/Paper48_BeyondAdversarialGeneration/Definitions.lean);
- the witness collections, `IsCanonicalOn` and the proposition `ErdosRado1950`: [`Examples.lean`](../GenLimit/Paper48_BeyondAdversarialGeneration/Examples.lean).

## Conventions

- **No probability.** The three models are deterministic and differ only in who picks the enumeration of the target: every enumeration (adversarial), the one induced by a fixed global ordering (neutral), or some enumeration chosen for the generator (active).
- **Universe.** `α : Type u`. The paper's universe is countably infinite, WLOG `ℕ = {1, 2, …}` (p. 4).
  - `[Countable α]` is added where the proofs use countability: Theorems 3.1, 3.9 and C.2, Lemma B.4, and `Adv ⊆ Act`. In the neutral model countability comes with the ordering `α ↪ ℕ`.
  - `[Infinite α]` is added where a generator must exist: Theorem 3.1, the conjunct `Act_R = All` of Theorem 1.1, Lemma B.4 and the remark after Theorem C.2 (Level 1 decision 1). The library's `Generator α` is empty when `α` is empty, so without it these four statements fail for `α = PEmpty` and `C = ∅`.
  - Separations are stated over Lean's `ℕ`, which contains `0`. Witness languages avoid `0` where the arithmetic needs positive integers (`tailEven`, `tailOdd`, `coSingleton`, `sumClass`, the block sets of Theorem 4.1).
- **Collections and enumerations.** A collection is `Generic.LanguageClass α = Set (Set α)`, possibly uncountable; "every language is infinite" is `Generic.UUS C`. An enumeration is P38's `HallucinationRates.Enumeration x L` (injective, with range `L`); repeated inputs are never allowed.
- **Time.** `Generic.output G x t` is `G` on the first `t` examples, so Lean time `t` is the paper's time `t`. Lean generators also have an output on the empty history (`t = 0`), which no statement uses: the no-repetition condition compares only outputs at times `1 ≤ s < t`, and `k`-generation for `k = 0` appears only inside `∀ k, ¬ …`, where it follows from `k = 1`. Theorem D.3 and Lemma B.4 assume `1 ≤ k`.
- **Repetition (Definition 2.7).** `CorrectIn .R G L x t` is Core's `CorrectAt` (the output is in `L` and is not among the first `t` inputs). `CorrectIn .NR` adds the printed formula: the output differs from every output at times `1 ≤ s < t`, wrong ones included. This agrees with the prose ("each successful output differs from previous outputs"), since a correct output always differs from a wrong one.
- **Global orderings.** `GlobalOrder α := α ↪ ℕ`, read as `u ≺ v ↔ ord u < ord v`. These are exactly the orderings of type ω, which the paper needs but does not say. `natOrder` is the identity of `ℕ`. The induced enumeration of an infinite language exists and is unique (`orderedEnumeration_existsUnique`), so "the induced enumeration" and "every increasing enumeration" agree.
  - The ordering is part of the data, as on p. 5. Inclusions are stated for every ordering.
  - Theorem 3.8 and the witnesses of `Adv_R ⊊ Neu_NR` and `Neu_R ⊊ Act_NR` in Theorem 1.1 hold for every ordering of `ℕ`.
  - Theorems 3.5, 5.1 and 5.2 and the witness of `Neu_NR ⊊ Neu_R` use the natural order of `ℕ`, as the paper's constructions do.
- **Identification (Definition C.1).** A countable collection is an `ℕ`-indexed family `F`; success is semantic (`F (output) = F i`), and a finite collection is covered by repeating indices.
- **Density (Appendix D).** On `ℕ` with the natural order: the output set is `{output G x (t + 1)}` (all outputs at paper times `t ≥ 1`, wrong ones included), and its lower density is Core's `lowerDensity` relative to the increasing enumeration of `K`, which is P38's `lowerBreadth` (`rfl`). The paper allows any ordering, but its proofs use `K = {y₁ < y₂ < ⋯}`.

## Scope

The 40 numbered items, as formalized (F), cited and not proved (C) or not stated (N):

| Paper | Page | Class | Lean declaration | Status / reason |
| --- | --- | --- | --- | --- |
| Theorem 1.1 | 2 | F | `theorem_1_1` | ten conjuncts; the neutral classes are read relative to the ordering (see Conventions); `Act_R = All` has `[Countable α] [Infinite α]` |
| Theorem 1.2 | 2 | F | `theorem_1_2` | Theorems 4.1 and 4.2 |
| Theorem 1.3 | 2–3 | F | `theorem_1_3` | Theorems 5.1 and 5.2, natural order |
| Definition 2.1 | 4 | F | `ActivelyGenerates`, `ActivelyGeneratable`, `EventuallyCorrect` | faithful |
| Definition 2.2 | 4 | F | `ActivelyKGenerates`, `ActivelyKGeneratable`, `ActivelyUniformlyGeneratable`, `CorrectFrom` | faithful; `k = 0` exists in Lean only |
| Definition 2.3 | 5 | F | `GlobalOrder`, `natOrder`, `IsOrderedEnumeration` | order type ω made explicit |
| Definition 2.4 | 5 | F | `NeutrallyGenerates`, `NeutrallyGeneratable` | faithful |
| Definition 2.5 | 5 | F | `NeutrallyKGenerates`, `NeutrallyKGeneratable`, `NeutrallyUniformlyGeneratable` | faithful |
| Definition 2.6 | 5 | F | `AdversariallyGenerates`, `AdversariallyGeneratable` | faithful; with repetition it is P10's model on injective presentations |
| Definition 2.7 | 6 | F | `Rep`, `CorrectIn` | the printed formula |
| Theorem 3.1 | 6 | F | `theorem_3_1` | `[Countable α] [Infinite α]` |
| Theorem 3.2 | 7 | F | `theorem_3_2`; `theorem_3_2_witness`, `theorem_3_2_diagonal` (Supporting) | as printed; equation (1) zero-based |
| Lemma 3.3 | 7–8 | F | `lemma_3_3` (Supporting); `Support.exists_infinite_closedOff` | proved; the general form is in Support |
| Theorem 3.4 | 10 | F | `theorem_3_4` | any universe and any ordering |
| Theorem 3.5 | 11 | F | `theorem_3_5`; `theorem_3_5_witness` (Supporting) | strings coded by rank (`hashCode`) |
| Theorem 3.6 | 12 | F | `theorem_3_6` | `ℕ`-indexed unions |
| Corollary 3.7 | 13 | F | `corollary_3_7` | the same without repetition |
| Theorem 3.8 | 14 | F | `theorem_3_8` | stronger than printed: neutral for every ordering |
| Theorem 3.9 | 15 | F | `theorem_3_9` | `[Countable α]`; no `UUS` needed |
| Lemma 3.10 | 15 | F | `lemma_3_10` (Supporting) | lists of distinct strings |
| Theorem 4.1 | 18 | F | `theorem_4_1`; `theorem_4_1_witness`, `theorem_4_1_eq8`, `theorem_4_1_eq9` (Supporting) | witness on `Finset ℕ`, transported to `ℕ` |
| Theorem 4.2 | 20 | F | `theorem_4_2`; `theorem_4_2_witness` (Supporting) | witness on `ℕ × Finset ℕ`, transported to `ℕ` |
| Theorem 5.1 | 21 | F | `theorem_5_1`; `theorem_5_1_witness` (Supporting) | natural order |
| Theorem 5.2 | 21 | F | `theorem_5_2`; `theorem_5_2_witness` (Supporting) | natural order |
| Theorem B.1 | 26 | F | `theorem_B_1` (Supporting), from `lemma_B_5` and `lemma_B_6` | unconditional: Lemma B.6 is proved without Theorem B.8 |
| Theorem B.2 | 26 | F | `theorem_B_2` (Supporting) | names the witness, all infinite subsets of `ℕ` |
| Theorem B.3 | 27 | F | `theorem_B_3` (Supporting); `Support.infiniteRamsey` | [Ram30], proved |
| Lemma B.4 | 28 | F | `lemma_B_4` (Supporting) | `[Countable α] [Infinite α]`, `1 ≤ k` |
| Lemma B.5 | 28 | F | `lemma_B_5` (Supporting) | proved from Lemma B.4 |
| Lemma B.6 | 28–33 | F | `lemma_B_6` (Supporting), proof `Proofs.lemma_B_6_core` | proved without Theorem B.8 |
| Claim B.7 | 29 | N | none (`Proofs.exists_antiClosed` replaces it) | a step inside the proof of Lemma B.6 |
| Theorem B.8 | 30 | C | `ErdosRado1950`, `IsCanonicalOn` (Examples) | [ER50, Theorem I], cited and not proved; used by no Lean proof |
| Lemma B.9 | 30 | N | none (`Proofs.exists_homogeneous` replaces it) | a step inside the proof of Lemma B.6 |
| Lemma B.10 | 31–33 | N | none (`Proofs.seed_exists` proves its counting in an abstract form) | a step inside the proof of Lemma B.6 |
| Lemma B.11 | 33 | N | none (`Proofs.exists_free_tail` replaces it) | a step inside the proof of Lemma B.6 |
| Definition C.1 | 34 | F | `ActivelyKIdentifies`, `ActivelyKIdentifiable` | semantic success |
| Theorem C.2 | 35 | F | `theorem_C_2` | `[Countable α]`, `ℕ`-indexed family |
| Definition D.1 | 36 | F | `ActivelyGeneratesWithLowerDensity`, `outputSet`, `outputLowerDensity` | on `ℕ` with the natural order |
| Theorem D.2 | 36–37 | F | `theorem_D_2` | on `ℕ` with the natural order |
| Theorem D.3 | 37 | F | `theorem_D_3`; `ActivelyKGeneratesWithLowerDensity` | on `ℕ`, `1 ≤ k`; the `k`-version of Definition D.1 is not printed |

Unnumbered claims with their own cards:

| Paper | Page | Lean declaration | Status |
| --- | --- | --- | --- |
| Erdős–Hajnal free-set theorem [EH58, Theorem 10], quoted in the proof of Lemma 3.3 | 7–8 | `erdos_hajnal_free_set` (Supporting); `Support.exists_infinite_freeSet` | proved |
| Finite unions, after Corollary 3.7 | 14 | `neutrallyGeneratable_union` (Overview) | proved, with or without repetition |
| The converse noted before Lemma B.4 | 27 | `lemma_B_4_converse` (Supporting) | proved |
| Every countable collection is actively 1-generatable without repetition, after Theorem C.2 | 35 | `countable_activelyOneGeneratable_NR` (Supporting) | proved, `[Countable α] [Infinite α]` |

`Results/Supporting.lean` also states the model inclusions that Theorem 1.1 uses without a number: `NR ⊆ R` in each model (`correctIn_R_of_NR`, `…Generatable_R_of_NR`), `Adv ⊆ Neu ⊆ Act` (`neutrallyGeneratable_of_adversarially`, `activelyGeneratable_of_neutrally`, `activelyGeneratable_of_adversarially`), monotonicity in `k` and `k`-generation ⇒ generation in the limit, and the step "assume `G` never outputs an input" of pp. 15 and 29 (`adversarial_fresh_normalization`).

The claim cards, with source assessments, are in [`registry/papers/P48.json`](../../registry/papers/P48.json): 44 cards, 39 full and 5 none (Theorem B.8, cited; Claim B.7 and Lemmas B.9–B.11, proof-internal).

## Level 1 decisions (9 December 2026)

The user accepted the four recommended answers of the step-2 review. The statements were frozen after exactly these changes.

1. **`[Infinite α]` stays where it was added**: `theorem_3_1`, the last conjunct of `theorem_1_1`, `lemma_B_4` and `countable_activelyOneGeneratable_NR`. It is the paper's countably infinite universe.
2. **Infinite hypergraph Ramsey (Theorem B.3) and the Erdős–Hajnal free-set theorem are proved, not assumed.** The general results are in [`Support/InfiniteRamsey.lean`](../GenLimit/Support/InfiniteRamsey.lean) (`infiniteRamsey_nat`, `infiniteRamsey`) and [`Support/FreeSets.lean`](../GenLimit/Support/FreeSets.lean) (`exists_infinite_freeSet_nat`, `exists_infinite_freeSet`, and the general Lemma 3.3: `exists_infinite_closedOff_one`, `exists_infinite_closedOff`). The paper-facing `theorem_B_3`, `erdos_hajnal_free_set` and `lemma_3_3` are one-line applications. `erdos_hajnal_free_set` and `lemma_3_3` keep the hypotheses `1 ≤ a`, `1 ≤ b` and `1 ≤ r i` of the printed statements, which the proofs do not use.
3. **Erdős–Rado (Theorem B.8) is the named proposition `ErdosRado1950`** (in `Examples.lean`, next to `IsCanonicalOn`), with the source in its docstring. At Level 1, `lemma_B_6` and `theorem_B_1` took it as their first argument `hER`.
   - After the decision, step 3 proved Lemma B.6 **without** it: `Proofs.lemma_B_6_core : ∀ k ≥ 2, ¬ ActivelyKGeneratable .R (k - 1) (sumClass k)` uses one finite-colour infinite Ramsey theorem, Lemma 3.3 and the counting of Lemma B.10 (see Proof files). `lemma_B_6` and `theorem_B_1` are proved through it.
   - **The user approved dropping the unused hypothesis `hER : ErdosRado1950` (10 December 2026)**, so `lemma_B_6` and `theorem_B_1` now state the printed results with no cited hypothesis. The card of Theorem B.8 itself has none coverage: the cited general theorem is not proved.
   - `lemma_B_6_core` and `lemma_B_6` are both linked with the role `formalizes`; they have the same statement, which is the printed lemma.
4. **The strictness conjunct `Act_NR ≠ Act_R` of `theorem_1_1`** reads `∃ C, UUS C ∧ ActivelyGeneratable .R C ∧ ¬ ActivelyGeneratable .NR C`, so that each strictness conjunct carries both sides.

No other statement in `Results/`, `Definitions.lean`, `Examples.lean` or `Bridges.lean` changed in steps 2–4.

## Bridges to shared definitions

In [`Bridges.lean`](../GenLimit/Paper48_BeyondAdversarialGeneration/Bridges.lean), namespace `GenLimit.BeyondAdversarialGeneration.Bridges`:

| Bridge | Connects to |
| --- | --- |
| `adversariallyGenerates_R_iff_P10`, `adversariallyGeneratable_R_iff_P10` | P10 `UnionClosedness` generation on injective presentations (definitional) |
| `adversariallyGeneratable_R_of_generatableInLimit`, `generatableInLimit_of_adversariallyGeneratable_R` | Core `Generic.GeneratableInLimit`, where inputs may repeat; the converse runs the generator on first occurrences with P12's `NoiseLossFeedback.repetitionAdapter` (its `[Countable α]` is not used) |
| `neutrallyKGenerates_of_isUniformGeneratorAt`, `adversariallyGenerates_of_isUniformGeneratorAt`, `activelyUniformlyGeneratable_of_uniformlyGeneratable` | P02 and Core uniform generation |
| `neutrallyGeneratable_of_nonuniformlyGeneratable` | P02 non-uniform generation; the remark of p. 5 |
| `oracleFamily_adversariallyGeneratable` | P01, KM's theorem |
| `countable_adversariallyGeneratable_NR` | P04's no-repetition theorem for countable collections (used in Theorem 5.2) |
| `adversariallyGeneratable_R_iff_finiteErrorGeneratable`, `adversariallyGenerates_NR_of_noOutputRepetitions`, `outputLowerDensity_eq_lowerBreadth` | P38 finite-error generation, no output repetitions and lower breadth |
| `allInfinite_not_adversariallyGeneratable` | consistent with P38's Theorem 1.3; derived from Theorems 3.2 and 3.9 |
| `eventuallyCorrect_R_iff_freshGeneratesInLimit`, `eventuallyCorrect_NR_iff_novelGeneratesInLimit` | Core `OnlineGeneration` (the NR version shifts Core's round by one) |
| `isOrderedEnumeration_natOrder_iff` | Core's increasing enumeration `Nat.nth (· ∈ K)` |
| `p10_union_not_adversariallyGeneratable`, `p10_union_neutrallyGeneratable` | P10's union witness on `ℤ`, the input of Theorem 3.8 |

## Proof files

All proofs are in [`Proofs/`](../GenLimit/Paper48_BeyondAdversarialGeneration/Proofs/). `Results/Overview.lean` and most of `Results/Supporting.lean` are one-term wrappers. The step-2 blueprint had 61 lemmas (27 small, 26 medium, 8 large), all proved.

| File | Content |
| --- | --- |
| `Transport` | the three models are invariant under a bijection of the universe; moves the witnesses of Theorems 3.8, 4.1 and 4.2 to `ℕ`, and Theorem 3.1 and Lemma B.4 from `ℕ` to any countably infinite universe |
| `Signalling` | the descent generator of Theorems 3.1, D.2 and D.3 and Lemma B.4, staged enumerations, the padding of Appendix D, Theorem C.2 and the remark after it |
| `Diagonal` | Theorem 3.2: equation (1) by Lemma 3.3 on all templates, and the diagonal language |
| `Blocks` | the block construction of Theorems 4.1, 4.2 and B.2, equations (8) and (9) |
| `NeutralWitnesses` | the witnesses of Theorems 3.5, 5.1 and 5.2 |
| `Adversarial` | Lemma 3.10 |
| `AdversarialNR` | Theorem 3.9: selection lists through a fixed surjection `ℕ → List α` |
| `NeutralToActive` | Theorem 3.4: the bound `F(n)`, equation (5) and the coded intervals |
| `NeutralUnion` | Theorem 3.6 and Corollary 3.7 in one theorem (`neutral_union r`) |
| `Hierarchy` | Theorem 3.8 |
| `AppendixB` | Lemmas B.4 (from `Signalling`), B.5 and B.6 |
| `AppendixBProof` | Lemma B.6 without Theorem B.8: templates, `exists_homogeneous`, `exists_free_tail`, `seed_exists`, `exists_antiClosed`, `lemma_B_6_core` |
| `Dedup` | the bridge to Core's generation with repeated inputs, through P12's `repetitionAdapter` |

Five general files are new under [`GenLimit/Support/`](../GenLimit/Support/), all in the namespace `GenLimit.Support`:

| File | Content |
| --- | --- |
| `InfiniteRamsey` | the infinite hypergraph Ramsey theorem for finitely many colours, inside any infinite set (`infiniteRamsey_nat`, `infiniteRamsey`); Mathlib has none |
| `FreeSets` | the Erdős–Hajnal free-set theorem (`exists_infinite_freeSet`) and the general Lemma 3.3 (`exists_infinite_closedOff`) |
| `InjectiveChoice` | a sequence of infinite sets has an injective choice function (`exists_injective_mem_of_infinite`) |
| `Asymptotics/SquarePositionDensity` | points of square rank in an infinite `K ⊆ ℕ` have upper density `0` in `K` (`upperDensity_squarePositions_eq_zero`) |
| `ListHistories` | a generator run on a list equal to a stream prefix returns the stream output (`apply_list_eq_output`) |

The step-4 refactor moved the last three out of `Proofs/Signalling` and `Proofs/Dedup`, and replaced three local constructions by library code:

- stage decoding (`exists_stage`, `stage_unique`) now uses `Support.FiniteBlocks.encode`;
- an enumeration extending a given prefix (`exists_enumeration_extending`) is `Support.prefixThenTarget`;
- the first-occurrence generator `dedupGen` is P12's `NoiseLossFeedback.repetitionAdapter`, and its correctness is P12's `limit_withoutRepetitions_to_withRepetitions`.

The surjection `ℕ → List α` of Theorem 3.9 was already Mathlib's `exists_surjective_nat`. The local `listOut` of `AdversarialNR` (a generator applied to a list) duplicates `FiniteWitness.listOutput` and is kept, since that module would add `Mathlib.Tactic` to the import closure. No statement in `Results/` or `Bridges.lean` changed.

[`Probes.lean`](../GenLimit/Paper48_BeyondAdversarialGeneration/Probes.lean) contains non-vacuity checks:

- the rank coding of Theorem 3.5 on short strings and the enumeration order of p. 11;
- under `natOrder`, the identity is the only induced enumeration of `ℕ`;
- one generator that neutrally 0-generates `{ℕ}` with repetition but not without, and one whose empty-history output is ignored by the no-repetition condition;
- `{ℕ}` is neutrally and actively 0-generatable without repetition and adversarially generatable with repetition; a constant family is actively 0-identifiable;
- the lower bound of Theorem 5.1 at `k = 2`.

Adopted from the independent audit (10 December 2026):

- `zero_level_strictly_stronger` (with `parityClass`, `parityClass_uus`, `parityClass_one_NR`, `parityClass_not_zero_R`): Lean's `k = 0` is strictly stronger than the paper's smallest level `k = 1`; this is harmless, since `k = 0` occurs only inside `∀ k, ¬ …`;
- `theorem_3_4_needs_uus` (with `finiteClass_neutral`, `finiteClass_not_active`, `no_enumeration_of_finite`): Theorem 3.4 is false without `UUS C`;
- `empty_universe` and `uus_empty_of_finite`: why `[Infinite α]` is needed;
- `eq9_needs_card`: the `k`-set premise of equation (9) cannot be dropped on `Finset ℕ`;
- `parity_not_canonical`, `isCanonicalOn_mono`, `erdosRado_implies_twoColourRamsey`, `erdosRado_one`: `ErdosRado1950` is not vacuous, `IsCanonicalOn` is a real restriction, and the `m = 1` case holds;
- `constant_output_density_zero`: the density-1 condition of Definition D.1 is not automatic.

## Printed errors and qualifications

No printed statement is false. The following are qualifications and slips of the printed text (items 1–7 from the step-1 table and the step-2 pre-audit, items 8–12 from the independent audit), recorded on the cards:

1. **The neutral classes depend on the ordering.** Theorem 1.1 writes `Neu_NR` and `Neu_R` as plain classes, but the ordering is part of a collection (p. 5). Lean reads the inclusions for every ordering and states each separation for the ordering the paper's proof uses (see Conventions).
2. **Definition 2.3 does not say that the ordering has type ω**, which the induced enumeration and Theorem 3.6 need; `GlobalOrder α := α ↪ ℕ` makes it explicit.
3. **Definition 2.7.** The prose compares with earlier successful outputs, the formula with all earlier outputs. They agree (see Conventions).
4. **Theorem B.8 as restated (p. 30)** asks `Γ` to be injective on all `|D|`-subsets of `M`, slightly more than Theorem I of [ER50]. It is still true after thinning `M`. No Lean proof uses it.
5. **Theorem D.3** uses "actively `k`-generatable with lower density 1", which is not printed as a definition; Lean uses correctness from time `k` and density along the same enumeration.
6. **The empty universe.** Statements that conclude `∃ G` fail for an empty universe; the paper's universe is countably infinite, so Lean adds `[Infinite α]` (Level 1 decision 1).
7. **Theorem 5.2 holds for every ordering.** The step-2 pre-audit observed that `coSingletonClass` is not neutrally `k`-generatable under any ordering. The paper claims the natural order only, and so does Lean.

8. **Theorem 3.1 and Lemma B.4 (pp. 6, 34): the descent generator can output `0`.** It outputs `d_m − d_{m−1} − 1`, which is `0` for consecutive descents, and `0 ∉ ℕ₊`, so `G` is not literally a map `U⋆ → U`. Harmless: any fixed string will do. Lean outputs `d − d′ − 2` (see below).
9. **Lemma B.10 (p. 31): "`s ≤ k`" should be "`s ≤ r = k − 1`".** At `s = k` the exponent `k − s − 1` is negative. A tuple in `[N]^r` and a template have at most `r` distinct entries, so the bound is right; "`O(sN^{k−1}) = O(N^{k−1})`" should read "a sum of `r` terms `O(N^{k−1})`".
10. **Theorem 5.2 (p. 21): the no-repetition claim is not covered by the cited [KM24].** The proof says the class is countable, "so it is adversarially generatable in the limit"; the theorem claims generation without repetition, which needs Theorem 3.9 (or [CP25a]). Lean uses P04's no-repetition theorem (`countable_adversariallyGeneratable_NR`).
11. **Lemma B.9 (p. 30)** applies Theorem B.8 (which needs `m ≥ 1`) to every template, including templates with no variable (`s(π) = 0`); their colourings are trivially constant. A minor omission.
12. **Theorems D.2 and D.3 (pp. 36–37): "by induction, every element of `P_i` is larger than `s_{i−1}`"** is true but not argued: `min P_i = y_{2^c}` with `c ≥ s_{i−1}`, and the rank of `s_{i−1}` in `K ⊆ ℕ₊` is at most `s_{i−1} < 2^c`.

### Construction changes recorded for review

The statements are unchanged; these are differences between the Lean constructions and the paper's.

- **Theorem 3.1.** The generator outputs `d − d′ − 2` where the paper outputs `d − d′ − 1`. Over Lean's `ℕ ∋ 0` this lets the adversary send the signal `0`, at the cost of one more rising example per stage.
- **Theorem D.2.** The padding strings are taken at positions `j²` of the increasing enumeration of `K`; the paper uses positions `2^j`. Both have density `0`.
- **Lemma B.6.** The paper's proof makes every template colouring canonical by Theorem B.8 (Lemma B.9), builds the language by a forbidden-set recursion (Lemma B.11) and uses Claim B.7. The Lean proof colours each `r`-set by the truncated values of `g` on all templates and rearrangements, a finite colour set, so the infinite Ramsey theorem suffices (`exists_homogeneous`). Lemma 3.3 on all template maps gives the tail (`exists_free_tail`), and the counting of Lemma B.10 is proved by decoding (`seed_exists`).
- **Theorem 3.5.** The paper's strings are coded by their rank, an order-preserving map that is not onto `ℕ`. Numbers that are not codes lie in no language and are never correct outputs.
- **Theorems 4.1 and 4.2.** The witnesses live on `Finset ℕ` and `ℕ × Finset ℕ`, larger than the paper's universe of `k`-sets. Equation (9) carries the premise that the output is a `k`-set, which is automatic on the paper's universe.

## Cited external results

| Cited result | Where | Lean |
| --- | --- | --- |
| Infinite hypergraph Ramsey theorem (Frank P. Ramsey 1930, Theorem A) | Theorem B.3; Theorem B.2 | **proved**: `Support.infiniteRamsey`, `theorem_B_3` |
| Erdős–Hajnal free-set theorem (Paul Erdős and András Hajnal 1958, Theorem 10) | proof of Lemma 3.3 | **proved**: `Support.exists_infinite_freeSet`, `erdos_hajnal_free_set` |
| Erdős–Rado canonical Ramsey theorem (Paul Erdős and Richard Rado 1950, Theorem I) | Theorem B.8, proof of Lemma B.6 | **cited, not proved**: the proposition `ErdosRado1950`, a hypothesis of no Lean result; Lemma B.6 is proved without it |
| Steve Hanneke, Amin Karbasi, Anay Mehrotra and Grigoris Velegkas [HKMV25] (P10): a union that is not generatable in the limit | Theorem 3.8 | reused from the library (`p10_union_not_adversariallyGeneratable`) |
| Moses Charikar and Chirag Pabbaraju [CP24] (P04): countable collections without repetition | used by the Lean proof of Theorem 5.2 (the paper cites [KM24] there; its no-repetition part needs Theorem 3.9 or [CP25a]) | reused from the library (`countable_adversariallyGeneratable_NR`) |

## Not formalized

- **The Erdős–Rado canonical Ramsey theorem** (Theorem B.8), cited and not needed by any Lean proof.
- **Claim B.7 and Lemmas B.9–B.11**, steps inside the paper's proof of Lemma B.6 about objects built in that proof. The Lean proof uses different steps.
- **The remark before Theorem 3.4** that 1-generation is the strongest possible statement (p. 10): informal, since 0-generation is not a paper notion.
- **Prose and figures.** The introduction, the related work, Section 6, the AI usage statement and Figures 1–2.
- **No human correspondence audit** has been recorded.
