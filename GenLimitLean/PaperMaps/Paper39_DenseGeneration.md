# #39 Dense Generation map

Pinned source: *Dense Language Generation Made Simple: Deterministic,
Randomized, and Multi-Order Algorithms*, Ziyi Cai, Shuangping Li, Yiheng Shen,
Kangning Wang, and Peng Zhang,
[arXiv:2608.01320v2](https://arxiv.org/abs/2608.01320v2).
The source is the supplied `papers/P39_DenseGeneration_v2.pdf` (60 PDF pages),
SHA-256 `8dfc7ada39b62bb79d380331deeb4377035ec35d26b8334c2c6c6a91cb711b08`.
The PDF metadata identifies v2; a revision date is not printed in the supplied
PDF metadata, so none is inferred from the local filename or receipt date.
Source comparison and migration: 5 November 2026. Page references below use
printed page numbers, which are two less than PDF page numbers.

Lean umbrella: `GenLimit.Paper39_DenseGeneration`.
Public entry point: [`Results/Overview.lean`](../GenLimit/Paper39_DenseGeneration/Results/Overview.lean),
namespace `GenLimit.DenseGeneration.Results`.
Canonical declarations retain `GenLimit.PatientMachine`,
`GenLimit.PatientScope`, and `GenLimit.PartialEnumeration`.

**Coverage: all numbered theorems, the appendices, and the multiple-output extensions in arXiv v2.** This is semantic mathematics on indexed families
of infinite subsets of `ℕ`. Theorem 3.15 now includes both achievability and
the deterministic optimality upper bound. Remarks 3.16--3.17, both clauses
of Remark 3.7, and the exact Section 3.1 KM recap are proved as well.
Theorem 2.3 proves the finite Ranking guarantee and Lemma 4.5 gives the
corresponding block reward. Theorem 2.5 supplies low-crossing partitions. The expected and multi-order
density definitions and the deterministic multi-order upper bound are also
formalized. Theorem 2.4 constructs a hard triangular matching instance.
Lemma 4.12 and Theorem 4.4 give one hard oblivious presentation per randomized
strategy. All five block generators are pathwise valid. Theorems 5.2 and 5.3
prove the simultaneous deterministic lower bounds. Theorems 4.2–4.3 prove single-order randomized
achievability for both block-width schedules. Theorem 5.9 gives the same
optimal ratio simultaneously under all orders. Remark 4.14 proves the sharp randomized rate for every positive batch capacity. No executable algorithm or complexity
guarantee is claimed.

## Active interface

The development follows arXiv:2608.01320v2 throughout. Canonical theorem
names use Theorem 3.15 and Appendix B's Lemma B.2/Theorem B.3 numbering.
The predecessor-pairing infrastructure lives in `Abstract/Pairing.lean` and
`Patient/Pairing.lean`; `Patient/Fact313.lean` exposes both clauses of Fact 3.13.
The overview exposes the two clauses of Theorem 3.15, the randomized
upper bound (Theorem 4.4), and Appendix B’s partial-enumeration bound.
Supporting results and the full generation/density variants remain in their
canonical proof modules; the paper umbrella imports the complete development.

Definition 3.2 uses recursive criticality. Remark 3.7 distinguishes it from
the KM/all-consistent definition. Example B.1 uses the specified increasing
multiples-of-four enumeration. Peng Zhang reported a Level 1 human audit of
the two Overview statements and their defining interfaces on 7 November 2026,
at checkpoint `3f0aa55`. Theorem 3.15 is reviewed for achievability only.
Construction/proof correspondence and other result statements are outside
this review; historical audit scopes remain `needs-review`. See the
[human-audit ledger](../AuditRecords/Human/README.md#39-dense-generation-arxiv-v2-theorems-315-and-b3-level-1).

## Public claim coverage

The public theorem wrappers are under `GenLimit.DenseGeneration.Results`;
supporting results are listed by their canonical declarations. `Full` refers
to the stated semantic claim. It does not imply an executable implementation
or a human audit beyond the two statements recorded above.

| Paper item | Lean declaration / file | Coverage | Qualification |
|---|---|---|---|
| Definition 2.1 | `PatientMachine.patientScope_generation_and_lowerDensity` | Full | Its generation conclusion packages eventual target membership, freshness through the current observation and novelty relative to all preceding outputs. |
| Definition 2.2 | `PatientScope.relativeLowerDensity`, `Abstract/TargetDensity.lean` | Full | Core ordered lower density in increasing target order; proved equal to the ambient-prefix liminf for target subsets, including sparse targets. |
| Definitions 3.1, 3.2, 3.5, 3.6 | `Consistent`, `RecursiveCritical`, `IsFocus`, `PatientMachine.State.scope` | Full | Indexed family and zero-based language indices; positive scope on runs. |
| Remark 3.3 | `GenLimit.recursiveCritical_subset_of_le`, `GenLimit.lost_recursiveCritical_suffix`, `GenLimit.new_recursiveCritical_above_survivor` | Full | Includes disappearing suffix and newly critical indices above all survivors; proved for any later time. |
| Lemma 3.4 | `GenLimit.target_eventually_recursiveCritical` | Full | Every exactly presented target is eventually critical. |
| Remark 3.7 | `GenLimit.fixed_scope_one_step`, `GenLimit.CriticalityContrast.remark_3_7` | Full | Recursive fixed-scope stability and an explicit cofinite-family witness for KM instability. The witness is in `Bridges/Paper01ToPaper39.lean`. |
| Definition 3.10 | `PatientMachine.SwitchRound`, `Patient/Pairing.lean` | Full | The arriving value is outside the preceding focus. |
| Patient-scope/backtracking pseudocode, pp. 13--14 | `PatientMachine.run`, `PatientMachine.output` | Full | Semantic/classical machine; total fallback off the paper's on-model inputs. |
| Lemma 3.12 | `GenLimit.PatientMachine.patient_validity`, `GenLimit.PatientMachine.patientScope_generation_and_lowerDensity` | Full | Validity and novelty for the same run; the latter also includes density. |
| Fact 3.13 | `GenLimit.PatientMachine.fact_3_13`, `Patient/Fact313.lean` | Full | Both preceding-focus membership and strict previous-output comparison, at a fresh adversary occurrence in a positive round. Strictness strengthens the printed weak inequality. |
| Lemma 3.14 | `GenLimit.PatientMachine.lemma_3_14` | Full | Operational settled switch losses bounded by `Nat.log2` of target-prefix count; finite initial exceptions excluded. |
| Theorem 3.15: achievability | `GenLimit.DenseGeneration.Results.theorem_3_15`, `GenLimit.PatientMachine.patientScope_generation_and_lowerDensity` | Full | At least `1/2` for arbitrary targets and presentations. |
| Theorem 3.15: optimality / Section 2 upper bound | `GenLimit.DenseGeneration.Results.theorem_3_15_optimality`, `Optimality.deterministic_upper_bound` | Full | Arbitrary deterministic functions of both finite histories and the current observation; the adaptive hard presentation of `ℕ` is bijective. No generator validity assumption is needed. |
| Remark 3.16 | `GenLimit.PatientMachine.Batch.remark_3_16`, `Batch.validity`, `Patient/BatchDensity.lean` | Full | All positive `q`; the `q` smallest fresh focus elements each round, both novelty requirements, and density `q/(q+1)` on arbitrary infinite targets. |
| Remark 3.17 | `GenLimit.PatientMachine.remark_3_17`, `PatientMachine.accurate_times_infinite` | Full | Every tail contains an accurate focus. Equality is equality of languages, allowing repeated indices. |
| Example B.1 | `GenLimit.PartialEnumeration.Counterexample.example_B_1`, `Partial/ExampleB1.lean` | Full | Exact increasing enumeration, odd outputs, failure of eventual validity, and zero target-relative density. |
| Lemma B.2 | `GenLimit.PartialEnumeration.lemma_B_2_generation` | Full | Infinite enumerated subset need not be a member of the original or transformed family. |
| Partial-enumeration sharpness (Section 3.2, citing KW) | `PartialOptimality.partial_upper_bound` | Full | For every real `α ∈ [0,1]`, the two potential targets are an infinite set of density `α` and the full universe. On one and the same injective stream, eventual validity for the smaller target forces density at most `α/2` for the full target. |
| Theorem B.3 | `GenLimit.DenseGeneration.Results.theorem_B_3`, `GenLimit.PartialEnumeration.theorem_B_3_lowerDensity`, `GenLimit.PartialEnumeration.theorem_B_3_with_generation` | Full | Bound `α/2` and an intrinsic parameter-free form, using the same transformed run. |
| Theorem 2.5 and Appendix A | `MultiOrder.theorem_2_5`, `MultiOrder/Partition.lean` | Full | One balanced partition of any nonempty finite set with injective coordinate ranks. All orders and cuts obey the stated real-power bound, including non-power-of-two numbers of groups. |
| Definition 4.1 | `Randomized.lowerDensity`, `Randomized.expectedCount_eq_integral`, `Randomized.lowerDensity_const` | Full | Fixed input, one shared seed, measurable ownership events, expectation of finite-prefix counts before the liminf. Recovers Definition 2.2 on deterministic runs. |
| Theorems 4.2 and 4.3 | `Results.theorem_4_2`, `Results.theorem_4_3` | Full | One measurable finite-history strategy works against every oblivious presentation. The fixed-width theorem retains its finite coefficient. The variable-width strategy attains 1−1/e. |
| Theorem 2.3 and Algorithm 1 | `Matching.theorem_2_3`, `Matching/Ranking.lean`, `Randomized.tendsto_rankingRatio` | Full | The uniform average over permutations of all offline vertices is at least `f(m)` times the size of each feasible offline matching. Rectangular graphs and empty sides are covered. The proof sums finite priority-level credits and averages over column relabelings. |
| Lemma 4.5 | `Randomized.lemma_4_5`, `Randomized.blockMove_eq_some_iff` | Full | Each block move selects its first still-unannounced string. The expectation counts distinct generator-first strings for every fixed adversary permutation. |
| Definitions 4.6, 4.7, 4.9 | `Blocks.reserved`, `Blocks.available`, `Blocks.Complete` | Full | A block stores its priority groups. Availability excludes both announcement histories and every earlier reservation. Completeness means containment of all block elements in the designated prefix. |
| Lemmas 4.8 and C.1 | `Randomized.lemma_4_8`, `Randomized.lemma_C_1` | Full | Fixed and variable single-order blocks use the actual first eligible elements of the focus. Every permutation realization eventually outputs only target elements, with both novelty properties in every round. |
| Lemmas 5.4, D.1 and E.1 | `MultiOrder.lemma_5_4`, `lemma_D_1`, `lemma_E_1` | Full | The three rules pool order heads, pad in the first order and use the balanced partition of Theorem 2.5. Grouped creation permits an arbitrary priority in each group. All three have pathwise validity. |
| Lemmas 4.10 and C.4 | `Randomized.lemma_4_10`, `Randomized.lemma_C_4` | Full | On each pre-creation history, the actual run dominates the finite Ranking game. A fresh product-measure coordinate has the uniform law independently of the history. The restricted-integral inequality includes null histories. |
| Theorem 2.3 / 4.3 constants | `GenLimit.DenseGeneration.Randomized.tendsto_rankingRatio`, `Randomized.tendsto_fixedBlockRatio` | Infrastructure only | Bounds in `[0,1]` and convergence of the explicit finite constants to `1 - 1/exp(1)`. No matching or generation guarantee is inferred from these analytic lemmas. |
| Definitions 5.1 and 5.8 | `MultiOrder.lowerDensity`, `MultiOrder.expectedLowerDensity`, `MultiOrder.expectedLowerDensity_const` | Full | Nonempty finite family of enumeration orders, arbitrary infinite target, minimum after taking a separate liminf in each order. |
| Upper bound following Definition 5.1 | `MultiOrder.deterministic_upper_bound` | Full | For every deterministic history-based generator and every fixed nonempty family of orders, one bijective presentation of the full universe has multi-order lower density at most one half. |
| Definition 5.5 | `MultiOrder.CompleteHead`, `finiteHead_padded` | Full | Completeness means containment of the finite ordered head in the target prefix. In each coordinate this head equals the chosen prefix of the eligible focus. |
| Lemmas 5.6 and D.4 | `MultiOrder.lemma_5_6`, `MultiOrder.lemma_D_4` | Full | For each created target block with a complete head, the proof gives the stated prefix reward including the optional trigger. It derives the actual partner response from chronology, reservations and freshness. |
| Lemmas 4.11, 5.7, C.2, D.2, E.2 | `Randomized.Incomplete`, `MultiOrder.Incomplete` | Full | Distinct exponential waiting counters bound the number of contributing incomplete heads. The finite target cut includes the optional creation trigger. |
| Lemmas C.3, D.3, E.3 | `Randomized.Foci`, `MultiOrder.Foci` | Full | At most twice the integer logarithm of the target prefix size plus one distinct foci occur after settling. |
| Lemmas C.5, D.5, E.5 | `Randomized.SmallBlocks`, `MultiOrder.SmallBlocks` | Full | The original width-class sums and grouped rank bound control the total small-block mass. |
| Theorems 5.2 and 5.3 | `Results.theorem_5_2`, `Results.theorem_5_3` | Full | A single causal generator gives every order the stated lower density on all repetition-free target presentations. Variable widths attain one half with the same algorithm at all accuracies. |
| Lemma E.4 | `MultiOrder.lemma_E_4` | Full | The conditional group rewards and crossing bound give the explicit finite factor on each complete head. |
| Theorem 5.9 | `Results.theorem_5_9` | Full | One measurable strategy on a common seed has pathwise validity and expected lower density at least 1−1/e under every supplied order. |
| Theorem 2.4 | `Matching.Triangular.theorem_2_4`, `tendsto_competitive_cap` | Full | Strict triangular rows on a single column permutation. The expected online reward divided by the exact offline optimum is asymptotically at most 1−1/e. |
| Lemma 4.12 | `Randomized.lemma_4_12`, `normalized_block_cap_tendsto` | Full | One block order bounds all continuations of the fixed input prefix. Earlier expected wins in this block appear explicitly in the finite bound. |
| Theorem 4.4 and Remark 4.13 | `Results.theorem_4_4`, `Randomized.Oblivious.stream_bijective` | Full | A single bijection of the full target works for the probability law of any measurable strategy on finite histories, giving expected lower density at most 1−1/e. |
| Remark 4.14 | `Results.remark_4_14`, `Randomized.Batch.loss_isBigO` | Full | For each positive batch capacity, one shared-seed strategy attains the sharp expected lower density. Every competing strategy has a fixed hard bijection. |
| Appendices C–E | See supporting rows above | Full | The operational algorithms, pathwise losses and conditional rewards prove the variable-width limits. |
| KM recap Fact 3.8 | `GenLimit.DenseGeneration.Recap.fact_3_8`, `Recap/Machine.lean` | Full | The exact recursive-criticality recap, scope equal to round number, and novelty relative to both parties. |
| Example 3.9 | `GenLimit.DenseGeneration.Recap.Example39.output_eq_pow`, `Example39.lowerDensity_eq_zero` | Full | The specified increasing presentation, exact focus and power-of-two outputs, and zero target-relative density. |
| Observation following Fact 3.11 | `Recap.Schedule.zero_density_of_schedule` | Full | Every predetermined monotone unbounded schedule admits a bijective presentation on which all outputs belong to the powers of two and have zero density. Between sparse special rounds the presentation enumerates powers of two. |
| Fact 3.11 | `GenLimit.DenseGeneration.Recap.fact_3_11` | Full | Both previous-focus membership and previous-output comparison, strengthened to strict inequality at a first occurrence. |

The earlier-manuscript Fact 3.12 has the same two local conclusions for the
recursive patient-scope machine. The existing `GenLimit.PatientMachine.fact_3_13`
covers both preceding-focus membership and strict previous-output comparison
for that earlier claim as well. Following the [14 November 2026 adjudication](../AuditRecords/Paper39_DenseGeneration/evidence/adjudication.md),
its registry card records full coverage instead of a missing membership clause.
Derived predecessor-partner lemmas remain separate proof support. This correction
does not cover the public-v1 machine or add human-review credit.

## Relation to prior work

Kleinberg and Wei first established the optimal lower-density guarantee under
partial enumeration in *Language Generation and Identification From Partial
Enumeration* (STOC 2026): if the enumerated subset has relative lower density
`α` in the target, density `α / 2` is achievable and optimal. #39 Dense Generation
gives a simpler patient-scope construction for the achievability guarantee;
the matching partial-enumeration upper bound is proved here by transporting
the sparse greedy adversary to the ranks inside an infinite set of prescribed
density. The Kleinberg--Wei algorithm itself has a different construction.

Audit record: Peng Zhang's completed human reviews, pending scope, historical
paths, and exact source hashes are recorded only in the
[authoritative human-audit ledger](../AuditRecords/Human/README.md).

The #39 Dense Generation development depends on `GenLimit.Core` and imports neither
the `GenLimit.Paper01_LanguageGeneration.Semantic` module nor the
`GenLimit.Paper01_LanguageGeneration.FiniteQuery` module. Its
recursive criticality is defined independently, and Lemma 3.4 is proved
directly from shared consistency stabilization.

## Dependency path

```text
Core ──> GenLimit.Paper39_DenseGeneration.Critical / GenLimit.Paper39_DenseGeneration.Dynamics
  |                  |
  |  GenLimit.Paper39_DenseGeneration.Patient.Machine ──> invariants / validity / history
  |                                           |
  └─> GenLimit.Paper39_DenseGeneration.Abstract counting  Fact 3.13 / departures
                       \                   /
                        charging certificates
                                 |
                       target-density endgame
                                 |
               GenLimit.Paper39_DenseGeneration.Patient.Main
```

The partial-enumeration branch is organized separately while reusing the same
machine and charging infrastructure:

```text
Core.PartialPresentation ──> Partial.Closure ──> Partial.Critical / Validity
                                                    |
                         Partial.Trace / Patient.StableTargetCharging
                                                    |
Abstract.PartialEnumeration / PartialDensity ──> Partial.Certificate
                                                    |
                                               Partial.Main
```

## Indexing and density conventions

The manuscript uses positive integers and one-based language indices.  Lean
uses `ℕ`, strict prefixes `Finset.range n`, and zero-based language indices.
The lower-density denominator is the number of target elements in the ambient
prefix, so the target need not be `Set.univ`. Exact and partial enumeration
use the same `relativeLowerDensity` metric; their paper-facing wrappers select
different generators but do not redefine the metric.

`relativeLowerDensity A K hK` is a thin wrapper around
`KleinbergWei.OrderedLanguage.lowerDensity`, using `OrderedLanguage.increasing`
from `Core/NaturalDensity.lean`. The explicit proof `hK : K.Infinite` supplies
the infinite target required by Core's ordering; each oracle family already
provides it. The abstract certificate density wrappers likewise take a target
infinitude proof; the operational density functions keep their existing
parameters. `relativeLowerDensity_eq_liminf` proves equality with the original
ambient-prefix ratio when `A ⊆ K`, as in every P39 density theorem. Thus the
counting arguments retain their ambient-prefix form while both main theorems
use Core's density definition. This correspondence requires the increasing
target order and does not assert invariance under arbitrary reorderings.

### Patient-scope counter correspondence

This correspondence applies to the v2 pseudocode on printed pp. 13--14.
The historical human review mentioned below used the earlier manuscript.

| Paper object | Lean encoding | Correspondence |
|---|---|---|
| Positive integer `x` | A value `x₀ : ℕ` | `x = x₀ + 1`; consequently the paper prefix `[n] = {1, ..., n}` corresponds exactly to `Finset.range n = {0, ..., n - 1}`. |
| Language `L_j`, `j ≥ 1` | `O.language i` | `j = i + 1`. |
| Initial time `t = 0` | `run O stream 0` | Both are the state before either party has announced a value. |
| Paper round `t ≥ 1` | Lean round argument `r = t - 1` | The adversary's paper-round-`t` announcement is `stream r`, the generator's announcement is `output O stream r`, and the resulting state is `run O stream t`. |
| Observations through paper round `t` | `sample stream t` | Within Lean round `r`, decisions and output availability use `sample stream (r + 1)`, after receiving `stream r`. |
| Scope size `s`, containing `{L₁, ..., L_s}` | `scope = s`, containing indices in `Finset.range s` | The numerical scope size is unchanged; paper membership `j ≤ s` becomes Lean membership `i < s` under `j = i + 1`. |
| Paper focus index `j` | `State.focus = i` | `j = i + 1`; in particular the initial paper focus `L₁` is Lean focus `0`. |
| Focus-change count `τ` | `State.tau` | Both start at `1`.  On an exact-presentation run, Lean leaves `tau` unchanged exactly when the focus is unchanged and otherwise increments it by one. |
| “The focus has not changed during the previous `2^τ` time steps” | `State.age` and the test `2 ^ old.tau ≤ old.age` | The paper has no separate `age` variable.  Lean initializes it to `0`, increments it after a completed round with the same focus, and resets it to `1` after a round that changes focus.  The wait test is made before the next output. |
| Backtrack to paper language `L_j` and set scope size to `j` | Choose Lean index `i = j - 1` and set `scope := i + 1` | The landing focus is included as the last index of the truncated scope. |

Thus a paper output in round `1` is Lean `output O stream 0`, whereas the
post-round-`1` state is Lean `run O stream 1`.  Repeated scope expansion while
the focus remains unchanged also agrees with the paper's per-time-step test:
after the first successful wait, the same test is performed again at the next
time step.  The `age` field is not reset merely because the scope expands.

The counter/index translation was included in the human review. Its
authoritative outcome and boundary are recorded in the
[human-audit ledger](../AuditRecords/Human/README.md); this correspondence
table does not itself assign an audit level.

In Appendix B, `E` is the set actually enumerated and `K` is the true target,
with `E ⊆ K`. The transformed `closure` filters the nonempty finite
intersections that are infinite while preserving their raw binary-code order.
Its Lean indices are zero-based positions in that filtered order, not the raw
binary codes themselves.

## Canonical proof inventory

| Paper item | Lean declaration | Module | Ownership |
|---|---|---|---|
| Consistency, Definition 3.1 | `Consistent` | `GenLimit.Core.Basic` | Core |
| Recursive criticality, Definition 3.2 | `RecursiveCritical` | `GenLimit.Paper39_DenseGeneration.Critical` | #39 |
| Descending chain, Remark 3.3 | `recursiveCritical_subset_of_le` | `GenLimit.Paper39_DenseGeneration.Critical` | #39 |
| Target eventually critical, Lemma 3.4 | `target_eventually_recursiveCritical` | `GenLimit.Paper39_DenseGeneration.Critical` | #39, using Core stability |
| Scoped focus, Definitions 3.5--3.6 | `IsFocus` | `GenLimit.Paper39_DenseGeneration.Critical` | #39 |
| Focus contained in target | `focus_subset_target` | `GenLimit.Paper39_DenseGeneration.Critical` | #39 |
| Patient-scope algorithm | `PatientMachine.run`, `PatientMachine.output` | `GenLimit.Paper39_DenseGeneration.Patient.Machine` | #39 |
| Run invariants | `run_focus_isFocus`, `run_tau_eq_focus_test`, `run_used_eq_outputsBefore` | `GenLimit.Paper39_DenseGeneration.Patient.MachineInvariant` | #39 |
| Scope progress | `target_eventually_in_scope` | `GenLimit.Paper39_DenseGeneration.Patient.Validity` | #39 |
| Lemma 3.12 | `patient_validity` | `GenLimit.Paper39_DenseGeneration.Patient.Validity` | #39 |
| First-announcer partition | `range_subset_first_announcements`, `ownership_disjoint` | `GenLimit.Support.TurnTaking.Announcements`, `GenLimit.Paper39_DenseGeneration.Abstract.GameTrace` | Support/#39 |
| Trace validity | `eventual_validity_and_novelty` | `GenLimit.Paper39_DenseGeneration.Abstract.GameTrace` | #39 |
| Fact 3.13 (earlier Fact 3.12): both clauses | `fact_3_13` | `GenLimit.Paper39_DenseGeneration.Patient.Fact313` | #39 |
| Previous-output comparison support | `previous_output_lt_of_not_lateSwitch` | `GenLimit.Paper39_DenseGeneration.Patient.Pairing` | #39 |
| Fact 3.13 injection | `predecessorPartner_injective_machine` | `GenLimit.Paper39_DenseGeneration.Patient.Pairing` | #39 |
| Prior patient departure | `exists_upwardDeparture_of_critical_lt_focus` | `GenLimit.Paper39_DenseGeneration.Patient.Departure` | #39 |
| Canonical label injection | `certifiedLanding_label_injective` | `GenLimit.Paper39_DenseGeneration.Patient.Departure` | #39 |
| Exponential charging bound | `charging_pow_le_prefix` | `GenLimit.Paper39_DenseGeneration.Abstract.Charging` | General/#39 |
| Concrete Lemma 3.14 data | `settledChargingCertificate` | `GenLimit.Paper39_DenseGeneration.Patient.Charging` | #39 |
| Target-relative Lemma 3.14 | `prefixCount_le_log2_targetCount` | `GenLimit.Paper39_DenseGeneration.Abstract.TargetSwitchCharging` | General/#39 |
| Shared stable-target charging | `PatientMachine.StableTargetRun.chargingCertificate` | `GenLimit.Paper39_DenseGeneration.Patient.StableTargetCharging` | #39 |
| Prefix inequality in Theorem 3.15 | `attackerCount_le_log2` | `GenLimit.Paper39_DenseGeneration.Abstract.PatientScope` | #39 |
| `log₂(n)/n → 0` | `tendsto_natLog2_div` | `GenLimit.Support.Asymptotics.NatLog` | Support |
| Increasing target order and ambient-prefix equality | `OrderedLanguage.increasing`, `OrderedLanguage.increasing_lowerDensity_eq_liminf` | `GenLimit.Core.NaturalDensity` | Core |
| Target-relative lower-density wrapper | `relativeLowerDensity`, `relativeLowerDensity_eq_liminf` | `GenLimit.Paper39_DenseGeneration.Abstract.TargetDensity` | #39, using Core |
| Sparse-target lower-density endgame | `lowerDensity_half_of_target_counting` | `GenLimit.Paper39_DenseGeneration.Abstract.TargetDensity` | General/#39 |
| Abstract arbitrary-target assembly | `theorem_3_15_target` | `GenLimit.Paper39_DenseGeneration.Abstract.TargetMain` | #39 |
| Operational Theorem 3.15 | `patientScope_lowerDensity_half` | `GenLimit.Paper39_DenseGeneration.Patient.Main` | #39 |
| Example B.1 (explicit increasing multiples-of-four order) | `Counterexample.presents_enumeratedLanguage`, `Counterexample.output_eq_odd`, `Counterexample.output_not_mem_trueLanguage` | `GenLimit.Paper39_DenseGeneration.Partial.Counterexample` | #39 |
| Partial-presentation consistency | `candidate_eventually_consistent_iff_presented_subset` | `GenLimit.Core.PartialPresentation` | Core |
| Finite-intersection family | `closure`, `closureCode` | `GenLimit.Paper39_DenseGeneration.Partial.Closure` | #39 |
| Transformed run stays on-model | `closure_onModel` | `GenLimit.Paper39_DenseGeneration.Partial.Critical` | #39 |
| Stable critical target subset | `exists_eventually_critical_subset_target` | `GenLimit.Paper39_DenseGeneration.Partial.Critical` | #39 |
| Lemma B.2 | `lemma_B_2_generation` | `GenLimit.Paper39_DenseGeneration.Partial.Validity` | #39 |
| Partial-enumeration prefix inequality | `enumeratedCount_le_two_mul_defender` | `GenLimit.Paper39_DenseGeneration.Abstract.PartialEnumeration` | General/#39 |
| Abstract Theorem B.3 | `PartialEnumerationCertificate.theorem_B_3` | `GenLimit.Paper39_DenseGeneration.Abstract.PartialDensity` | #39 |
| Operational certificate assembly | `stableTargetRun_nonempty`, `StableTargetRun.partialCertificate` | `GenLimit.Paper39_DenseGeneration.Partial.Certificate` | #39 |
| Operational Theorem B.3 | `theorem_B_3`, `theorem_B_3_lowerDensity` | `GenLimit.Paper39_DenseGeneration.Partial.Main` | #39 |

The exact-presentation declaration is uniform in the family, target index,
and target presentation. The Appendix B declarations are uniform in the
family, target index, and partial presentation `E ⊆ K`; the generator itself
receives neither `E` nor the target index, only the family and observed stream.

The target-relative switch-loss bound uses a deliberate simplification of the
manuscript proof. Rather than proving that all charged blocks are pairwise
disjoint, Lean uses distinct positive `tau` labels: among `m` losses one label
is at least `m`, so its single charge already contains at least `2^m` target
elements. This gives the same logarithmic bound.

## Access-model boundary

The machine follows Definition 3.2 semantically: criticality uses exact
inclusion between infinite languages, and its transitions use classical
choice.  It therefore does not claim a finite-membership-query implementation.
The Appendix B filter must additionally decide whether each finite
intersection is infinite. Although membership in an already selected
intersection is a finite conjunction of original oracle queries, this
filtering and reindexing step is itself classical and noncomputable.


## Integration and verification boundary

The existing umbrella remains imported by `GenLimit.lean`; the current
facade, both READMEs, `CITATION.bib`, and `registry/papers/P39.json` are pinned
to v2. Earlier-manuscript and v1 registry claims remain separately addressable.
The v2 inventory selects 59 claims, all with full Lean proofs. It includes the randomized batch extension in Remark 4.14.

Shared mathematics remains in Core and Support. `Core.NaturalDensity` adds
the increasing target ordering and its proved ambient-prefix correspondence,
so P39 reuses the ordered-density definition shared by the Kleinberg--Wei
developments. This definition-level correspondence is recorded in the local
cross-paper equivalence register; it does not equate the papers' main theorems.
The P01-to-P39 criticality implication and P00-to-P39 generation/identification
separation are preserved. Executability and complexity checklist items are
inapplicable to the declared semantic scope, not silently satisfied.

The maintained proof uses the same classical axiom allowance as the rest of
the library (`propext`, `Classical.choice`, `Quot.sound`), with no paper-local
axioms or proof holes. Historical audit fingerprints retain their original
baselines. The separate Level 1 review of Theorems 3.15 and B.3 is recorded
above and does not renew those historical scopes.


Verification before the Core-density refactor (7 November 2026):

- Targeted builds passed for `Patient.Charging`, `Results.Overview`, and the
  P39 umbrella. These builds produced no warnings.
- The final repository-wide incremental `lake build` passed (3,872 jobs).
- Registry validation passed for 30 papers, 430 claims, and 580 linked
  declarations. The generated Lean registry audit passed with the supporting
  results linked directly to their canonical proof modules.
- The overview contains exactly two explicit theorem statements and no
  `alias` commands. Supporting results remain available through the umbrella;
  the ambient-prefix form of Lemma 3.14 now lives in `Patient.Charging`.
- The declaration index was regenerated with 11,228 declarations. Fourteen
  duplicate overview declarations were removed and Lemma 3.14 was relocated.
  Every retained declaration type, including both main theorem statements,
  and the relocated lemma's type match the pre-edit export exactly.
- The active P39 source scan found no unfinished proofs or paper-local axioms,
  and the source and documentation have no stale references to the removed
  overview declarations.
- Warnings are separate from failures: the full build replayed seven existing
  linter warnings in P17/P31, with none in P39. The preceding edition-cleanup
  verification passed the curated axiom audit and fingerprint checker, with
  the same six existing `needs-review` notices and pre-existing definition-value
  differences. Those checks were not repeated for this overview change;
  historical fingerprint baselines and audit-only anchor names are unchanged.

Verification of the Core-density refactor (7 November 2026):

- Targeted builds passed for `Core.NaturalDensity`, the P39 density modules,
  the P39 umbrella, and both P39 bridges, with no warnings.
- The final repository-wide incremental `lake build` passed (3,873 jobs).
  It replayed the same seven existing P17/P31 linter warnings; Core and P39
  produced no new warnings or failures.
- Registry validation passed for 30 papers, 430 claims, and 580 linked Lean
  declarations. The declaration index was regenerated and validated with
  11,234 declarations, including the new Core definitions and bridge theorems.
- The generated Lean registry audit and all 722 curated logical-dependency
  checks passed.
- The new Core module and P39 sources contain no proof holes or paper-local
  axioms, and the whitespace check passed.
- This refactor adds definition reuse without adding paper claims. The source
  edition, citation, README coverage, and curated claim metadata are unchanged;
  existing human-audit snapshots remain historical baselines.


## Deterministic completion checkpoint (18 November 2026)

This checkpoint expands the active task to all remaining mathematics of the
pinned v2, while keeping the currently unfinished parts explicit. The source
edition, citation and historical human-audit baselines are unchanged.

- `Optimality/Adaptive.lean` defines a causal joint adversary/generator run.
  Ordinary rounds announce the least unused natural; catch-up rounds
  `2^(k+1)` announce the least natural not yet presented. The resulting
  adversary is injective and surjective, including when generator outputs
  repeat. `Optimality/Main.lean` proves the finite credit bound and the
  target-relative `1/2` upper bound. This is a universal obstruction to a
  better guarantee: the single hard target is already an admissible infinite
  language. Deterministic family access is fixed before the history function.
- `Patient/Accuracy.lean` proves Remark 3.17 for the existing machine, by
  choosing the least focus index attained in a tail and showing that
  falsification would force a still smaller focus. It proves equality of
  languages, without assuming distinct language indices.
- `Patient/Batch.lean` selects `q` least available elements in the same
  patient-scope focus each round. The focus transitions do not inspect the
  output history. The batch history contains the single-output history;
  `Patient/BatchDensity.lean` reuses the original switch-loss certificate,
  proves injective q-fold predecessor charging, and derives `q/(q+1)`.
  This proves the operational guarantee, not merely a conditional counting
  certificate. Batch novelty holds both across rounds and within a round.
- `Recap/Machine.lean` implements Section 3.1 with P39 recursive criticality.
  `Recap/Example39.lean` uses the source's positive integer values embedded
  literally in `ℕ` (as Example B.1 does), with zero-based language indices.
  Its actual outputs are `2^(t+1)` and have zero relative density.
- The explicit KM instability witness belongs to the existing P01-to-P39
  bridge; the P39 umbrella still does not depend on P01. Shared announcement
  ownership and finite pairing are reused from `Support.TurnTaking`.
  The P30 sparse adversary has a related proof pattern, but its concrete
  theorem is specialized to its GCG run and timely density, so it is not
  cited as a universal generator theorem.

At the deterministic checkpoint, remaining work included finite online matching and its lower/upper competitive bounds
(Theorems 2.3--2.4), the low-crossing partition construction (Theorem 2.5 and
Appendix A), all randomized statements and algorithms (Theorems 4.2--4.4,
Lemmas 4.5, 4.8, 4.10--4.12, Appendix C), and all simultaneous multi-order
statements and algorithms (Theorems 5.2--5.3 and 5.9, Lemmas 5.4 and 5.6--5.7,
Appendices D--E). The public coverage table above records subsequent proofs.

Verification of the deterministic checkpoint:

- Targeted builds passed for `Patient.Accuracy`, `Patient.Batch`,
  `Patient.BatchDensity`, `Recap.Machine`, `Recap.Example39`,
  `Optimality.Adaptive`, `Optimality.Main`, `Results.Overview`, the P39
  umbrella, and `Bridges.Paper01ToPaper39`. Final targeted builds have no
  warnings or failures.
- The repository-wide incremental `lake build` passed (3,888 jobs for the
  deterministic checkpoint; 3,902 jobs after adding the randomized constants). Warnings
  were the seven existing P17/P31 linter messages; no P39 warning was added.
- Registry validation passed for 30 papers, 433 claims and 595 linked Lean
  declarations. The generated Lean registry audit passed its declaration,
  defining-module and axiom-allowlist checks. The v2 P39 inventory is 24 claims,
  20 full and four open. The declaration index was regenerated and validated
  with 11,363 declarations and 595 claim-linked declarations.
- The source scan found no `sorry`, `admit` or paper-local `axiom` declarations.
  Whitespace checks passed. The source PDF and bibliographic edition are
  unchanged. The public entry point keeps the historical achievability and
  Appendix B statements unchanged; the added optimality wrapper and all new
  supporting results have no human-audit credit.

The mathematical constants for the next randomized stage are in
`Randomized/Constants.lean`: bounds in `[0,1]` and the limiting formulas in
Theorems 2.3 and 4.3 pass their targeted build without warnings. A proved
limiting formula is not a proof of the matching algorithm or the randomized
generation theorem. The unnumbered claim after Example 3.9, about zero-density
counterexamples for every monotone unbounded scope schedule, was open at
that checkpoint. The current schedule theorem covers this observation.


## Matching, partitions and expected density

The supplied v2 uses generator-first ownership in all variants. A single
measurable seed drives a causal play against the fixed input in Definition
4.1. `Randomized.lowerDensity_of_good_fraction` proves the bounded-convergence
step even when the time after which a run settles varies with the seed.
Definitions 5.1 and 5.8 evaluate the same play in every coordinate and then
take the finite minimum. The deterministic multi-order upper bound transports
the actual hard play to the first chosen order, preserving the generator's
dependence on both histories.

For Theorem 2.3 the proof deletes one offline vertex, compares the two
greedy runs, and sums the resulting expected credits over an arbitrary
benchmark matching. The final expectation is over uniform permutations.
For Theorem 2.5 the partition is represented by a mathlib `Finpartition`.
The axis for a split is indexed by the remaining depth. This cyclic ordering
may begin on a different coordinate from the source's first split and
satisfies the same simultaneous crossing bounds. The proof includes
non-power-of-two group counts and the exact constant four.

The two block reductions have different arrival conventions. The strict
future rows of the warm-up give `(m-1) f(m)`. The extra opening move at
creation gives `m f(m+1)`. The latter is a finite experiment for a fixed
block and order. Coupling it to all the adaptively created blocks with
independent fresh permutations was subsequently proved in `Randomized.HistoryLaw` and `Randomized.SingleCredit`.

For the matching upper bound, each deletion removes a column with maximal
expected remaining unmatched mass. A logarithmic potential bounds the online
reward, and the rows admit a matching of exactly `m−1` edges. Lemma 4.12
carries this estimate through a fixed generator history with one common seed.
For Theorem 4.4, the next block after a prefix of size `s` has size `(s+1)^2`.
As in the source's doubly exponential construction, the earlier prefix
contributes a vanishing fraction at block endpoints. The resulting bijection
depends on the generator's law and is fixed across all its executions.

At the earlier matching checkpoint (18 November 2026) the matching, block, density and
partition modules and the P39 umbrella passed targeted builds without
warnings. The full incremental `lake build` passed 3,912 jobs and replayed
four existing P17 and three existing P31 warnings. Registry validation
covered 30 papers, 439 claims and 607 linked declarations. All 607 generated
and 722 curated Lean audit checks passed. Direct axiom checks of the new
unregistered block, ordered-upper-bound and limiting lemmas yielded only
`propext`, `Classical.choice` and `Quot.sound`. The regenerated index contains
11,449 declarations, including the 607 linked ones. The P39 source scan and
whitespace check passed. The new results have kernel verification only.

## Hard presentations and the operational block algorithms

The hard-presentation proof, the counterexample for arbitrary predetermined
scope growth, and partial-enumeration sharpness are kernel-checked. The
partial-enumeration construction fixes an infinite set of each prescribed
real density before choosing a hard presentation for the generator. On that
presentation the smaller target and the full universe give identical inputs.

The five block machines share their focus transition and the rule for replying
inside a previously created group. The exponential wait counts creations.
Arbitrarily late creations follow from output injectivity and the finiteness
of the set of previously reserved strings. Once every new focus lies in the
target, any later out-of-target output must come from finitely many earlier
reservations. This proves all five validity lemmas pathwise. For Appendix E
the partition group containing the first-order minimum is numbered first.
Every group has its own priority permutation. For the paired rules the
complete-head estimate is now proved on the operational play, with the
creation-time trigger and the actual output at the partner's arrival.

The P39 umbrella and its affected modules passed targeted verification on 18
November 2026. The full incremental build passed 3,927 jobs. It replayed four
P17 and three P31 warnings. The P39 targets produced no warnings. Both Lean
audits passed, with 623 registry-linked declarations and 722 curated checks.
Eight additional axiom checks of the block machine, the upper bound and their
supporting theorems used only the standard allowlist. The declaration index
contains 11,621 declarations, including the 623 claim-linked declarations.
Registry validation covered 30 papers and 451 claims. The proof-placeholder,
paper-local axiom and whitespace checks passed. The historical human-review
records cover their original statements.


## Deterministic simultaneous-order density and pathwise losses

The paired and grouped proofs work on the first `n` target elements in each
order, so the target can be sparse. An incomplete head followed by another
contributing incomplete head forces a return to an earlier focus. The fresh
point in the later block bounds the number of earlier disjoint heads and
therefore the exponential wait at the charged departure. For distinct foci
a second class of charges counts upward changes. Small blocks reserve the
first available element in a coordinate attaining the minimum focus rank.
Each focus, coordinate and rank can occur together at most once.

The fixed-width estimate of Theorem 5.3 adds the actual complete-head
credits. For Theorem 5.2 the total incomplete mass is at most logarithmically
many blocks of order square-root prefix size. Small blocks have logarithmic
total mass for each fixed accuracy. Dividing both contributions by the prefix
size gives zero in the limit. Both public theorems choose a single
finite-history generator before quantifying over the target and its play.


## Single-order randomized achievability

The product probability space supplies a row of uniform permutations per
creation. At a fixed time, the event that the book equals a prescribed
history with r blocks is measurable using just the first r rows. The
new permutation remains uniform on that event. Within a complete group
the actual run owns each point the stand-alone Ranking game wins by its
corresponding arrival deadline. This gives both conditional reward lemmas.

For a fixed input prefix all its target elements are covered by their last
arrival. The proof sums over finitely many times and possible books up to
this deterministic bound. A different settling time is allowed on every
seed. The good mass is bounded by the prefix size, so dominated convergence
passes the pathwise normalized loss estimates through the expectation.


## Simultaneous randomized achievability

Theorem 5.9 fixes one grouped generator and one product law before the
target or presentation is chosen. The probability calculation can discard
the opening move of the distinguished group. Every completely included
group already earns its ordinary finite Ranking credit. A crossed group
occupies at most `g−1` prefix points, so the same crossing allowance pays for
the optional trigger even with that opening credit discarded. This proves
the exact factor in Lemma E.4. At rank `m`, the ratio of group size to head
size tends to zero. The total incomplete mass grows at most as
`O(n^(2/3) log n)` on each realization. Restricted integrals and dominated
convergence then yield expected densities in each of the original orders.

At the all-numbered-results checkpoint on 18 November 2026, the P39 umbrella
and the full repository build both passed. The full build completed 4,040 jobs
and replayed four existing P17 warnings and three existing P31 warnings.
All 58 registered v2 items had proofs. Registry validation covered 467 claims
across 30 papers and 642 linked declarations. Both the generated and curated
Lean audits passed. The declaration index contained 11,859 entries.

## Multiple announcements per round (Remark 4.14)

For positive capacity `q`, all slots see the same finite observation history
and use one shared seed. The finite Ranking proof charges each slot its
online credit plus a `1/q` share of its offline partner's credit. The
finite price recursion and the limit over priority levels yield the
per-slot factor `1 - exp(-1/q)`. For the upper bound, rescaling surviving
mass by `q` allows each round's total hit probability to be at most `q`.
A cutoff at the ceiling of `m exp(-1/q)` gives the limiting ratio
`q (1 - exp(-1/q))`. The fixed hard presentation is a bijection of the
naturals. These arguments are kernel-checked in `Matching.BatchRanking`
and `Randomized.BatchUpper`.

The generator uses the variable-width reservation and focus history of the
single-output algorithm. A separate batch history records every announced
point. At a visit it scans the relevant permutation, skipping all observations
through the current round and all earlier outputs, including earlier slots of
this batch. Remark 4.14 leaves the exhausted-list case implicit. The Lean
implementation continues with the opening block when one exists, then takes
fresh unreserved elements of the current focus to fill the batch.

On a fixed stream the local game has `q` successive slots after each block
arrival. Every local winner has been announced by the actual run by the
corresponding slot. On each pre-creation history the new permutation is
uniform. A complete block of width `m` earns at least
`(m−1) q (1−exp(−1/q))` expected wins, and its augmented mass is at most
`m+1`. Thus its width-dependent rate tends to the desired ratio. The
Appendix C estimates discard a vanishing fraction of incomplete and small
blocks, including on sparse targets. Each seed gives distinct outputs and
eventual target membership. The numerical bound
`0 ≤ 1 − q(1−exp(−1/q)) ≤ 1/(q+1)` also gives the stated big-O estimate.

## Final v2 verification, 18 November 2026

The P39 targeted umbrella build passed with 3,364 jobs and zero warnings.
Its import closure includes all 118 modules in the paper directory. The
final repository-wide incremental build passed with 4,051 jobs. It replayed
four existing P17 warnings and three existing P31 warnings.

All 59 v2 claim cards have full coverage. The repository-wide registry
validated 468 claims across 30 papers. Lean checked all 643 linked
declarations and all 722 curated dependency probes. The regenerated index
contains 11,971 declarations. The P39 source scan found no proof
placeholders or paper-local axioms. Direct checks of Theorem 5.9,
Remark 4.14 and its big-O estimate reported only `propext`,
`Classical.choice` and `Quot.sound`. The human-audit fingerprint checker
confirmed the v2 Level 1 baseline for Theorems 3.15 and B.3. Four older
P39 audit scopes retain their previously recorded review flags.

## Public-v1 and earlier-edition additions (11 December 2026)

These declarations are new; no existing declaration was changed. Public v1
(arXiv:2608.01320v1) states Definition 3.2 with KM criticality: a language is
critical when it is consistent and contained in every consistent language of
lower index (`GenLimit.Critical` from #01). Its patient-scope machine is
therefore a different algorithm from the v2 machine, and the v2 theorems do
not cover it. `PublicV1/Machine.lean` defines it (`PublicV1.run`,
`PublicV1.output`), reusing the v2 state record and least-available output
rule:

- the focus is the highest KM-critical index of the scope, recomputed after
  every announcement (Definition 3.6), also when the scope does not change;
- `tau` increases at every focus change and at every backtracking step;
- after `2 ^ tau` completed rounds with one focus the scope grows by one;
- backtracking is the printed rule (highest old critical index that is still
  critical, else lowest consistent index in scope, else grow the scope to the
  lowest consistent index). Indices are zero-based; scope `s` holds the
  indices below `s`.

Public v1 also allows repeated announcements (Section 2); every new statement
below allows them unless it says otherwise.

| Edition item | Lean declaration / file | Coverage | Qualification |
|---|---|---|---|
| Earlier manuscript, deterministic upper bound after Definition 2.2 | `Optimality.deterministic_upper_bound`, `Results.theorem_3_15_optimality` | Full | Same argument and proof as v2 Section 2. |
| v1 Lemma 3.11 | `Results.v1_lemma_3_11`, `PublicV1/Validity.lean` | Full | An index that is critical at all late times enters the scope and never leaves it. Novelty at every round. |
| v1 Fact 3.12 | `Results.v1_fact_3_12`, `PublicV1.SwitchRound` | Full | Strict comparison with the previous output, which strengthens the printed weak inequality. |
| v1 Lemma 3.13 | `Results.v1_lemma_3_13_counterexample`, `PublicV1/ChargingCounterexample.lean` | Refuted | See below. Not counted as coverage. |
| v1 Theorem 3.14, optimality clause | `Optimality.deterministic_upper_bound`, `Results.theorem_3_15_optimality` | Full | Card coverage is partial. |
| v1 Theorem 3.14, achievability | — | None | The printed proof uses Lemma 3.13. |
| v1 Example 3.17 | `Results.v1_example_3_17`, `PublicV1/Example317.lean` | Full | Only the first language is KM-critical for every order inside it; the increasing order gives the odd-output trace, no generation in the limit and density zero. |
| v1 Lemma 3.18 | `Results.v1_lemma_3_18`, `PublicV1/Closure.lean` | Full | Different witness from the printed proof (below). Same closure family as the v2 Appendix B. |
| v1 Theorem 3.19 | — | None | The printed proof uses Lemma 3.13. |
| v1 Theorem 5.2 | `Results.v1_theorem_5_2`, `PublicV1/Repetitions.lean` | Full | Presentations with repetitions; see below. |

**Lemma 3.13 is false for the public-v1 machine.** Under KM criticality a
consistent but non-critical blocker lets the scope grow over a chain of
languages without any focus change. One announcement makes the whole chain
critical, the focus jumps to its end, and the adversary then removes the chain
one language per round. Each removal is a previously unannounced switch loss
that needed no waiting time. The printed proof assumes the focus spent
`2 ^ tau'` steps on each language of the chain; here it never did, and all
the switch losses would be charged to the same outputs. The Lean witness: the
languages are `ℕ`, `ℕ \ {31}`, `ℕ \ {30}`, `ℕ \ ({31} ∪ {10, ..., 9 + j})` for
`j = 1, ..., 4`, then `ℕ`; the true language is `ℕ` (index 0, critical and in
scope at all times, every output valid from round 0); the adversary announces
`20, ..., 29, 30, 13, 12, 11, 10` and then the other natural numbers in
increasing order, each once. The values `10, ..., 13` are switch losses in the
prefix of the 14 smallest values, and `4 > log₂ 14`. The full 15-round run is
proved in `PublicV1/ChargingCounterexample.lean` (`skel0` to `skel14`).

**Theorem 3.14 and Theorem 3.19 for the public-v1 machine are left open.**
Their printed proofs combine Fact 3.12 with Lemma 3.13. Finite simulations of
an epoch version of the counterexample above (outside Lean) give prefix ratios
between 0.40 and 0.45 at the ends of epochs. This suggests that the literal
public-v1 machine does not achieve `1/2`, but no proof or refutation is
formalized. The registry marks both statements disputed. V2 avoids the problem
by returning to recursive criticality.

**Lemma 3.18, different witness.** The printed proof takes the highest critical
closure index in a block; under KM criticality that index need not be contained
in every earlier consistent closure language. Lean uses the closure language
coded by all original indices `i ≤ z` whose languages contain the enumerated
set `E` (`PublicV1.containingIndex`). It contains `E`, lies inside `L z`, and
every closure language of smaller code that stays consistent uses only such
indices, so it is KM-critical at all late times.

**Theorem 5.2 with repetitions.** `Results.theorem_5_2` assumes a
repetition-free presentation. `Results.v1_theorem_5_2` wraps the same
generator with the #12 first-occurrence adapter
(`NoiseLossFeedback.repetitionAdapter`). The set of values the wrapper
announces first equals that of the v2 generator on the stream of first
occurrences, so lower density `1/2` holds in every order for every
presentation. On repetition-free presentations the wrapper is the v2
generator and so generates in the limit; with repetitions it repeats its
previous output at repeated rounds. The printed theorem states only the
density bound.

The public-v1 files import `GenLimit.Paper01_LanguageGeneration.Critical` and
`GenLimit.Paper12_NoiseLossAndFeedback.Repetitions`; the v2 files import
neither.

### Randomized public-v1 theorems

The public-v1 statements of Theorems 4.2, 4.4 and 5.9 coincide with v2 and
are covered by the existing v2 declarations; no new Lean code was needed.

| Edition item | Lean declaration | Coverage | Qualification |
|---|---|---|---|
| v1 Theorem 4.2 | `Results.theorem_4_2` | Full | Oblivious adversary read as a repetition-free presentation fixed before the seed. |
| v1 Theorem 4.4 | `Results.theorem_4_4` | Full | One bijective hard presentation for every measurable causal strategy and probability law. |
| v1 Theorem 5.9 | `Results.theorem_5_9` | Full | Shared strategy, law and priorities across the `k + 1` orders. |

Probability model. `Randomized.Strategy Ω` is a causal history operator
whose round output is a measurable function of one seed in `Ω`, shared by all
rounds; the presentation is chosen outside the random experiment.
`Randomized.lowerDensity` takes the expectation of each prefix count before
the liminf, which is v1 Definition 4.1 (and Definition 5.8 in each order).
Public v1 Section 4 lets the oblivious adversary "fix in advance a
deterministic announcement order" of `K`; Lean reads this as a
repetition-free presentation, as v2 does.
