# #38 Hallucination Rates in Language Generation

Pinned source: Debmalya Panigrahi, Fan Wei, and Ian Zhang,
*Hallucination Rates in Language Generation*,
[arXiv:2607.23361v1](https://arxiv.org/abs/2607.23361v1), 25 July 2026.
The supplied source is `papers/P38_HallucinationRates.pdf` (28 PDF pages),
SHA-256 `bc26688e18f53775057c100f7cafd61eb66762b657cd7415d52d9dc12d247412`.
Printed page numbers are one less than PDF page numbers.

Lean umbrella: `GenLimit.Paper38_HallucinationRates`.
Main entry point: [Results/Overview.lean](../GenLimit/Paper38_HallucinationRates/Results/Overview.lean),
namespace `GenLimit.HallucinationRates.Results`.

**Coverage: complete for Definitions 2.1--2.4 and 2.6, Lemma 2.5,
and all seven main Theorems 1.1--1.7.** Both joint hierarchies cover every
allowed rate and breadth, including endpoints, and every fixed ambient order.
Literal source witnesses and some separately numbered supporting lemmas are
replaced by the alternative constructions documented below; those supporting
statements are not claimed formalized individually.
The results are deterministic semantic mathematics;
there is no executable algorithm or complexity claim. No human audit has
been recorded for P38.

## Model and correspondence

`FreshGenerator` uses `Core.GenericGeneration.Generator`, a function of the
entire finite ordered history, with freshness required at every history.
`Enumeration` combines the shared exact-presentation predicate with
injectivity. Round `n` receives input `x n` and predicts after `n + 1` inputs.
Consequently the first `n` Lean rounds correspond exactly to paper rounds
1 through `n`. Repeated outputs are permitted until the adversary presents
them. `NoOutputRepetitions` states the additional restriction on every
injective input stream; Theorems 1.6 and 1.7 impose it explicitly.

`hallucinationRate` is the **upper density of wrong rounds**, including
multiplicity in time. `upperBreadth` and `lowerBreadth` measure the set of
distinct generated strings inside the target's increasing ordering.
These quantities are not identified. A wrong output is simply an output
outside the target because freshness is already part of the generator.
`FiniteErrorGenerates.rate_zero` checks that finite error implies zero rate.

All rate theorems are transported to arbitrary countably infinite universes.
For breadth, `order : α ≃ ℕ` specifies the fixed ambient enumeration; the
target ordering is induced by these ranks, not by the adversary's stream.
The transported generators preserve both their time rates and finite-error
guarantees. Choosing a universe equivalence is classical.

## Claim coverage

Names in the table have prefix `GenLimit.HallucinationRates` unless stated
otherwise. `Full` refers to the mathematical statement, not literal reuse
of every source proof or a human correspondence audit.

| Paper item | Lean declaration / file | Coverage | Qualification |
|---|---|---|---|
| Definition 2.1 | `FreshGenerator`, `Enumeration`, `prediction`, Definitions | Full | Shared finite-history interface; zero-based rounds. |
| Definition 2.2 | `FiniteErrorGenerates`, `FiniteErrorGeneratable` | Full | Injective exact presentations, eventual target membership, built-in freshness. |
| Definition 2.3 | `upperBreadth`, `lowerBreadth`, `UpperBreadthGenerates`, `LowerBreadthGenerates`; `upperBreadthInOrder`, Renaming | Full | Shared ordered density; a fixed arbitrary order is represented by an equivalence to natural ranks. |
| Definition 2.4 | `hallucinationRate`, `RateGenerates`, `RateGeneratable`; combined rate/breadth predicates | Full | Upper time density; both guarantees use the same generator. |
| Lemma 2.5, p. 6 | `lemma_2_5_run`, `lemma_2_5`, Rates | Full | Reuses `OrderedLanguage.lowerDensity_diff`; valid for all real bounds. |
| Definition 2.6 | `NoOutputRepetitions` | Full | Output injectivity on injective input streams; separate from input injectivity. |
| Theorem 1.3, pp. 9--10 | `Results.theorem_1_3`, AllInfiniteLanguages | Full | Includes both impossibility below rate one and a run with no correct output; reuses P10's diagonal. |
| Theorem 1.4, pp. 13--14 | `Results.theorem_1_4`, ZeroBreadth | Full | Positive finite-error generator and impossibility of any positive upper breadth, with no rate restriction. Uses squares instead of powers of two. |
| Theorem 1.1, pp. 7--9 | `Results.theorem_1_1`, Hierarchy | Full | Concrete alternative block witness; zero rate and infinitely many forced errors. |
| Theorem 1.2, pp. 10--13 | `Results.theorem_1_2`, Hierarchy | Full | Every real `0 < β ≤ 1`; concrete generator and exact adaptive adversary, transported to every countably infinite universe. |
| Lemmas 3.1--3.7 and the paper's tree constructions | Blocks through BlockLowerBound | Alternative proof infrastructure | The literal tree witnesses and their separately numbered lemmas are not claimed formalized; the existential main statements are proved by the constructions described below. |
| Theorem 1.5, pp. 14--16 | `Results.theorem_1_5`, RateBreadthHierarchy | Full | Finite labeled bins replace the tree; a concrete fixed order realizes the breadth bounds for all endpoints. |
| Theorem 1.6, pp. 16--18 | `Results.theorem_1_6`, NonrepeatingHierarchy | Full | Concrete finite boxes, nonrepeating policy, exact adaptive adversary, and rate bounds; arbitrary countably infinite universe. |
| Theorem 1.7, endpoint `β = 1` | `theorem_1_7_rate_one`, NonrepeatingRateOneBreadth | Full specialization | Every `0 ≤ a ≤ 1/2`, arbitrary fixed ambient order, and both independent impossibility bounds. |
| Theorem 1.7, endpoint `a = 0`; Lemma 4.3 | `theorem_1_7_zero_breadth`, NonrepeatingZeroBreadth | Full specialization | Every `0 < β ≤ 1`, arbitrary fixed ambient order, and both independent impossibility bounds; alternative witness described below. |
| Theorem 1.7, pp. 18--24 | `Results.theorem_1_7`, NonrepeatingRateBreadthHierarchy | Full | A concrete three-component class, nonrepeating generator, two exact adversaries, and a fixed rank order give independent sharp rate and breadth thresholds, including all endpoints. |
| Lemmas 4.1--4.2 and 4.4--4.6 | Box policy/protocol modules and joint construction | Alternative proof infrastructure | The main existential statements are fully proved. Literal gadget and generic interpolation statements are not separately claimed; full-history adversarial protocols replace projected-generator reasoning. |
| Runtime, effective encodings, query complexity | No declaration | Inapplicable to current scope | Classical semantic constructions only. |

## Alternative witnesses

### Theorems 1.1 and 1.2

The source uses rays of a finitely branching tree. Lean uses words
`(layer, label, token) : ℕ × ℕ × ℕ`, with an explicit bijection to `ℕ`.
A language chooses one label at each layer `i` and exactly `q_i = i + 1`
tokens in that block. It must include the first `q_i - p_i + 1` tokens;
the remaining `p_i - 1` tokens come from an infinite optional pool.
Independent labels replace the source's tree, and the infinite optional
pool replaces its finite pool. These changes affect only the witness for
an existential statement. No generator or adversary assumption is added.

The generator chooses the least unseen mandatory token in the current input's
block, with an arbitrary fresh fallback when that block is exhausted.
For every partially presented block, the number of errors times `q_i` is
at most `p_i` times its number of observed inputs. This is proved for every
injective ordering, not only the adversarial ordering used for the lower bound.

Set `p_i = max 1 ⌈β(i+1)⌉`. Unlike the paper's approximations from below,
these fractions approach `β` from above. Every tail has fractions at most
`β + ε`; the finitely many exceptional layers contain finitely many inputs.
Their contribution vanishes in time density. Thus the result is the paper's
asymptotic bound; no finite-prefix bound by exactly `β` is claimed.

The adaptive adversary selects each new label to avoid all earlier inputs
and predictions, presents the mandatory tokens first, and then chooses
optional tokens avoiding all predictions made so far. The final `p_i`
predictions in each stage are wrong forever. `Support.HistoryChain` turns
these finite stages into a total stream; `blockStream_enumeration` proves
injectivity and exact coverage of the constructed target. Stage-boundary
error counts force rate at least `β`. At `β = 0`, each stage still forces
an error, ruling out finite-error generation.

### Theorem 1.4

The class consists of all supersets of the perfect squares, rather than
all supersets of the powers of two. Selecting an unseen square gives an
always-correct fresh generator. Against any competing generator, alternate
between the least unseen square and the least natural absent from both
players' previous outputs. The resulting target contains every square,
and every correct generated string is a square. Its `n`th target element
is at most `4n + 2`, so its square density is zero by the existing square-root
counting and limit estimates. The conclusion is stronger than the stated
negative rate/breadth combination: no positive upper breadth is possible
even without a rate constraint.

### Theorem 1.5

The independent blocks are restricted to finite label sets and finite optional
bins. At layer `i`, write `B_i = sum_{j<i} (j+1)`. There are `2 B_i + 1`
labels, and each optional bin has `2(B_i+i+1)+1` tokens. These finite pools
always contain a choice avoiding all previous inputs and predictions. A
language contains all mandatory tokens and one token from each optional bin.
The budget is `max 1 (min (i-1) floor(β(i+1)))`. Its bounded discrepancy
from `β(i+1)` vanishes at stage boundaries, including at `β = 1`.
The original generator and its rate upper bound are reused on this subclass.

For each layer after the first, mandatory tokens 0 and 1 form a distinguished
pair. The generator's least-token priority covers at least one of them in
every exact presentation. The adversarial presentation reveals token 0 first,
and chooses optional tokens avoiding all previous predictions. Thus token 0
and every optional token are absent from the output set on that presentation.

A partition of the natural ranks into three infinite sets has densities
`2α`, zero, and `1-2α`. The pair positions occupy the first set, the remaining
mandatory positions the second, and optional positions the third. The
partition is constructed from floor increments, changed on sparse squares
to retain infinitude even at `α = 0` and `α = 1/2`. The rank map can have ties
between words from different possible targets; each rank fiber is finite.
`Support.FiniteFiberOrder` refines those ties to a genuine equivalence of the
whole universe with `ℕ`, independent of the selected target. Every target has
exactly one word per rank, so its induced increasing order is proved to be
the intended rank order. Pair counting gives lower breadth at least `α` for
the generator and upper breadth at most `α` for the adversarial run.
Both rate and breadth impossibilities hold independently of the other bound.
The final theorem is transported to any supplied ambient ordering.

### Theorem 1.6

The witness partitions the universe into finite boxes of size `2q_i`, where
`q_i = floor(sqrt(i)) + 1`. Every target contains exactly `2q_i-p_i` words
from each box, with `p_i = max 1 floor(β q_i)`. These square-root sizes replace
the source's slowly growing sizes and satisfy the required vanishing remainder.

The policy avoids both previous inputs and reconstructed previous outputs.
It continues in its current box while an available word remains, then moves
to an untouched box. Completed boxes have at least `q_i` outputs and at most
`p_i` errors. The active-box contribution is sublinear in elapsed time.

The adversary forbids the first `p_i` outputs in each box **before** selecting
the next input. Ordinary inputs avoid all past outputs and mirror the previous
output's box when possible. Square-time cleanup fills the least incomplete
box. Finite-box counting proves that every quota is eventually filled, so
the limit stream is an exact injective enumeration of a target in the class.
Only cleanup inputs can overlap the output set. Every nonfinal prediction in
an incomplete box is mirrored except at cleanup times; a later prediction
itself witnesses availability. These two exception counts are `O(sqrt(n))`.
The resulting finite-prefix inequality gives a rate lower bound approaching
`p_i/(q_i+1)`, hence `β`. This supplies explicit overlap and timing bookkeeping
that is implicit in the source's informal count.

### Theorem 1.7

At rate one, the finite binned witness from Theorem 1.5 is reused. A new
policy chooses mandatory tokens avoiding both the observed inputs and its
previous outputs. It covers each distinguished pair. The existing ordering
and impossibility bounds apply, and the rate upper bound of one is automatic.

For breadth zero and `0 < β < 1`, the class and rate bounds are reused from
Theorem 1.6. Within a box of size `2q_i`, designate `2p_i` high-priority words.
The breadth adversary includes exactly `p_i` of these and every remaining
word. It forbids the first `p_i` high predictions, uses first visits to new
output boxes for cleanup, and otherwise mirrors high predictions. A separate
count proves that at most one correct high word per box is ever generated.
The high words occupy nonsquare ranks, while the remaining words occupy
square ranks. Since `p_i` tends to infinity, the correct high words and the
sparse remaining words both have relative target density zero. Exact
enumeration and cleanup fairness are proved, not assumed.

The full joint construction uses three disjoint components: rate-`β` boxes,
half-subset boxes (each target contains exactly half of each box), and finite
binned languages. The positive policy uses the rate-`β` box policy as a
fallback and emits correct mandatory tokens when available in the binned
component. The binned layers are restricted to `2i + 4`, so the existing
finite pools accommodate interleaved predictions. The generator avoids all
previous inputs and outputs and covers at least one member of every
distinguished pair. Its rate bound reuses the finite-box policy invariant
with extra outputs between inputs.

The pure-list `BoxInputProtocol` accepts projected histories without assuming
that the projection of an arbitrary competing generator is itself a causal
component generator. Both adversaries act on the full generator and its full
input history. This supplies the explicit causal and scheduling arguments
instead of applying the source's informal interpolation lemma as a black box.

`JointAdversary.rate_target_class` proves that the concrete interleaved
rate adversary exactly enumerates a target in the product of the box and
active binned classes. It retains the competing generator's full history.
The base component uses positive even squares for cross-component progress
and odd squares for box cleanup; the binned component uses all positive
squares for box cleanup. Coherent adaptive choices determine a single final
binned language, and infinite cleanup fills every finite-box quota. This
establishes exactness and scheduling fairness.

The quantitative rate obstruction is also checked. Only mandatory tokens 1
and 2 can be correct binned predictions, and at most `2(sqrt(n) + 1)` such
predictions occur before time `n`. In the base component, missed mirrors and
input/output overlaps are charged to square-scheduled exceptions on the
two local output clocks. `box_rate_count_lower` in `BoxRateArithmetic.lean`
is shared with the proof of Theorem 1.6. Summing its
inequalities gives the whole-run bound
`r*n ≤ wrongCount(n) + C + 6(sqrt(n) + 1)` for every `r < β`, with a finite
constant `C`. Thus the hallucination rate is at least `β`.
`activeJoint_not_lower_rate` transports this concrete obstruction through
the mixed-box equivalence to exactly the class used by the checked positive
joint generator. The square-root budget tail estimate is also shared with
Theorem 1.6, rather than reproved for the joint construction.

`JointAdversary.breadth_target_class` proves exactness of the separate
breadth adversary under output nonrepetition. First visits to new base
boxes alternate between binned progress and base cleanup. Infinitely many
base outputs force infinitely many such visits because every box is finite;
infinitely many binned outputs supply progress and square cleanup directly.
Thus both components complete, with at most one interrupted base mirror
per box. `breadth_base_correct_card_le_one` bounds the entire set of correct
outputs in each half-subset base box by one word. Its proof counts ordinary
mirrored inputs disjointly from all outputs, then excludes the first
forbidden predictions. In the binned component, token 0 of each distinguished
pair is never generated. `activeJoint_breadth_adversary` transports these
properties to the same three-component class used by the positive generator
and the rate obstruction.

The fixed order is independent of the target and generator. Set
`θ = a/(1-a)`, which lies in `[0,1]` for every `a ∈ [0,1/2]`. The existing
three-way prescribed-density partition assigns density `θ` to consecutive
pair-token slots, density zero to rate-`β` box slots and the remaining binned
slots, and density `1-θ` to the half-subset box slots. The latter are ordered
consecutively by box. Within that component's slot enumeration, the target
has density `1/2` and the correct outputs have density zero under the breadth
adversary, since box sizes tend to infinity
and at most one word per box is generated correctly.

Every target consequently has rank density `(1+θ)/2`. Pair coverage gives
the positive generator correct-output rank lower density at least `θ/2`.
Silent token 0, together with the sparse remaining correct ranks, gives the
adversary correct-output rank upper density at most `θ/2`. Dividing by the
positive target density gives the sharp relative breadth
`(θ/2)/((1+θ)/2) = θ/(1+θ) = a`.

Each slot has finitely many possible adaptive representatives. The rank map
is refined to a genuine ambient equivalence using `Support.FiniteFiberOrder`.
Each target is a subset of a strictly increasing selection of one word per
rank; `IncreasingImage` proves that the relative densities survive this
refinement. Thus the argument does not assume any uniform bound on fiber
sizes or any positive ambient density after refinement. The construction
works uniformly at `a = 0`, `a = 1/2`, and `β = 1`. The final transport gives
the statement for every supplied fixed ambient ordering.

## Actual library reuse

| Existing result or interface | Use in P38 |
|---|---|
| `Core.GenericGeneration` | Generators, exact presentations, samples, freshness and injective-sample bookkeeping. |
| `Core.OrderedDensity.lowerDensity_diff` | Entire analytic identity behind Lemma 2.5; also shared with P32. |
| `Core.OrderedDensity` and `Core.NaturalDensity.increasing` | Both time density and target breadth; the same density infrastructure used by P07/P15/P39. |
| `P10.DeterministicDiagonal` | Entire adversary and its pointwise impossibility for Theorem 1.3. |
| `Support.Asymptotics.SparseSquares` | Square counting and vanishing density for Theorems 1.4, 1.6, and 1.7; already shared by P17/P31/P32. |
| `Support.Fresh` | Fresh choices and least fresh natural numbers. |
| `Support.HistoryChain` | Compatibility and limit stream for the adaptive block stages. |
| `Core.NaturalDensity.increasing_prefixCount` | Converts rank counts to ambient counts in the pair-density bounds for 1.5. |
| New `Support.FiniteBlocks`, `FiniteFiberOrder`, `ThreeWayEnumeration`, `Asymptotics.PrescribedDensity`, and `PairDensity` | Reusable finite-fiber ordering and prescribed-density infrastructure, extracted from the proof of 1.5. |
| New `Support.Asymptotics.FiniteBlockDensity`, `NthDensity`, `IncreasingImage`, and `RelativeBounds` | General block-count, density-composition, increasing-image, and relative-density lemmas extracted while proving 1.7. |
| Earlier P38 block and box results | 1.5 reuses the block generator/rate bounds; 1.7 reuses the finite-box rate arithmetic, budget tails, pair counting, nonrepeating policies, and fixed-order infrastructure. This is within-paper reuse, not preexisting cross-paper reuse. |
| `Support.Renaming` | Universe transport of languages, classes, generators, and exact presentations. |

P06/P12/P17/P19 concern input contamination or related generation notions;
their noise-tolerance theorems do not directly prove bounds on P38's output
error frequency. P39's dense-generation machine is not used as a hierarchy
witness. Shared density infrastructure is reused without conflating these
models. No existing Core or numbered-paper proof needed modification.

## Verification and audit boundary

The shared support modules and the P38 umbrella built without warnings.
On the integration branch based on `1238f8b`, the P38 repository-wide build
passed (4,570 jobs). It reported 59 warnings in P11, P13–P15, P17, and P31.
The claim registry validation, both logical-audit layers, and declaration-index
consistency check passed. The regenerated index includes all seven main wrappers
and their supporting declarations. Registry links identify the seven main theorem
wrappers and Lemma 2.5. The new results use only `propext`, `Classical.choice`,
and `Quot.sound`; searches found no proof holes or paper-local axioms.
Machine checks do not constitute a human source audit.

The Overview contains only the seven main theorem statements, without aliases
or duplicated definitions. The paper umbrella additionally imports the two
previously proved endpoint constructions. No new bridge umbrella, executable
module, or human-audit record is appropriate for this scope.
