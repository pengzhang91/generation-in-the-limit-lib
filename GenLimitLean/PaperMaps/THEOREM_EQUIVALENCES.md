# Cross-paper theorem and interface correspondences

This register distinguishes proved bridges from related proof patterns. A
shared helper does not identify the source papers' main theorems.

| Developments | Proved correspondence | Scope |
|---|---|---|
| P01 and P39 criticality | `GenLimit.critical_recursiveCritical`, `GenLimit.Bridges.Paper01ToPaper39` | Original KM criticality implies recursive criticality. The new `GenLimit.CriticalityContrast.remark_3_7` witnesses why fixed-scope focus stability differs between the interfaces; this is not an equivalence. |
| P39 and Core ordered density | `GenLimit.PatientScope.relativeLowerDensity_eq_liminf`, using `GenLimit.Core.NaturalDensity` | P39 relative density is the Core ordered lower density in the increasing target order, equal to the ambient-prefix liminf for subsets of the target. This is an exact definition-level bridge, including sparse targets. It does not assert arbitrary-order invariance. |
| P30 and P39 turn-taking upper bounds | `GenLimit.TurnTaking.finite_upper_bound`, `GenLimit.Support.TurnTaking.Pairing` | Both instantiate the same finite obligation: ordinary generator credits have injective disjoint partners in the prefix, with a separate exception budget. P39 supplies an arbitrary deterministic generator and a bijective adversary; P30's concrete endpoint concerns its GCG run and timely density. Only the finite pairing infrastructure is shared. |
| P09 and P39 causal histories | `GenLimit.Generic.FiniteHistoryOperator` underlies both `GenLimit.RepresentativeGeneration.RandomizedGenerator` and `GenLimit.DenseGeneration.Randomized.Strategy.play`. | Shared history interface only. P39 evaluates a single sampled seed on every prefix. P09's operator returns a discrete distribution at a prefix. A theorem identifying joint path laws would require additional coupling data. |

The sparse catch-up constructions in P30 and P39 are related, but no theorem
equating their runs is asserted. P39 catches up the least unpresented target
point and proves adversary injectivity; P30's existing construction catches
up earlier target-valued outputs under its own presentation model.

## P38 hallucination rates: proved reuse and model boundary

P38 Lemma 2.5 is an instance of `OrderedLanguage.lowerDensity_diff`, also
used by P32. P38 Theorem 1.3 directly reuses P10 Proposition A.1’s
`deterministicDiagonalStream` and `deterministicDiagonal_not_correct`; the
pointwise obstruction forces time hallucination rate one. Theorem 1.4
reuses `Support.Asymptotics.SparseSquares`, shared with P17/P31/P32. Its
breadth uses the same `Core.OrderedDensity` and `Core.NaturalDensity` as P39.
`Support.Renaming` preserves P38’s rate and finite-error predicates, and
`Support.HistoryChain` assembles the concrete hierarchy adversary. These are
proved dependencies, not merely prospective similarities. The input-noise
results of P06/P12/P17/P19 are not treated as output-hallucination bounds.

Theorems 1.5--1.7 also expose reuse within P38: the binned joint hierarchy
uses the earlier block rate bounds, and the nonrepeating joint hierarchy
uses the finite-box rate arithmetic and budget tails from 1.6. The rank
partition and pair-counting lemmas developed for 1.5 are reused for 1.7.
New shared `FiniteBlockDensity`, `NthDensity`, `IncreasingImage`, and
`RelativeBounds` lemmas make the latter's density argument independent of
its paper-specific adversary. These are new contributions from P38, rather
than results that predated this formalization.
