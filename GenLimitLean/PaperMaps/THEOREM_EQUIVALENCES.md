# Cross-paper theorem and interface correspondences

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
