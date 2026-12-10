import GenLimit.Paper46_PACLearningToSample.Results.Overview
import GenLimit.Paper46_PACLearningToSample.Results.Supporting
import GenLimit.Paper46_PACLearningToSample.Bridges
import GenLimit.Paper46_PACLearningToSample.Probes

/-!
# #46 PAC Learning to Sample: arXiv:2611.33464v1

Alkis Kalavasis, Shuchen Li and Manolis Zampetakis. Partial by design: the
paper's results are about running time, one-way functions and unique
signatures, which have no Lean framework. Importing this module provides the
time-free Definition 1 (conditional total variation), the oracle
specifications of Definitions 2–6 and 9–13, Appendix A (Definitions 17–19 and
Proposition A.1), Theorem 5.1 with the cited ε-net theorem as an explicit
hypothesis, Theorem 6.12 for the corrected order of Algorithm 2 (and a
counterexample to the printed order), Lemmas 6.13, 6.14, 6.18 and 6.21, and
the combinatorial cores of Lemma 6.4, Theorem 6.8 and Theorem 6.20. The
probability layer is the library's `DiscreteIID` on Mathlib's `PMF`; total
variation is defined locally and is definitionally the general one in
`GenLimit.Support.TotalVariation` (bridge `tvDist_eq_support`). The proofs are
in `Proofs/` (total variation, uniform laws, sample bounds, the densifier and
Algorithm 2, negative filtering, the Blum class and the forger counting step).
Three general files live in `GenLimit.Support`: total variation of `PMF`s
(`TotalVariation`), sample-count and exponential estimates
(`DiscreteSampleEstimates`) and binomial counts with Pascal's rule
(`BinomialPascal`). `Audit.lean` checks the logical dependencies of all of
them.
-/
