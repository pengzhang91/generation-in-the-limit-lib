import GenLimit.Paper45_PrivateUniformGeneration.Results.Overview
import GenLimit.Paper45_PrivateUniformGeneration.Results.Supporting
import GenLimit.Paper45_PrivateUniformGeneration.Bridges
import GenLimit.Paper45_PrivateUniformGeneration.Probes

/-!
# #45 Private Uniform Language Generation: arXiv:2611.00797v1

Di Wang and Peng Ye. Main results are in `Results.Overview`: Theorem 1.1
split into its two directions, Theorems 1.2, 1.3, 5.16 (with an explicit
threshold), 5.17 and 6.1, Lemma 4.5, Corollary 6.8 and Lemma C.3. Cited
results, structural lemmas, the example classes of Appendices A, C and D and
the unnumbered claims are in `Results.Supporting`; bridges to Core's closure
dimension, P02, P24 and P25 are in `Bridges`; non-vacuity checks are in
`Probes`.

Lemma 6.4 for `n ≥ 2` and Lemma 6.9, both cited from Bun, Nissim, Stemmer and
Vadhan (arXiv:1504.07553), are not proved: they are the explicit hypotheses
`Lemma64InteriorPoint` and `BNSV15Lemma69` (`InteriorPoint.lean`), carried
only by Lemmas 6.4, 6.5 and 6.10, Theorems 6.1 and 1.3, and Theorem 1.1 (⇒).
Lemma 6.4 for `n = 1` is proved, and Theorem 1.1 (⇐) carries no hypothesis.

The proofs are in `Proofs/`. Four general files live in `GenLimit.Support`:
closure properties of approximate differential privacy
(`ApproximatePrivacy`), events of a random subset of a countable type
(`RandomSetEvents`), chains and word-indexed set families (`SetFamilies`) and
logarithm estimates (`LogarithmEstimates`). `Audit.lean` checks the logical
dependencies of all of them.
-/
