import GenLimit.Paper34_PolynomialTimeMistakeBounded.Results.Overview
import GenLimit.Paper34_PolynomialTimeMistakeBounded.Results.Supporting
import GenLimit.Paper34_PolynomialTimeMistakeBounded.Results.DistinctHistories
import GenLimit.Paper34_PolynomialTimeMistakeBounded.Bridges
import GenLimit.Paper34_PolynomialTimeMistakeBounded.Probes

/-!
# Paper 34: Jimenez, Kozachinskiy and Opazo, polynomial-time mistake-bounded generation

Umbrella module. The development is partial by design: polynomial time,
one-way functions, signatures and the strong RSA assumption have no Lean
framework, so only the combinatorial content is stated. Main results are in
`Results.Overview`; Lemmas 12 and 13, the paper's search sets, the cited
finite bound of Kleinberg–Peale–Reingold and the number-theoretic steps of
Section 7 are in `Results.Supporting`; bridges to P29, Core and Support are in
`Bridges`; non-vacuity checks are in `Probes`. The proofs are in `Proofs/`
(plays, the safe-guess ranks, the minimal-count rule and Lemma 12's game,
maxterms and decision trees, the parity algebra, the finite KPR bound via P29's
weighted step, the staged and random adversaries of Section 9, and the lower
bounds). Three general files live in `GenLimit.Support`: elementary counting
estimates (`CountingEstimates`), positions in a uniformly random permutation
(`PermutationPositions`) and staged listings of a chain as Core's padded
histories (`StagedHistories`). `Audit.lean` checks the logical dependencies of
all of them.
-/
