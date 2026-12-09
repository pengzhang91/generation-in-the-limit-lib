import GenLimit.Paper34_PolynomialTimeMistakeBounded.Results.Overview
import GenLimit.Paper34_PolynomialTimeMistakeBounded.Results.Supporting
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
`Bridges`; non-vacuity checks are in `Probes`.
-/
