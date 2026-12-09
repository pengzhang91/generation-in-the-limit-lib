import GenLimit.Paper37_GloballyConsistentColoring.Results.Overview
import GenLimit.Paper37_GloballyConsistentColoring.Results.Supporting
import GenLimit.Paper37_GloballyConsistentColoring.Bridges
import GenLimit.Paper37_GloballyConsistentColoring.Probes

/-!
# Paper 37: Charikar, Kleinberg and Pabbaraju, globally consistent coloring schemes

Umbrella module. Main results are in `Results.Overview`; Lemmas 5.1–5.3,
Claims 5.4–5.5, Remarks 1–3, the relative Galvin–Prikry theorem (Theorem 8)
and the proof steps of Theorems 4, 5, 9 and 10 are in `Results.Supporting`;
bridges to Core, P00A and P26 are in `Bridges`; non-vacuity checks are in
`Probes`. The impossibility side takes the Galvin–Prikry theorem as the
explicit hypothesis `GalvinPrikry`. The proofs behind `Results.Supporting`
and Proposition 4.1 are in `Proofs/` (Borel structure, relative Galvin–Prikry,
canonicalization, coherent sets, the transfinite recursion, the [CKP26]
coloring, sentinels, the prefix code). Three general lemmas live in
`GenLimit.Support`: Borel maps on Cantor space (`CantorSpaceMeasurability`),
almost-disjoint families of size continuum (`AlmostDisjointFamily`) and the
longest prefix shared with a set of lists (`ListMaximalPrefix`).
`Audit.lean` checks the logical dependencies of all of them.
-/
