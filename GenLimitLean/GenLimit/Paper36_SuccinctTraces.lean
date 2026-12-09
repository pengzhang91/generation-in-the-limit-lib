import GenLimit.Paper36_SuccinctTraces.Results.Overview
import GenLimit.Paper36_SuccinctTraces.Results.Supporting
import GenLimit.Paper36_SuccinctTraces.Bridges
import GenLimit.Paper36_SuccinctTraces.Probes

/-!
# Paper 36: Charikar, Kleinberg and Pabbaraju, language identification with succinct machine-independent traces

Umbrella module. Main results are in `Results.Overview`; the explicit
colorings of Lemmas 2, 4 and 9 are in `Colorings`; the example collections are
in `Examples`; observations, remarks, unnumbered claims, Lemma 14 and the
corrected Appendix B.1 are in `Results.Supporting`; bridges to P00 (Gold), P00A
(Angluin), P14 (list identification) and P26 (computational traces) are in
`Bridges`; non-vacuity checks and two refuted literal readings are in `Probes`.
The proofs behind `Results.Supporting` are in `Proofs/` (traces and trace
distance, the length code, least-index learners, the Coloring Lemma, the
robust coloring, state colorings, the accept-reject coloring, Proposition 8,
Claim 13, Lemma 14 and list identification). Two general files live in
`GenLimit.Support`: languages over a finite alphabet (`StringLanguages`) and
the least index passing a test (`LeastPassingIndex`). `Audit.lean` checks the
logical dependencies of all of them.
-/
