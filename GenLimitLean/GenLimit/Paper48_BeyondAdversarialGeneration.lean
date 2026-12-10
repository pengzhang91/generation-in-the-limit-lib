import GenLimit.Paper48_BeyondAdversarialGeneration.Results.Overview
import GenLimit.Paper48_BeyondAdversarialGeneration.Results.Supporting
import GenLimit.Paper48_BeyondAdversarialGeneration.Bridges
import GenLimit.Paper48_BeyondAdversarialGeneration.Probes

/-!
# #48 Language Generation Beyond Adversarial Examples: arXiv:2612.00881v1

Debmalya Panigrahi, Fan Wei and Ian Zhang. Umbrella module. Main results are
in `Results.Overview`; the inclusions used without a number, the Ramsey-type
tools, proof-level claims, the literal witnesses and Appendix B are in
`Results.Supporting`; bridges to P01, P02, P04, P10, P38 and Core online
generation are in `Bridges`; non-vacuity checks are in `Probes`. The proofs
are in `Proofs/` (the frozen statement files hold one-term wrappers). Lemma
B.6 is proved without the Erdős–Rado canonical Ramsey theorem
(`Proofs.lemma_B_6_core`); the frozen `lemma_B_6` and `theorem_B_1` still
take the unused hypothesis `ErdosRado1950`.

General results live in `GenLimit.Support`: the infinite Ramsey theorem
(`InfiniteRamsey`), the Erdős–Hajnal free-set theorem and the general form of
Lemma 3.3 (`FreeSets`), distinct representatives of infinite sets
(`InjectiveChoice`), square-rank density (`Asymptotics.SquarePositionDensity`)
and generators run on list histories (`ListHistories`). The library is reused
for block decompositions (`Support.FiniteBlocks`), prefix completion
(`Support.PrefixCompletion`) and the first-occurrence adapter of P12
(`NoiseLossFeedback.repetitionAdapter`). `Audit.lean` checks the logical
dependencies of all of them.
-/
