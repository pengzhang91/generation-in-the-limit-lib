import GenLimit.Paper48_BeyondAdversarialGeneration.Results.Overview
import GenLimit.Paper48_BeyondAdversarialGeneration.Results.Supporting
import GenLimit.Paper48_BeyondAdversarialGeneration.Bridges
import GenLimit.Paper48_BeyondAdversarialGeneration.Probes

/-!
# Paper 48: Panigrahi, Wei and Zhang, language generation beyond adversarial examples

Umbrella module. Main results are in `Results.Overview`; the inclusions used
without a number, the Ramsey-type tools, proof-level claims, the literal
witnesses and Appendix B are in `Results.Supporting`; bridges to P01, P02,
P04, P10, P38 and Core online generation are in `Bridges`; non-vacuity checks
are in `Probes`. The proofs are in `Proofs/` (the frozen statement files hold
one-term wrappers); the infinite Ramsey and Erdős–Hajnal theorems they use
are in `Support.InfiniteRamsey` and `Support.FreeSets`.
-/
