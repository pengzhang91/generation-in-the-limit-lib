import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Results.Overview
import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Results.Supporting
import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Probes

/-!
# #47 On the Sample Complexity of Language Generation in the Limit with Noise, Prompts, and Feedback: arXiv:2611.39753v1

Alexandra Butoi and Ryan Cotterell. Umbrella module. Main results are in
`Results.Overview` (Theorems 2–16, Corollaries 1–10, Propositions 2–5, and
`theorem_13_budget_one`, the fixed-budget form of Theorem 13 that its
printed proof establishes). Cited background (Theorem 1 via P02,
Proposition 1 via P16), Examples 1–3, the concrete witnesses, the left
quotients of Appendix E.1 and the proof ingredients are in
`Results.Supporting`; bridges to P16, P06, P19, P12, P04 and P01 are in
`Bridges`; non-vacuity checks are in `Probes`. The proofs are in `Proofs/`;
`Proofs.lttProfile_quotient_false` shows that Appendix E.1's LTT quotient
claim needs the finite alphabet the paper assumes.

General results live in `GenLimit.Support`: runs of an NFA (`NFARuns`),
samples and noise of a list followed by a presentation (`PrependedStreams`),
counting binary words and permutations (`WordCounting`) and words with a
separator (`ListSeparators`). The library is reused for the noisy and
feedback families (P06, P04), the first-occurrence adapter of P12
(`NoiseLossFeedback.repetitionAdapter`), the regular, LTT and context-free
bounds of P16, and `Support.prependStream`. `Audit.lean` checks the logical
dependencies of all of them.
-/
