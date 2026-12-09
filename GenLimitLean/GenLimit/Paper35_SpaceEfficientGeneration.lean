import GenLimit.Paper35_SpaceEfficientGeneration.Results.Overview
import GenLimit.Paper35_SpaceEfficientGeneration.Results.Supporting
import GenLimit.Paper35_SpaceEfficientGeneration.Bridges
import GenLimit.Paper35_SpaceEfficientGeneration.Probes

/-!
# Paper 35: Flammarion, Pabbaraju, Papazov, Stouras and Svensson, space-efficient generation

*Space-Efficient Language Generation in the Limit*, arXiv:2606.25777v1.

Umbrella module. Definitions (DFAs with at most `s` states, streaming learners
with finite persistent memory, the generation objectives, the orders `≺₁` and
`≺₂`, Algorithm 1, the traversal learner, `INDEX_n` protocols) are in
`Definitions`; the reduction languages of Lemma 12 are in `Examples`; main
results are in `Results.Overview`; Observation 5, Propositions 6–8, Lemmas 9
and 11, the relaxed and printed forms of Lemma 12 and the variants of
Theorem 10 are in `Results.Supporting`; bridges to Mathlib's `DFA`, P04, P05,
P16 and P31 are in `Bridges`; non-vacuity checks are in `Probes`.
-/
