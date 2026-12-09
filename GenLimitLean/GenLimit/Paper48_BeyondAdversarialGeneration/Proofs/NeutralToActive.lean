import GenLimit.Paper48_BeyondAdversarialGeneration.Results.Supporting

/-!
# Beyond adversarial generation: Theorem 3.4 (neutral ⇒ active `1`-generation without repetition)

Work in rank space `ord : α ↪ ℕ`. Bounding the outputs of a neutral generator
on all increasing inputs of rank at most `n` gives cut points
`0 = a 0 < a 1 < ⋯` such that every target has a string of rank in
`(a j, a (j + 1)]` for all large `j` (equation (5)). Each interval is labelled
by a pair of codes, every pair labelling infinitely many intervals. On odd
rounds the active adversary presents a string from a far interval whose label
codes the two strings it wants generated next; on even rounds it presents the
least unseen string of the target.
-/

namespace GenLimit.BeyondAdversarialGeneration.Proofs

open GenLimit.BeyondAdversarialGeneration GenLimit.BeyondAdversarialGeneration.Results

universe u

variable {α : Type u}

/-- NA1: equation (5) of Theorem 3.4 turned into cut points: a neutral
generator with repetition yields a strictly increasing sequence `a` such that
every target has a string of rank in `(a j, a (j + 1)]` for all large `j`. -/
theorem neutral_cutPoints (ord : GlobalOrder α) {C : Generic.LanguageClass α}
    (hU : Generic.UUS C) {G : Generic.Generator α} (hG : NeutrallyGenerates .R ord G C) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ ∀ L ∈ C, ∃ J, ∀ j, J ≤ j →
      ∃ y ∈ L, a j < ord y ∧ ord y ≤ a (j + 1) := by
  sorry

/-- NA2: Theorem 3.4 (statement of `Results.theorem_3_4`). -/
theorem theorem_3_4_proof (ord : GlobalOrder α) (C : Generic.LanguageClass α)
    (hU : Generic.UUS C) (h : NeutrallyGeneratable .R ord C) : ActivelyKGeneratable .NR 1 C := by
  sorry

end GenLimit.BeyondAdversarialGeneration.Proofs
