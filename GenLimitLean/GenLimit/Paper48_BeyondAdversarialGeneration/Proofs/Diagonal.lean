import GenLimit.Paper48_BeyondAdversarialGeneration.Examples
import GenLimit.Support.FreeSets

/-!
# Beyond adversarial generation: Theorem 3.2 (the diagonal language)

For a fixed generator `G`, the elements `h₀, h₁, …` of the target are chosen
one at a time from shrinking infinite reservoirs. At stage `j`, Lemma 3.3
(`Support.exists_infinite_closedOff`) is applied to all templates of length at
most `2 (j + 1)` whose fixed entries are among `h₀, …, h_{j-1}`; the next
element `h_j` is any point of the resulting set `S_j`, and the next reservoir
is `S_j ∖ {h_j}`. Templates of arity `0` are allowed by the Support lemma, so
the paper's finite set `E_j` is not needed. A counting argument (equation
(4) of the paper) then shows that no enumeration of `{h₀, h₁, …}` makes `G`
correct without repetition from some time on.
-/

namespace GenLimit.BeyondAdversarialGeneration.Proofs

open GenLimit.BeyondAdversarialGeneration

/-- DG1: one stage of the construction. For a finite set `P` of fixed strings,
an infinite reservoir `R` and a length bound `n`, there is an infinite `S ⊆ R`
such that `G` on any injective input of length at most `n` from `P ∪ S` never
returns a point of `S` outside the input. -/
theorem diagonal_step (G : Generic.Generator ℕ) (n : ℕ) (P : Finset ℕ) {R : Set ℕ}
    (hR : R.Infinite) :
    ∃ S ⊆ R, S.Infinite ∧ ∀ σ : List ℕ, σ.Nodup → (∀ y ∈ σ, y ∈ P ∨ y ∈ S) →
      σ.length ≤ n → G σ.length σ.get ∉ S \ {y | y ∈ σ} := by
  sorry

/-- DG2: the diagonal property (1) of Theorem 3.2 (statement of
`Results.theorem_3_2_diagonal`). -/
theorem theorem_3_2_diagonal_proof (G : Generic.Generator ℕ) :
    ∃ h : ℕ → ℕ, Function.Injective h ∧
      ∀ j (σ : List ℕ), σ.Nodup → (∀ y ∈ σ, y ∈ Set.range h ∧ y ≠ h j) →
        1 ≤ σ.length → σ.length ≤ 2 * (j + 1) → G σ.length σ.get ≠ h j := by
  sorry

/-- DG3: Theorem 3.2's witness (statement of `Results.theorem_3_2_witness`). -/
theorem theorem_3_2_witness_proof : ¬ ActivelyGeneratable .NR allInfinite := by
  sorry

end GenLimit.BeyondAdversarialGeneration.Proofs
