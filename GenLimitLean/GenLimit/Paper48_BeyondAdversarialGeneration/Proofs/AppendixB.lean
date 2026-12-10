import GenLimit.Paper48_BeyondAdversarialGeneration.Proofs.Signalling
import GenLimit.Paper48_BeyondAdversarialGeneration.Examples

/-!
# Beyond adversarial generation: Appendix B

Lemma B.5 is Lemma B.4 applied to `g (y₁, …, y_k) = y₁ + ⋯ + y_k`. Lemma B.6
(Claim B.7, Lemmas B.9–B.11) rests on the Erdős–Rado canonical Ramsey theorem,
which enters as the hypothesis `ErdosRado1950`.
-/

namespace GenLimit.BeyondAdversarialGeneration.Proofs

open GenLimit.BeyondAdversarialGeneration

/-- AB1: Lemma B.5 (statement of `Results.lemma_B_5`). -/
theorem lemma_B_5_proof (k : ℕ) (hk : 2 ≤ k) : ActivelyKGeneratable .R k (sumClass k) := by
  refine lemma_B_4_proof k (by omega) (fun L hL => hL.1) (fun y => ∑ i, y i) ?_
  rintro L ⟨-, -, y, hyinj, hyL, hsum⟩
  refine ⟨fun i => y i.castSucc, hyinj.comp (Fin.castSucc_injective k), fun i => hyL _, ?_, ?_⟩
  · simp only [hsum]
    exact hyL _
  · rintro ⟨i, hi⟩
    simp only [hsum] at hi
    exact Fin.castSucc_ne_last i (hyinj hi)

/-- AB2: Lemma B.6 from the Erdős–Rado canonical Ramsey theorem (statement of
`Results.lemma_B_6`). -/
theorem lemma_B_6_proof (hER : ErdosRado1950) (k : ℕ) (hk : 2 ≤ k) :
    ¬ ActivelyKGeneratable .R (k - 1) (sumClass k) := by
  sorry

end GenLimit.BeyondAdversarialGeneration.Proofs
