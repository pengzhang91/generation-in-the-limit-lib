import GenLimit.Paper48_BeyondAdversarialGeneration.Results.Supporting

/-!
# Beyond adversarial generation: Theorem 3.9 (`Adv_NR = Adv_R`)

After fresh normalization, the generator `H` replays the search of Lemma 3.10
inside the observed examples (equation (7)), reorders the examples so that the
selected lists come first, and calls `G` repeatedly, appending each output
that `H` has already produced, until the output is new. On every enumeration
the selections eventually agree with the lists `a₁, …, a_D` of Lemma 3.10,
from which point every call returns a member of the target.
-/

namespace GenLimit.BeyondAdversarialGeneration.Proofs

open GenLimit.BeyondAdversarialGeneration GenLimit.BeyondAdversarialGeneration.Results

universe u

variable {α : Type u}

/-- AN1: Theorem 3.9 (statement of `Results.theorem_3_9`). -/
theorem theorem_3_9_proof [Countable α] (C : Generic.LanguageClass α) :
    AdversariallyGeneratable .NR C ↔ AdversariallyGeneratable .R C := by
  sorry

end GenLimit.BeyondAdversarialGeneration.Proofs
