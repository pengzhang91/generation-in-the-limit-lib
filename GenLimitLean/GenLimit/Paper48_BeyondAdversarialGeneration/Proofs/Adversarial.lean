import GenLimit.Paper48_BeyondAdversarialGeneration.Definitions

/-!
# Beyond adversarial generation: Lemma 3.10

If no pair `(a, m)` worked, one could extend lists forever, each time by a
list on which `G` errs and which contains one more example of `x`; the union
of the chain is an enumeration of `K` on which `G` errs infinitely often.
No countability is needed: the choice of the extensions uses choice instead
of the paper's fixed enumeration of lists.
-/

namespace GenLimit.BeyondAdversarialGeneration.Proofs

open GenLimit.BeyondAdversarialGeneration

universe u

variable {α : Type u}

/-- AD1: Lemma 3.10 (statement of `Results.lemma_3_10`). -/
theorem lemma_3_10_proof {G : Generic.Generator α} {C : Generic.LanguageClass α}
    (hG : AdversariallyGenerates .R G C) :
    ∀ K ∈ C, ∀ x, HallucinationRates.Enumeration x K →
      ∃ (a : List α) (m : ℕ), a.Nodup ∧ (∀ y ∈ a, y ∈ K) ∧ 1 ≤ m ∧
        ∀ b : List α, a <+: b → a.length < b.length → b.Nodup → (∀ y ∈ b, y ∈ K) →
          (∀ i, i < m → x i ∈ b) → G b.length b.get ∈ K := by
  sorry

end GenLimit.BeyondAdversarialGeneration.Proofs
