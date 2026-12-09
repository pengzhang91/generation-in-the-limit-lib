import GenLimit.Paper46_PACLearningToSample.Proofs.Uniform

/-!
# P46 proofs: Lemma 6.21 and the cores of Theorem 6.20 (blueprint SG1–SG12)
-/

namespace GenLimit.PACLearningToSample.Proofs

open GenLimit.DiscreteIID GenLimit.PACLearningToSample
open scoped ENNReal NNReal

noncomputable section

variable {k ℓ d r : ℕ}

/-- SG1. -/
theorem card_sigPoint : Fintype.card (SigPoint k ℓ d r) = 2 ^ (k + ℓ + d + (r + 1)) := by
  sorry

/-- SG2 (`lemma_6_21_valid`). -/
theorem lemma_6_21_valid' (S : UniqueSignatureScheme k ℓ d r) (p : Bits k) (s : Bits r)
    (h : S.pk s = p) :
    sigLang S p s = sigV S p ∧
      Set.BijOn (fun m => (p, m, S.sign m s, zeroTag r)) Set.univ ↑(sigLang S p s) ∧
      (sigLang S p s).card = 2 ^ ℓ := by
  sorry

/-- SG3 (`lemma_6_21_invalid`). -/
theorem lemma_6_21_invalid' (S : UniqueSignatureScheme k ℓ d r) (p : Bits k) (s : Bits r)
    (h : S.pk s ≠ p) :
    Set.BijOn
        (fun md : Bits ℓ × Bits d =>
          if S.vrfy md.1 p md.2 then (p, md.1, md.2, zeroTag r) else (p, md.1, md.2, oneTag s))
        Set.univ ↑(sigLang S p s) ∧
      (sigLang S p s).card = 2 ^ (ℓ + d) := by
  sorry

/-- SG4 (`sigLang_inter`). -/
theorem sigLang_inter' (S : UniqueSignatureScheme k ℓ d r) (p : Bits k) (s s' : Bits r)
    (h : s ≠ s') : sigLang S p s ∩ sigLang S p s' = sigV S p := by
  sorry

/-- SG5 (`theorem_6_20_sampling_core`). -/
theorem theorem_6_20_sampling_core' (S : UniqueSignatureScheme k ℓ d r) (p : Bits k)
    (s : Bits r) :
    sigSampler S p s = uniformOn (sigLang S p s) ∧
      mass (sigLang S p s) =
        (if S.pk s = p then (2 : ℝ) ^ ℓ else 2 ^ (ℓ + d)) / 2 ^ (k + ℓ + d + (r + 1)) := by
  sorry

/-- The labeling pattern of `f_{p,s}` on the data. -/
def sigPattern (S : UniqueSignatureScheme k ℓ d r) (data : List (SigPoint k ℓ d r × Bool))
    (q : Bits k × Bits r) : List Bool :=
  data.map fun e => sigConcept S q.1 q.2 e.1

/-- SG6: every pattern is all-zero, a `V_{p_i}` pattern or the pattern of
`(p_i, tail t_i)` for a data point `i`. -/
theorem sigPattern_mem (S : UniqueSignatureScheme k ℓ d r)
    (data : List (SigPoint k ℓ d r × Bool)) (q : Bits k × Bits r) :
    sigPattern S data q = data.map (fun _ => false) ∨
      (∃ e ∈ data, sigPattern S data q = data.map fun e' => decide (inV S e.1.1 e'.1)) ∨
      (∃ e ∈ data, sigPattern S data q = sigPattern S data (e.1.1, Fin.tail e.1.2.2.2)) := by
  sorry

/-- SG7 (`theorem_6_20_erm_core`). -/
theorem theorem_6_20_erm_core' (S : UniqueSignatureScheme k ℓ d r)
    (data : List (SigPoint k ℓ d r × Bool)) :
    ∃ cands : Finset (Bits k × Bits r), cands.card ≤ 2 * data.length + 1 ∧
      ∀ p s, ∃ q ∈ cands, ∀ e ∈ data, sigConcept S p s e.1 = sigConcept S q.1 q.2 e.1 := by
  sorry

/-- SG8: query bounds for `queryAll`. -/
theorem queryAll_uses {β : Type*} (qs : List (SQuery β)) (τ τ₀ : ℝ) (hτ : τ₀ ≤ τ)
    (hq : ∀ q ∈ qs, ∀ x b, |q x b| ≤ 1) (m : ℕ) (hm : qs.length ≤ m)
    (cont : List ℝ → SQProgram β) (hcont : ∀ vs, (cont vs).Uses (m - qs.length) τ₀) :
    (SQProgram.queryAll qs τ cont).Uses m τ₀ := by
  sorry

/-- SG9: running `queryAll`. -/
theorem queryAll_run {β : Type*} (qs : List (SQuery β)) (τ : ℝ) (cont : List ℝ → SQProgram β)
    (O : SQuery β → ℝ → ℝ) :
    (SQProgram.queryAll qs τ cont).run O = (cont (qs.map fun q => O q τ)).run O := by
  sorry

/-- SG10: the expectations of the queries under a target `f_{p,s}`. -/
theorem expect_sq_queries (S : UniqueSignatureScheme k ℓ d r) (D : PMF (SigPoint k ℓ d r))
    (p : Bits k) (s : Bits r) :
    (∀ j : Fin k, expect D (fun x => sqQ j x (sigConcept S p s x)) =
        expect D (fun x => sqQ0 x (sigConcept S p s x)) * ind (p j)) ∧
      expect D (fun x => sqQ0 x (sigConcept S p s x)) =
        LiRamanTewari.predictionRisk D (sigConcept S p s) (fun _ => false) ∧
      expect D (fun x => sqQ0' x (sigConcept S p s x)) =
        LiRamanTewari.predictionRisk D (sigConcept S p s) (vConcept S p) ∧
      ∀ j : Fin r, expect D (fun x => sqQ' j x (sigConcept S p s x)) =
        expect D (fun x => sqQ0' x (sigConcept S p s x)) * ind (s j) := by
  sorry

/-- SG11 (`theorem_6_20_sq_core`). -/
theorem theorem_6_20_sq_core' (S : UniqueSignatureScheme k ℓ d r) (ε : ℝ) (hε : 0 < ε) :
    (sigSQProgram S ε).Uses (k + r + 2) (ε / 10) ∧
      ∀ (D : PMF (SigPoint k ℓ d r)) (p : Bits k) (s : Bits r)
        (O : SQuery (SigPoint k ℓ d r) → ℝ → ℝ), IsSTATOracle D (sigConcept S p s) O →
          LiRamanTewari.predictionRisk D (sigConcept S p s) ((sigSQProgram S ε).run O) ≤ ε := by
  sorry

/-- SG12 (`theorem_6_20_forger_core`). -/
theorem theorem_6_20_forger_core' (S : UniqueSignatureScheme k ℓ d r) (s : Bits r)
    (ms : List (Bits ℓ)) (μ : PMF (SigPoint k ℓ d r))
    (hμ : tvDist μ (uniformOn (sigLang S (S.pk s) s)) ≤ 1 / 4) :
    3 / 4 - (ms.length : ℝ) / 2 ^ ℓ ≤
      probability μ {z | ∃ m, m ∉ ms ∧ z = (S.pk s, m, S.sign m s, zeroTag r)} := by
  sorry

end

end GenLimit.PACLearningToSample.Proofs
