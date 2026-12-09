import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Proofs.Common

/-!
# Paper 47 proofs: the counting witnesses of Theorems 7 and 10

Blueprint ids W1–W3.
-/

namespace GenLimit.SampleComplexityNPF.Proofs

open GenLimit.Generic GenLimit.ComplexityBarriers GenLimit.SampleComplexityNPF
open scoped Classical

/-- W1: the counting automaton recognizes `countAtMost b s` (for `s ≥ 1`). -/
theorem countNFA_accepts (b : Bool) (s : ℕ) (hs : 1 ≤ s) :
    (countNFA b s).accepts = countAtMost b s := by
  sorry

/-- W2: the intersection of the two counting languages is finite. -/
theorem countAtMost_inter_finite (s : ℕ) :
    (countAtMost true s ∩ countAtMost false s).Finite := by
  sorry

/-- W3: it has `C(2s, s) - 1` words: `Σ_{i,j<s} C(i+j, i) = C(2s, s) - 1`. -/
theorem countAtMost_inter_ncard (s : ℕ) (hs : 1 ≤ s) :
    (countAtMost true s ∩ countAtMost false s).ncard = Nat.choose (2 * s) s - 1 := by
  sorry

end GenLimit.SampleComplexityNPF.Proofs
