import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Proofs.Common

/-!
# Paper 47 proofs: partially-ordered automata (Theorem 2)

Blueprint ids PO1–PO2.
-/

namespace GenLimit.SampleComplexityNPF.Proofs

open GenLimit.Generic GenLimit.ComplexityBarriers GenLimit.SampleComplexityNPF
open scoped Classical

variable {σ : Type*}

/-- PO1: a run of a PONFA with `q` states changes state at most `q - 1`
times (it never returns to a state it has left). -/
theorem po_run_change_count {q : ℕ} (M : NFA σ (Fin q)) (hM : IsPartiallyOrdered M)
    (w : List σ) (run : ℕ → Fin q)
    (hrun : ∀ i (h : i < w.length), run (i + 1) ∈ M.step (run i) (w.get ⟨i, h⟩)) :
    ((Finset.range w.length).filter fun i => run (i + 1) ≠ run i).card ≤ q - 1 := by
  sorry

/-- PO2: in a finite intersection of PO languages, each recognized by a
PONFA with at most `s` states, every word has length at most `|F|(s-1)`
(otherwise a letter read in a common self-loop can be pumped). -/
theorem po_finite_intersection_short (F : Finset (Set (List σ))) (s : ℕ)
    (hpo : ∀ L ∈ F, POAtMost s L) (S : Set (Set (List σ))) (hS : S ⊆ ↑F)
    (hfin : (Support.classIntersection S).Finite) :
    ∀ w ∈ Support.classIntersection S, w.length ≤ F.card * (s - 1) := by
  sorry

end GenLimit.SampleComplexityNPF.Proofs
