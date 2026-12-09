import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Examples
import GenLimit.Support.Presentations

/-!
# Paper 47 proofs: shared helpers

Blueprint ids C1–C4 (`p47/02_blueprint.md`): threshold monotonicity, a
threshold for every finite collection, the two-language obstruction read
backwards, and a presentation that starts with a given finite list.
-/

namespace GenLimit.SampleComplexityNPF.Proofs

open GenLimit.Generic GenLimit.ComplexityBarriers GenLimit.SampleComplexityNPF
open scoped Classical

variable {α : Type*}

/-- C1: a larger noiseless threshold is easier. -/
theorem mGeneratable_mono {C : Generic.LanguageClass α} {m m' : ℕ} (hm : m ≤ m')
    (h : MGeneratable C m) : MGeneratable C m' := by
  sorry

/-- C2: every finite collection has some noiseless threshold. -/
theorem exists_mGeneratable_of_finset [Nonempty α] (F : Finset (Set α)) :
    ∃ b, MGeneratable (F : Set (Set α)) b := by
  sorry

/-- C3: two infinite languages without threshold `m` meet in a finite set
with at least `m` elements. -/
theorem pair_inter_of_not_mGeneratable {L₁ L₂ : Set α} (h₁ : L₁.Infinite)
    (h₂ : L₂.Infinite) {m : ℕ} (h : ¬ MGeneratable {L₁, L₂} m) :
    (L₁ ∩ L₂).Finite ∧ m ≤ (L₁ ∩ L₂).ncard := by
  sorry

/-- C4: a presentation of a nonempty language that starts with a given list
of its elements. -/
theorem exists_presents_list [Countable α] {L : Set α} (l : List α) (hl : ∀ x ∈ l, x ∈ L)
    (hL : L.Nonempty) :
    ∃ stream : Generic.Stream α, Generic.Presents stream L ∧
      (fun i : Fin l.length => stream i) = l.get ∧ Generic.sample stream l.length = l.toFinset := by
  sorry

end GenLimit.SampleComplexityNPF.Proofs
