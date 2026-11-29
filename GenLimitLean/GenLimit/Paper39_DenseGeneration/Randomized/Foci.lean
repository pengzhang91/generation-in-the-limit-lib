import GenLimit.Paper39_DenseGeneration.Randomized.Incomplete
import GenLimit.Paper39_DenseGeneration.MultiOrder.Foci

/-! # Relevant foci of randomized patient-scope (Lemma C.3) -/

namespace GenLimit.DenseGeneration.Randomized

open Blocks MultiOrder
open scoped Classical

theorem lemma_C_3 (O : OracleFamily) (π : (r m : ℕ) → Equiv.Perm (Fin m))
    {a : ℕ → ℕ} {z : ℕ} (hp : Presents a (O.language z)) (hi : Function.Injective a) :
    ∃ T, FocusCount (variableRule O π) a (O.language z) (Equiv.refl ℕ) T := by
  let rule := variableRule O π
  obtain ⟨T,hT⟩ := eventually_settled O a (tick rule a) hp (cofinal_creation rule a)
  let D := singleHeadData O variableSize variableSize_pos (fun r _ _ => π r _) 1 variableSize_pos a
  refine ⟨T,?_⟩
  intro n S hS
  let σ := Equiv.refl ℕ
  simpa only [head_card σ (O.infinite' z)] using
    distinct_focus_bound rule a hp hi hT D (headSet σ (O.language z) n)
      (head_initial σ (O.infinite' z) n) S hS

end GenLimit.DenseGeneration.Randomized
