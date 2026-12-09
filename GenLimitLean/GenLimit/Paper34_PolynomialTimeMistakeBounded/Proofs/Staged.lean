import GenLimit.Paper34_PolynomialTimeMistakeBounded.Proofs.Plays
import GenLimit.Support.StagedHistories

/-!
# Paper 34 proofs: staged listings

Source: the adversaries in the proofs of Proposition 23 and Corollary 24 e of
Jimenez, Kozachinskiy, Opazo, arXiv:2606.16077v3 (pp. 14–16).

Both adversaries list a growing chain of finite sets `A 0 ⊆ A 1 ⊆ ⋯`: first
`A 0`, then the new words of `A 1`, and so on. Each block is listed in the fixed
order `Finset.toList`, so the first `|A k|` listed words depend only on
`A 0, …, A k`. That is what makes the generator's output at the end of a stage
a function of the adversary's earlier choices.

The staged list (`stagedList`, ST1–ST4) and the prefix facts for padded
histories (formerly ST6–ST7) are paper-independent and live in
`GenLimit.Support.StagedHistories`; the padded history is Core's
`Generic.historyThenFallback`. This file keeps ST5, which is about the paper's
`ListsExactly`.
-/

namespace GenLimit.PolynomialTimeMistakeBounded.Proofs

open GenLimit.Generic GenLimit.PolynomialTimeMistakeBounded GenLimit.Support.StagedHistories

universe u

variable {α : Type u}

/-- ST5. A list without repetitions, as Core's padded history, lists the set of
its entries. -/
theorem historyThenFallback_listsExactly {l : List α} (hl : l.Nodup) (d : α) :
    ListsExactly (historyThenFallback l d) {a | a ∈ l} l.length := by
  have hget : ∀ i (hi : i < l.length), historyThenFallback l d i = l[i] :=
    fun i hi => historyThenFallback_of_lt d hi
  refine ⟨?_, ?_⟩
  · intro a ha b hb hab
    have ha' : a < l.length := ha
    have hb' : b < l.length := hb
    rw [hget a ha', hget b hb'] at hab
    exact (List.Nodup.getElem_inj_iff hl).1 hab
  · ext z
    simp only [Set.mem_image, Set.mem_Iio, Set.mem_setOf_eq]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [hget i hi]; exact List.getElem_mem _
    · intro hz
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hz
      exact ⟨i, hi, hget i hi⟩

end GenLimit.PolynomialTimeMistakeBounded.Proofs
