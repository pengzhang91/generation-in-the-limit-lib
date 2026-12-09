import GenLimit.Paper35_SpaceEfficientGeneration.Proofs.Automata
import GenLimit.Support.DFAAgreement

/-!
# P35 proofs: Lemma 9

Blueprint ids `L9a`–`L9g`. The proof follows the paper (pp. 21–23) with the
relations `D_i` ("the right languages agree on strings of length at least
`i`") on the disjoint union of the two automata. `D_{i+1}` is determined by
`D_i` one step later, so once two consecutive relations agree the sequence is
constant; the number of classes drops at each strict step, so this happens by
`i = |Q₁| + |Q₂| - 1`. The disjoint-union automaton, the relations `D_i`
(`AgreeFrom`) and their stabilization (`agreeFrom_stable_at_card`, blueprint
ids `L9a`–`L9e`) are general and live in `GenLimit.Support.DFAAgreement`.
-/

namespace GenLimit.SpaceEfficientGeneration.Proofs

open GenLimit.SpaceEfficientGeneration GenLimit.Support.DFAAgreement
open scoped symmDiff

universe u v

variable {σ : Type u}

/-- L9f. The bound the proof of Lemma 9 gives: `|Q_A| + |Q_B| - 1`. -/
theorem lemma_9_sharp {Q₁ Q₂ : Type v} [Fintype Q₁] [Fintype Q₂] (A : DFA σ Q₁)
    (B : DFA σ Q₂) (hfin : (langOf A ∆ langOf B).Finite) (x : List σ)
    (hx : Fintype.card Q₁ + Fintype.card Q₂ - 1 ≤ x.length) :
    x ∉ langOf A ∆ langOf B := by
  classical
  intro hxmem
  obtain ⟨Bd, hBd⟩ : ∃ Bd : ℕ, ∀ y ∈ langOf A ∆ langOf B, y.length < Bd :=
    ⟨hfin.toFinset.sup List.length + 1, fun y hy =>
      Nat.lt_succ_of_le (Finset.le_sup (f := List.length) (hfin.mem_toFinset.mpr hy))⟩
  have hmemA : ∀ y, y ∈ langOf A ↔ A.evalFrom A.start y ∈ A.accept := fun y => Iff.rfl
  have hmemB : ∀ y, y ∈ langOf B ↔ B.evalFrom B.start y ∈ B.accept := fun y => Iff.rfl
  have hacc : ∀ y, ((sumDFA A B).evalFrom (Sum.inl A.start) y ∈ (sumDFA A B).accept ↔
      (sumDFA A B).evalFrom (Sum.inr B.start) y ∈ (sumDFA A B).accept) ↔
      (y ∈ langOf A ↔ y ∈ langOf B) := by
    intro y
    rw [sumDFA_evalFrom_inl, sumDFA_evalFrom_inr, hmemA, hmemB]
    rfl
  have hagree : AgreeFrom (sumDFA A B) Bd (Sum.inl A.start) (Sum.inr B.start) := by
    intro w hw
    rw [hacc]
    by_contra hne
    have hw' : w ∈ langOf A ∆ langOf B := by
      rw [Set.mem_symmDiff]
      tauto
    have := hBd w hw'
    omega
  haveI : Nonempty (Q₁ ⊕ Q₂) := ⟨Sum.inl A.start⟩
  have h2 := agreeFrom_stable_at_card (sumDFA A B) _ _ _ hagree
  rw [Fintype.card_sum] at h2
  have h3 := (hacc x).mp (h2 x hx)
  rw [Set.mem_symmDiff] at hxmem
  tauto

/-- L9g. Lemma 9 (pp. 10, 21). -/
theorem lemma_9 {Q₁ Q₂ : Type v} [Fintype Q₁] [Fintype Q₂] (A : DFA σ Q₁) (B : DFA σ Q₂)
    {s : ℕ} (hA : Fintype.card Q₁ ≤ s) (hB : Fintype.card Q₂ ≤ s)
    (hfin : (langOf A ∆ langOf B).Finite) (x : List σ) (hx : 2 * s - 1 ≤ x.length) :
    x ∉ langOf A ∆ langOf B := by
  exact lemma_9_sharp A B hfin x (by omega)

end GenLimit.SpaceEfficientGeneration.Proofs
