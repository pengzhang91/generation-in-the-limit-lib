import GenLimit.Paper35_SpaceEfficientGeneration.Examples
import Mathlib.Data.Set.Card
import Mathlib.Data.Vector.Basic
import Mathlib.Data.Finite.Card
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# P35 proofs: automata facts

Blueprint ids `A1`–`A12` (see `p35/02_blueprint.md` in the queue folder).
Products, the length threshold automaton, padding an automaton to exactly
`s` states with start state `0`, the number of automata on `Fin s`, counting
strings by length, and the pumping characterization of infinite DFA
languages.
-/

namespace GenLimit.SpaceEfficientGeneration.Proofs

open GenLimit.SpaceEfficientGeneration
open scoped symmDiff

universe u v w

section Product

variable {σ : Type u}

/-- A1. The product automaton runs both automata in parallel. -/
theorem evalFrom_productDFA {Q₁ : Type v} {Q₂ : Type w} (C : DFA σ Q₁) (D : DFA σ Q₂)
    (rule : Prop → Prop → Prop) (q : Q₁ × Q₂) (x : List σ) :
    (productDFA C D rule).evalFrom q x = (C.evalFrom q.1 x, D.evalFrom q.2 x) := by
  sorry

/-- A1. The language of the product automaton (Appendix B). -/
theorem langOf_productDFA {Q₁ : Type v} {Q₂ : Type w} (C : DFA σ Q₁) (D : DFA σ Q₂)
    (rule : Prop → Prop → Prop) :
    langOf (productDFA C D rule) = {x | rule (x ∈ langOf C) (x ∈ langOf D)} := by
  sorry

/-- A2. A DFA on a finite state type, renumbered as a `FinDFA`. -/
noncomputable def finDFAOf {Q : Type v} [Finite Q] (M : DFA σ Q) : FinDFA σ :=
  ⟨Nat.card Q, DFA.reindex (Finite.equivFin Q) M⟩

theorem finDFAOf_lang {Q : Type v} [Finite Q] (M : DFA σ Q) :
    (finDFAOf M).lang = langOf M := by
  sorry

/-- A3. The product of two `FinDFA`s, renumbered by `finProdFinEquiv`. -/
def finProd (A B : FinDFA σ) (rule : Prop → Prop → Prop) : FinDFA σ :=
  ⟨A.size * B.size, DFA.reindex finProdFinEquiv (productDFA A.dfa B.dfa rule)⟩

theorem finProd_lang (A B : FinDFA σ) (rule : Prop → Prop → Prop) :
    (finProd A B rule).lang = {x | rule (x ∈ A.lang) (x ∈ B.lang)} := by
  sorry

@[simp] theorem finProd_size (A B : FinDFA σ) (rule : Prop → Prop → Prop) :
    (finProd A B rule).size = A.size * B.size :=
  rfl

/-- A4. `B` of the proof of Theorem 10 accepts exactly the strings of length
at least `n`. -/
theorem lengthAtLeastDFA_lang (n : ℕ) :
    (lengthAtLeastDFA σ n).lang = {x | n ≤ x.length} := by
  sorry

end Product

section Padding

variable {σ : Type u}

/-- A5. An automaton with at most `s` states can be padded to exactly `s`
states with start state `0`, without changing its language. -/
theorem exists_dfa_fin_start_zero {s : ℕ} {L : Set (List σ)} (h : DFAAtMost s L) :
    ∃ M : DFA σ (Fin s), (M.start : ℕ) = 0 ∧ langOf M = L := by
  sorry

/-- A6. The automata on `Fin s` form a finite type. -/
instance finite_dfa_fin [Finite σ] (s : ℕ) : Finite (DFA σ (Fin s)) := by
  sorry

/-- A6. There are `s^{ks} · s · 2^s` automata on `Fin s`. -/
theorem card_dfa_fin_le [Fintype σ] (s : ℕ) :
    Nat.card (DFA σ (Fin s)) ≤ s ^ (Fintype.card σ * s) * s * 2 ^ s := by
  sorry

/-- A11. p. 5: `C_{s,k}` is finite with at most `2^s s^{ks}` languages. -/
theorem dfaClass_finite_card (σ : Type u) [Fintype σ] [DecidableEq σ] (s : ℕ) :
    (dfaClass σ s).Finite ∧ (dfaClass σ s).ncard ≤ 2 ^ s * s ^ (Fintype.card σ * s) := by
  sorry

end Padding

section Counting

variable (σ : Type u)

/-- A7. There are `k^i` strings of length `i`. -/
theorem encard_length_eq [Fintype σ] (i : ℕ) :
    {x : List σ | x.length = i}.encard = ((Fintype.card σ ^ i : ℕ) : ℕ∞) := by
  sorry

/-- A12. Finitely many strings have length at most `n`. -/
theorem shortStrings_finite [Finite σ] (n : ℕ) : (shortStrings σ n).Finite := by
  sorry

/-- A8. The number of strings of length at most `n` is `1 + k + ⋯ + kⁿ`. -/
theorem encard_shortStrings [Fintype σ] (n : ℕ) :
    (shortStrings σ n).encard =
      ((∑ i ∈ Finset.range (n + 1), Fintype.card σ ^ i : ℕ) : ℕ∞) := by
  sorry

/-- A9. For `k ≥ 2`, `1 + k + ⋯ + kⁿ ≤ 2 kⁿ`. -/
theorem geom_sum_le_two_mul {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), k ^ i ≤ 2 * k ^ n := by
  sorry

/-- A9'. `1 + k + ⋯ + kⁿ ≤ (k + 1)ⁿ`. -/
theorem geom_sum_le_succ_pow (k n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), k ^ i ≤ (k + 1) ^ n := by
  sorry

end Counting

section Pumping

variable {σ : Type u}

/-- A10. p. 9: a DFA language over a finite alphabet is infinite iff it
contains a string at least as long as the number of states. -/
theorem dfa_language_infinite_iff [Finite σ] {Q : Type v} [Fintype Q] (M : DFA σ Q) :
    (langOf M).Infinite ↔ ∃ x ∈ langOf M, Fintype.card Q ≤ x.length := by
  sorry

end Pumping

end GenLimit.SpaceEfficientGeneration.Proofs
