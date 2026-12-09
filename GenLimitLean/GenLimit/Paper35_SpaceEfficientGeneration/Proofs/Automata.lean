import GenLimit.Paper35_SpaceEfficientGeneration.Examples
import GenLimit.Support.FiniteDFAs
import GenLimit.Support.StringCounting
import Mathlib.Data.Set.Card
import Mathlib.Data.Vector.Basic
import Mathlib.Data.Finite.Card
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Set.Finite.List
import Mathlib.Computability.DFA

/-!
# P35 proofs: automata facts

Blueprint ids `A1`–`A12` (see `p35/02_blueprint.md` in the queue folder).
Products, the length threshold automaton, padding an automaton to exactly
`s` states with start state `0`, the number of languages in `C_{s,k}`, the
number of short strings, and the pumping characterization of infinite DFA
languages. The general facts behind them are in `GenLimit.Support`: the
finite type of automata on `Fin s` and the pumping characterization in
`FiniteDFAs`, the count of strings of each length and the geometric sums in
`StringCounting`.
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
  induction x generalizing q with
  | nil => rfl
  | cons a x ih => exact ih _

/-- A1. The language of the product automaton (Appendix B). -/
theorem langOf_productDFA {Q₁ : Type v} {Q₂ : Type w} (C : DFA σ Q₁) (D : DFA σ Q₂)
    (rule : Prop → Prop → Prop) :
    langOf (productDFA C D rule) = {x | rule (x ∈ langOf C) (x ∈ langOf D)} := by
  ext x
  change (productDFA C D rule).evalFrom (C.start, D.start) x ∈ (productDFA C D rule).accept ↔
    rule (C.evalFrom C.start x ∈ C.accept) (D.evalFrom D.start x ∈ D.accept)
  rw [evalFrom_productDFA]
  rfl

/-- A2. A DFA on a finite state type, renumbered as a `FinDFA`. -/
noncomputable def finDFAOf {Q : Type v} [Finite Q] (M : DFA σ Q) : FinDFA σ :=
  ⟨Nat.card Q, DFA.reindex (Finite.equivFin Q) M⟩

theorem finDFAOf_lang {Q : Type v} [Finite Q] (M : DFA σ Q) :
    (finDFAOf M).lang = langOf M := by
  simp [finDFAOf, FinDFA.lang, langOf, DFA.accepts_reindex]

/-- A3. The product of two `FinDFA`s, renumbered by `finProdFinEquiv`. -/
def finProd (A B : FinDFA σ) (rule : Prop → Prop → Prop) : FinDFA σ :=
  ⟨A.size * B.size, DFA.reindex finProdFinEquiv (productDFA A.dfa B.dfa rule)⟩

theorem finProd_lang (A B : FinDFA σ) (rule : Prop → Prop → Prop) :
    (finProd A B rule).lang = {x | rule (x ∈ A.lang) (x ∈ B.lang)} := by
  simp only [finProd, FinDFA.lang, langOf, DFA.accepts_reindex]
  exact langOf_productDFA A.dfa B.dfa rule

@[simp] theorem finProd_size (A B : FinDFA σ) (rule : Prop → Prop → Prop) :
    (finProd A B rule).size = A.size * B.size :=
  rfl

/-- A4. `B` of the proof of Theorem 10 accepts exactly the strings of length
at least `n`. -/
theorem lengthAtLeastDFA_lang (n : ℕ) :
    (lengthAtLeastDFA σ n).lang = {x | n ≤ x.length} := by
  have key : ∀ (q : Fin (lengthAtLeastDFA σ n).size) (x : List σ),
      ((lengthAtLeastDFA σ n).dfa.evalFrom q x).val = min (q.val + x.length) n := by
    intro q x
    induction x generalizing q with
    | nil =>
      have hq : q.val < n + 1 := q.isLt
      simp only [DFA.evalFrom_nil, List.length_nil, Nat.add_zero]
      omega
    | cons a x ih =>
      change ((lengthAtLeastDFA σ n).dfa.evalFrom ((lengthAtLeastDFA σ n).dfa.step q a) x).val = _
      rw [ih]
      have hs : ((lengthAtLeastDFA σ n).dfa.step q a).val = min (q.val + 1) n := rfl
      rw [hs, List.length_cons]
      omega
  ext x
  change ((lengthAtLeastDFA σ n).dfa.evalFrom (lengthAtLeastDFA σ n).dfa.start x).val = n ↔ _
  rw [key]
  have h0 : ((lengthAtLeastDFA σ n).dfa.start).val = 0 := rfl
  rw [h0, Set.mem_setOf_eq]
  omega

end Product

section Padding

variable {σ : Type u}

/-- A5. An automaton with at most `s` states can be padded to exactly `s`
states with start state `0`, without changing its language. -/
theorem exists_dfa_fin_start_zero {s : ℕ} {L : Set (List σ)} (h : DFAAtMost s L) :
    ∃ M : DFA σ (Fin s), (M.start : ℕ) = 0 ∧ langOf M = L := by
  obtain ⟨n, hn, M, rfl⟩ := h
  have hn0 : 0 < n := Fin.pos M.start
  let z : Fin n := ⟨0, hn0⟩
  let M₁ := DFA.reindex (Equiv.swap M.start z) M
  have hM₁start : M₁.start = z := by
    simp [M₁, DFA.reindex]
  have hM₁ : langOf M₁ = langOf M := DFA.accepts_reindex M _
  let M₂ : DFA σ (Fin s) :=
    { step := fun q a => if h : q.val < n then Fin.castLE hn (M₁.step ⟨q.val, h⟩ a) else q
      start := Fin.castLE hn M₁.start
      accept := {q | ∃ h : q.val < n, (⟨q.val, h⟩ : Fin n) ∈ M₁.accept} }
  have hev : ∀ (q : Fin n) (x : List σ),
      M₂.evalFrom (Fin.castLE hn q) x = Fin.castLE hn (M₁.evalFrom q x) := by
    intro q x
    induction x generalizing q with
    | nil => rfl
    | cons a x ih =>
      change M₂.evalFrom (M₂.step (Fin.castLE hn q) a) x =
        Fin.castLE hn (M₁.evalFrom (M₁.step q a) x)
      have hstep : M₂.step (Fin.castLE hn q) a = Fin.castLE hn (M₁.step q a) := by
        simp [M₂, q.isLt]
      rw [hstep, ih]
  refine ⟨M₂, ?_, ?_⟩
  · simp [M₂, hM₁start, z]
  · rw [← hM₁]
    ext x
    change M₂.evalFrom M₂.start x ∈ M₂.accept ↔ M₁.evalFrom M₁.start x ∈ M₁.accept
    rw [show M₂.start = Fin.castLE hn M₁.start from rfl, hev]
    simp [M₂]

/-- A11. p. 5: `C_{s,k}` is finite with at most `2^s s^{ks}` languages. -/
theorem dfaClass_finite_card (σ : Type u) [Fintype σ] [DecidableEq σ] (s : ℕ) :
    (dfaClass σ s).Finite ∧ (dfaClass σ s).ncard ≤ 2 ^ s * s ^ (Fintype.card σ * s) := by
  classical
  let F : (Fin s → σ → Fin s) × Set (Fin s) → Set (List σ) := fun p =>
    if h : 0 < s then langOf (⟨p.1, ⟨0, h⟩, p.2⟩ : DFA σ (Fin s)) else ∅
  have hsub : dfaClass σ s ⊆ Set.range F := by
    intro L hL
    obtain ⟨M, hM0, rfl⟩ := exists_dfa_fin_start_zero hL
    have hs : 0 < s := Fin.pos M.start
    refine ⟨(M.step, M.accept), ?_⟩
    simp only [F, dif_pos hs]
    congr 1
    obtain ⟨step, start, accept⟩ := M
    have : start = ⟨0, hs⟩ := Fin.ext hM0
    subst this
    rfl
  refine ⟨(Set.finite_range F).subset hsub, ?_⟩
  calc (dfaClass σ s).ncard ≤ (Set.range F).ncard := Set.ncard_le_ncard hsub (Set.finite_range F)
    _ = (F '' Set.univ).ncard := by rw [Set.image_univ]
    _ ≤ (Set.univ : Set ((Fin s → σ → Fin s) × Set (Fin s))).ncard := Set.ncard_image_le
    _ = 2 ^ s * s ^ (Fintype.card σ * s) := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card]
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_set]
      rw [pow_mul]
      ring

end Padding

section Counting

variable (σ : Type u)

/-- A8. The number of strings of length at most `n` is `1 + k + ⋯ + kⁿ`. -/
theorem encard_shortStrings [Fintype σ] (n : ℕ) :
    (shortStrings σ n).encard =
      ((∑ i ∈ Finset.range (n + 1), Fintype.card σ ^ i : ℕ) : ℕ∞) := by
  induction n with
  | zero =>
    have h : shortStrings σ 0 = {x : List σ | x.length = 0} := by
      ext x; simp [shortStrings]
    rw [h, GenLimit.Support.StringCounting.encard_length_eq]
    simp
  | succ n ih =>
    have hsplit : shortStrings σ (n + 1) = shortStrings σ n ∪ {x : List σ | x.length = n + 1} := by
      ext x; simp only [shortStrings, Set.mem_setOf_eq, Set.mem_union]; omega
    have hdisj : Disjoint (shortStrings σ n) {x : List σ | x.length = n + 1} := by
      rw [Set.disjoint_left]
      intro x hx hx'
      simp only [shortStrings, Set.mem_setOf_eq] at hx hx'
      omega
    rw [hsplit, Set.encard_union_eq hdisj, ih, GenLimit.Support.StringCounting.encard_length_eq,
      ← Nat.cast_add,
      ← Finset.sum_range_succ]

/-- A12. Finitely many strings have length at most `n`. -/
theorem shortStrings_finite [Finite σ] (n : ℕ) : (shortStrings σ n).Finite :=
  List.finite_length_le σ n

/-- A9. For `k ≥ 2`, `1 + k + ⋯ + kⁿ ≤ 2 kⁿ` (`Support.StringCounting`). -/
theorem geom_sum_le_two_mul {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), k ^ i ≤ 2 * k ^ n :=
  GenLimit.Support.StringCounting.geom_sum_le_two_mul hk n

end Counting

section Pumping

variable {σ : Type u}

/-- A10. p. 9: a DFA language over a finite alphabet is infinite iff it
contains a string at least as long as the number of states
(`Support.FiniteDFAs.accepts_infinite_iff`). -/
theorem dfa_language_infinite_iff [Finite σ] {Q : Type v} [Fintype Q] (M : DFA σ Q) :
    (langOf M).Infinite ↔ ∃ x ∈ langOf M, Fintype.card Q ≤ x.length :=
  GenLimit.Support.FiniteDFAs.accepts_infinite_iff M

end Pumping

end GenLimit.SpaceEfficientGeneration.Proofs
