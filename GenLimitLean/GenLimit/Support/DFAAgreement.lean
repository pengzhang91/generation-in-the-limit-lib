import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Computability.DFA
import Mathlib.Data.Finite.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Lattice
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Vector.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Extension.Linear
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Agreement of right languages on long strings

Paper-independent facts about Mathlib's `DFA`, in the style of the
partition-refinement argument for DFA equivalence:

* `sumDFA A B` runs `A` on the left states and `B` on the right states
  (`sumDFA_evalFrom_inl`, `sumDFA_evalFrom_inr`);
* `AgreeFrom M i p q`: the states `p` and `q` accept the same strings of
  length at least `i`. This is an equivalence relation, monotone in `i`, and
  `AgreeFrom M (i + 1) p q` iff `AgreeFrom M i` holds after every symbol
  (`agreeFrom_succ_iff`);
* the relations stabilize by `|Q| - 1`: agreement on all strings of length at
  least some `j` implies agreement on all strings of length at least `|Q| - 1`
  (`agreeFrom_stable_at_card`).
-/

namespace GenLimit.Support.DFAAgreement

universe u v

variable {σ : Type u}

/-- The disjoint-union automaton: `A` on the left states, `B` on the right
states (its start state is irrelevant). -/
def sumDFA {Q₁ Q₂ : Type v} (A : DFA σ Q₁) (B : DFA σ Q₂) : DFA σ (Q₁ ⊕ Q₂) where
  step q a := Sum.elim (fun q => Sum.inl (A.step q a)) (fun q => Sum.inr (B.step q a)) q
  start := Sum.inl A.start
  accept := {q | Sum.elim (fun q => q ∈ A.accept) (fun q => q ∈ B.accept) q}

theorem sumDFA_evalFrom_inl {Q₁ Q₂ : Type v} (A : DFA σ Q₁) (B : DFA σ Q₂) (q : Q₁)
    (x : List σ) : (sumDFA A B).evalFrom (Sum.inl q) x = Sum.inl (A.evalFrom q x) := by
  induction x generalizing q with
  | nil => rfl
  | cons a x ih => exact ih _

theorem sumDFA_evalFrom_inr {Q₁ Q₂ : Type v} (A : DFA σ Q₁) (B : DFA σ Q₂) (q : Q₂)
    (x : List σ) : (sumDFA A B).evalFrom (Sum.inr q) x = Sum.inr (B.evalFrom q x) := by
  induction x generalizing q with
  | nil => rfl
  | cons a x ih => exact ih _

/-- The right languages of `p` and `q` agree on strings of length at least
`i`. -/
def AgreeFrom {Q : Type v} (M : DFA σ Q) (i : ℕ) (p q : Q) : Prop :=
  ∀ w : List σ, i ≤ w.length → (M.evalFrom p w ∈ M.accept ↔ M.evalFrom q w ∈ M.accept)

theorem agreeFrom_equivalence {Q : Type v} (M : DFA σ Q) (i : ℕ) :
    Equivalence (AgreeFrom M i) := by
  exact ⟨fun _ _ _ => Iff.rfl, fun h w hw => (h w hw).symm,
    fun h1 h2 w hw => (h1 w hw).trans (h2 w hw)⟩

theorem agreeFrom_mono {Q : Type v} (M : DFA σ Q) {i j : ℕ} (hij : i ≤ j) {p q : Q}
    (h : AgreeFrom M i p q) : AgreeFrom M j p q := by
  exact fun w hw => h w (le_trans hij hw)

/-- `AgreeFrom M (i + 1) p q` iff `AgreeFrom M i` holds after every symbol. -/
theorem agreeFrom_succ_iff {Q : Type v} (M : DFA σ Q) (i : ℕ) (p q : Q) :
    AgreeFrom M (i + 1) p q ↔ ∀ a, AgreeFrom M i (M.step p a) (M.step q a) := by
  constructor
  · intro h a w hw
    exact h (a :: w) (by simp only [List.length_cons]; omega)
  · intro h w hw
    cases w with
    | nil => simp at hw
    | cons a w => exact h a w (by simp only [List.length_cons] at hw; omega)

/-- Once `AgreeFrom M (i + 1) ⊆ AgreeFrom M i`, every later relation is
contained in `AgreeFrom M i`. -/
theorem agreeFrom_stable {Q : Type v} (M : DFA σ Q) {i : ℕ}
    (h : ∀ p q, AgreeFrom M (i + 1) p q → AgreeFrom M i p q) :
    ∀ j, i ≤ j → ∀ p q, AgreeFrom M j p q → AgreeFrom M i p q := by
  intro j hij
  induction j, hij using Nat.le_induction with
  | base => intro p q h; exact h
  | succ j hij ih =>
    intro p q hpq
    apply h
    rw [agreeFrom_succ_iff] at hpq ⊢
    exact fun a => ih _ _ (hpq a)

/-- The relations stabilize by `|Q| - 1` (each strict step lowers the number
of classes). -/
theorem agreeFrom_stable_at_card {Q : Type v} [Fintype Q] [Nonempty Q] (M : DFA σ Q) :
    ∀ j p q, AgreeFrom M j p q → AgreeFrom M (Fintype.card Q - 1) p q := by
  classical
  let S : ℕ → Setoid Q := fun i => ⟨AgreeFrom M i, agreeFrom_equivalence M i⟩
  let n : ℕ → ℕ := fun i => Fintype.card (Quotient (S i))
  have hstep : ∀ i,
      (∀ p q, AgreeFrom M (i + 1) p q → AgreeFrom M i p q) ∨ n (i + 1) < n i := by
    intro i
    by_cases hst : ∀ p q, AgreeFrom M (i + 1) p q → AgreeFrom M i p q
    · exact Or.inl hst
    · right
      push_neg at hst
      obtain ⟨p, q, h1, h2⟩ := hst
      let f : Quotient (S i) → Quotient (S (i + 1)) :=
        Quotient.map id (fun a b h => agreeFrom_mono M (Nat.le_succ i) h)
      have hsurj : Function.Surjective f := by
        intro y
        induction y using Quotient.inductionOn with
        | h a => exact ⟨Quotient.mk _ a, rfl⟩
      have hninj : ¬ Function.Injective f := by
        intro hinj
        have hq : (Quotient.mk (S i) p) = Quotient.mk (S i) q := hinj (Quotient.sound h1)
        exact h2 (Quotient.exact hq)
      exact Fintype.card_lt_of_surjective_not_injective f hsurj hninj
  have hpos : ∀ i, 1 ≤ n i := fun i => by
    obtain ⟨q⟩ := ‹Nonempty Q›
    haveI : Nonempty (Quotient (S i)) := ⟨Quotient.mk _ q⟩
    exact Fintype.card_pos
  have hn0 : n 0 ≤ Fintype.card Q := Fintype.card_quotient_le _
  have hc : 0 < Fintype.card Q := Fintype.card_pos
  have hex : ∃ i, i ≤ Fintype.card Q - 1 ∧
      ∀ p q, AgreeFrom M (i + 1) p q → AgreeFrom M i p q := by
    by_contra hne
    push_neg at hne
    have hstrict : ∀ i, i ≤ Fintype.card Q - 1 → n (i + 1) < n i := by
      intro i hi
      rcases hstep i with h | h
      · exfalso
        obtain ⟨p, q, h1, h2⟩ := hne i hi
        exact h2 (h p q h1)
      · exact h
    have hdec : ∀ i, i ≤ Fintype.card Q - 1 → n (i + 1) + (i + 1) ≤ n 0 := by
      intro i
      induction i with
      | zero => intro hi; have := hstrict 0 hi; omega
      | succ i ih =>
        intro hi
        have h1 := ih (by omega)
        have h2 := hstrict (i + 1) hi
        omega
    have h1 := hdec (Fintype.card Q - 1) le_rfl
    have h2 := hpos (Fintype.card Q - 1 + 1)
    omega
  obtain ⟨i, hi, hst⟩ := hex
  intro j p q hpq
  have hj : AgreeFrom M (max i j) p q := agreeFrom_mono M (le_max_right _ _) hpq
  have hi' := agreeFrom_stable M hst (max i j) (le_max_left _ _) p q hj
  exact agreeFrom_mono M hi hi'

end GenLimit.Support.DFAAgreement
