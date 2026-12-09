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
# Finitely many automata on `Fin s`, and infinite DFA languages

Paper-independent facts about Mathlib's `DFA`:

* a DFA is determined by its transition function, start state and accepting
  set (`dfa_triple_injective`), so over a finite alphabet the automata on
  `Fin s` form a finite type (`finite_dfa_fin`) with at most
  `s^{ks} · s · 2^s` elements, `k` the alphabet size (`card_dfa_fin_le`);
* over a finite alphabet, the language of a DFA is infinite iff it contains a
  string at least as long as the number of states (`accepts_infinite_iff`,
  from Mathlib's pumping lemma).
-/

namespace GenLimit.Support.FiniteDFAs

universe u v

variable {σ : Type u}

/-- An automaton is determined by its transition, start and accepting set. -/
theorem dfa_triple_injective {Q : Type v} :
    Function.Injective (fun M : DFA σ Q => (M.step, M.start, M.accept)) := by
  intro M M' h
  cases M
  cases M'
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  subst h1 h2 h3
  rfl

/-- The automata on `Fin s` over a finite alphabet form a finite type. -/
instance finite_dfa_fin [Finite σ] (s : ℕ) : Finite (DFA σ (Fin s)) := by
  classical
  haveI := Fintype.ofFinite σ
  exact Finite.of_injective _ (dfa_triple_injective (σ := σ) (Q := Fin s))

/-- There are at most `s^{ks} · s · 2^s` automata on `Fin s`. -/
theorem card_dfa_fin_le [Fintype σ] (s : ℕ) :
    Nat.card (DFA σ (Fin s)) ≤ s ^ (Fintype.card σ * s) * s * 2 ^ s := by
  classical
  calc Nat.card (DFA σ (Fin s))
      ≤ Nat.card ((Fin s → σ → Fin s) × Fin s × Set (Fin s)) :=
        Nat.card_le_card_of_injective _ (dfa_triple_injective (σ := σ) (Q := Fin s))
    _ = s ^ (Fintype.card σ * s) * s * 2 ^ s := by
      rw [Nat.card_eq_fintype_card]
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_set]
      rw [pow_mul]
      ring

/-- Over a finite alphabet, a DFA language is infinite iff it contains a
string at least as long as the number of states. -/
theorem accepts_infinite_iff [Finite σ] {Q : Type v} [Fintype Q] (M : DFA σ Q) :
    Set.Infinite (M.accepts : Set (List σ)) ↔
      ∃ x ∈ M.accepts, Fintype.card Q ≤ x.length := by
  constructor
  · intro hinf
    by_contra hno
    push_neg at hno
    apply hinf
    refine (List.finite_length_lt σ (Fintype.card Q)).subset ?_
    intro x hx
    exact hno x hx
  · rintro ⟨x, hx, hlen⟩
    obtain ⟨a, b, c, -, -, hb, hsub⟩ := M.pumping_lemma hx hlen
    have hmem : ∀ n, a ++ (List.replicate n b).flatten ++ c ∈ M.accepts := by
      intro n
      apply hsub
      rw [Language.mem_mul]
      refine ⟨a ++ (List.replicate n b).flatten, ?_, c, rfl, rfl⟩
      rw [Language.mem_mul]
      refine ⟨a, rfl, (List.replicate n b).flatten, ?_, rfl⟩
      rw [Language.mem_kstar]
      exact ⟨List.replicate n b, rfl, fun y hy => (List.eq_of_mem_replicate hy) ▸ rfl⟩
    have hbpos : 0 < b.length := List.length_pos_iff.mpr hb
    have hinj : Function.Injective fun n => a ++ (List.replicate n b).flatten ++ c := by
      intro m n h
      have hl := congrArg List.length h
      simp only [List.length_append, List.length_flatten, List.map_replicate,
        List.sum_replicate, nsmul_eq_mul, Nat.cast_id] at hl
      have : m * b.length = n * b.length := by omega
      exact Nat.eq_of_mul_eq_mul_right hbpos this
    exact Set.infinite_of_injective_forall_mem hinj hmem

end GenLimit.Support.FiniteDFAs
