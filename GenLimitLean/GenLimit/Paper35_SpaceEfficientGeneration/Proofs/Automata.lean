import GenLimit.Paper35_SpaceEfficientGeneration.Examples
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

/-- A6. An automaton is determined by its transition, start and accepting
set. -/
theorem dfa_triple_injective {Q : Type v} :
    Function.Injective (fun M : DFA σ Q => (M.step, M.start, M.accept)) := by
  intro M M' h
  cases M
  cases M'
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  subst h1 h2 h3
  rfl

/-- A6. The automata on `Fin s` form a finite type. -/
instance finite_dfa_fin [Finite σ] (s : ℕ) : Finite (DFA σ (Fin s)) := by
  classical
  haveI := Fintype.ofFinite σ
  exact Finite.of_injective _ (dfa_triple_injective (σ := σ) (Q := Fin s))

/-- A6. There are `s^{ks} · s · 2^s` automata on `Fin s`. -/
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

/-- A7. There are `k^i` strings of length `i`. -/
theorem encard_length_eq [Fintype σ] (i : ℕ) :
    {x : List σ | x.length = i}.encard = ((Fintype.card σ ^ i : ℕ) : ℕ∞) := by
  have h : ({x : List σ | x.length = i} : Set (List σ)).encard =
      ENat.card (List.Vector σ i) := rfl
  rw [h, ENat.card_eq_coe_fintype_card, card_vector]

/-- A8. The number of strings of length at most `n` is `1 + k + ⋯ + kⁿ`. -/
theorem encard_shortStrings [Fintype σ] (n : ℕ) :
    (shortStrings σ n).encard =
      ((∑ i ∈ Finset.range (n + 1), Fintype.card σ ^ i : ℕ) : ℕ∞) := by
  induction n with
  | zero =>
    have h : shortStrings σ 0 = {x : List σ | x.length = 0} := by
      ext x; simp [shortStrings]
    rw [h, encard_length_eq]
    simp
  | succ n ih =>
    have hsplit : shortStrings σ (n + 1) = shortStrings σ n ∪ {x : List σ | x.length = n + 1} := by
      ext x; simp only [shortStrings, Set.mem_setOf_eq, Set.mem_union]; omega
    have hdisj : Disjoint (shortStrings σ n) {x : List σ | x.length = n + 1} := by
      rw [Set.disjoint_left]
      intro x hx hx'
      simp only [shortStrings, Set.mem_setOf_eq] at hx hx'
      omega
    rw [hsplit, Set.encard_union_eq hdisj, ih, encard_length_eq, ← Nat.cast_add,
      ← Finset.sum_range_succ]

/-- A12. Finitely many strings have length at most `n`. -/
theorem shortStrings_finite [Finite σ] (n : ℕ) : (shortStrings σ n).Finite := by
  letI := Fintype.ofFinite σ
  exact Set.finite_of_encard_eq_coe (encard_shortStrings σ n)

/-- A9. For `k ≥ 2`, `1 + k + ⋯ + kⁿ ≤ 2 kⁿ`. -/
theorem geom_sum_le_two_mul {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), k ^ i ≤ 2 * k ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h2 : 2 * k ^ n ≤ k ^ (n + 1) := by
      rw [pow_succ]; nlinarith [Nat.zero_le (k ^ n)]
    omega

/-- A9'. `1 + k + ⋯ + kⁿ ≤ (k + 1)ⁿ`. -/
theorem geom_sum_le_succ_pow (k n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), k ^ i ≤ (k + 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hk : k ^ (n + 1) ≤ k * (k + 1) ^ n := by
      rw [pow_succ, mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ k) n)
    have he : (k + 1) ^ (n + 1) = k * (k + 1) ^ n + (k + 1) ^ n := by ring
    omega

end Counting

section Pumping

variable {σ : Type u}

/-- A10. p. 9: a DFA language over a finite alphabet is infinite iff it
contains a string at least as long as the number of states. -/
theorem dfa_language_infinite_iff [Finite σ] {Q : Type v} [Fintype Q] (M : DFA σ Q) :
    (langOf M).Infinite ↔ ∃ x ∈ langOf M, Fintype.card Q ≤ x.length := by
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
    have hmem : ∀ n, a ++ (List.replicate n b).flatten ++ c ∈ langOf M := by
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

end Pumping

end GenLimit.SpaceEfficientGeneration.Proofs
