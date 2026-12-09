import GenLimit.Paper35_SpaceEfficientGeneration.Proofs.Lemma9
import GenLimit.Paper35_SpaceEfficientGeneration.Proofs.Orders

/-!
# P35 proofs: the upper bounds (Theorems 3 and 10, exponential-space and unary
identification, the full-breadth variant)

Blueprint ids `U1`–`U16`. All learners run the traversal of Section 3 on a
`≺₂`-sorted list of all automata on `Fin s` (Proposition 8); by Lemma 9 the
limit automaton agrees with the target on every string of length at least
`2s - 1`. The outputs differ:
* Theorem 10: `A_f ∩ {|w| ≥ 2s - 1}`;
* the full-breadth variant: `A_f ∪ {|w| ≤ 2s - 2}`;
* identification: `(A_f ∩ {|w| ≥ 2s - 1}) ∪ S`, where `S` is the buffer of
  the short strings seen so far (kept in memory next to the current string,
  truncated at length `2s - 2`).
-/

namespace GenLimit.SpaceEfficientGeneration.Proofs

open GenLimit.SpaceEfficientGeneration GenLimit.BoundedMemory
open scoped symmDiff

universe u v w

section Traversal

variable {σ : Type u} {N : ℕ}

/-- U1. The traversal's memory is P31's run plus the start state (moved here
from `Bridges`). -/
theorem traversalLearner_memoryAt (dfas out : Fin (N + 1) → FinDFA σ)
    (stream : ℕ → List σ) (t : ℕ) :
    (traversalLearner dfas out).memoryAt stream t =
      ⟨incrementalRun (orderedIncrementalLearner fun i => (dfas i).lang) 0 stream t,
        (dfas (incrementalRun (orderedIncrementalLearner fun i => (dfas i).lang) 0
          stream t)).dfa.start⟩ := by
  have hfold : ∀ (i : Fin (N + 1)) (q : Fin (dfas i).size) (x : List σ),
      x.foldl (traversalLearner dfas out).readSymbol ⟨i, q⟩ = ⟨i, (dfas i).dfa.evalFrom q x⟩ := by
    intro i q x
    induction x generalizing q with
    | nil => rfl
    | cons a x ih => exact ih _
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [StreamingLearner.memoryAt, ih]
    simp only [StreamingLearner.readString, hfold]
    rfl

/-- `⟨s, M⟩` as a `FinDFA`. -/
def toFin {s : ℕ} (M : DFA σ (Fin s)) : FinDFA σ :=
  ⟨s, M⟩

/-- U2. A `≺₂`-sorted surjective enumeration of all automata on `Fin s`. -/
theorem exists_sorted_enumeration [Finite σ] (s : ℕ) (hs : 1 ≤ s) :
    ∃ (N : ℕ) (dfas : Fin (N + 1) → DFA σ (Fin s)),
      N + 1 = Nat.card (DFA σ (Fin s)) ∧ Function.Surjective dfas ∧
        IsTopologicallySorted Prec2 (fun i => langOf (dfas i)) := by
  classical
  haveI : IsStrictOrder (Set (List σ)) Prec2 := prec2_isStrictOrder (List σ)
  haveI : Nonempty (DFA σ (Fin s)) := ⟨⟨fun q _ => q, ⟨0, hs⟩, ∅⟩⟩
  have hpos : 0 < Nat.card (DFA σ (Fin s)) := Nat.card_pos
  obtain ⟨N, hN⟩ : ∃ N, Nat.card (DFA σ (Fin s)) = N + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  let eq : DFA σ (Fin s) ≃ Fin (N + 1) := (Finite.equivFin _).trans (finCongr hN)
  let raw : Fin (N + 1) → DFA σ (Fin s) := eq.symm
  obtain ⟨e, he⟩ := exists_topological_relabeling Prec2 (fun i => langOf (raw i))
  exact ⟨N, raw ∘ e, hN.symm, eq.symm.surjective.comp e.surjective, he⟩

/-- U3. The traversal converges to an automaton that agrees with the target on
all strings of length at least `2s - 1` (Proposition 8 and Lemma 9). -/
theorem traversal_converges {s : ℕ} (dfas : Fin (N + 1) → DFA σ (Fin s))
    (hsurj : Function.Surjective dfas)
    (hsort : IsTopologicallySorted Prec2 (fun i => langOf (dfas i)))
    (out : Fin (N + 1) → FinDFA σ) {K : Set (List σ)} (hK : K ∈ dfaClass σ s)
    {stream : ℕ → List σ} (hP : Generic.Presents stream K) :
    ∃ T f, ∀ t, T ≤ t →
      ((traversalLearner (fun i => toFin (dfas i)) out).memoryAt stream t).1 = f ∧
        ∀ x : List σ, 2 * s - 1 ≤ x.length → (x ∈ langOf (dfas f) ↔ x ∈ K) := by
  classical
  obtain ⟨M, -, hM⟩ := exists_dfa_fin_start_zero hK
  obtain ⟨target, htarget⟩ := hsurj M
  have hKeq : langOf (dfas target) = K := by rw [htarget, hM]
  have hP' : Generic.Presents stream ((fun i => langOf (dfas i)) target) := by
    show Generic.Presents stream (langOf (dfas target))
    rw [hKeq]
    exact hP
  obtain ⟨⟨T, f, hTf⟩, -⟩ := proposition_8 (fun i => langOf (dfas i)) hsort target stream hP'
  refine ⟨T, f, fun t ht => ⟨?_, ?_⟩⟩
  · rw [traversalLearner_memoryAt]
    exact (hTf t ht).1
  · intro x hx
    have hfin := (hTf T le_rfl).2
    have h9 := lemma_9 (dfas f) (dfas target) (s := s) (by simp) (by simp) hfin x hx
    rw [Set.mem_symmDiff, hKeq] at h9
    tauto

end Traversal

section Pair

variable {σ : Type u} {M₁ : Type v} {M₂ : Type w}

/-- U4. Two learners run side by side; the output may use both memories. -/
def pairLearner (A : StreamingLearner σ M₁) (B : StreamingLearner σ M₂)
    (h : M₁ × M₂ → FinDFA σ) : StreamingLearner σ (M₁ × M₂) where
  init := (A.init, B.init)
  readSymbol m a := (A.readSymbol m.1 a, B.readSymbol m.2 a)
  endOfString m := (A.endOfString m.1, B.endOfString m.2)
  hypothesis := h

theorem pairLearner_memoryAt (A : StreamingLearner σ M₁) (B : StreamingLearner σ M₂)
    (h : M₁ × M₂ → FinDFA σ) (stream : ℕ → List σ) (t : ℕ) :
    (pairLearner A B h).memoryAt stream t = (A.memoryAt stream t, B.memoryAt stream t) := by
  have hfold : ∀ (m : M₁ × M₂) (x : List σ), x.foldl (pairLearner A B h).readSymbol m =
      (x.foldl A.readSymbol m.1, x.foldl B.readSymbol m.2) := by
    intro m x
    induction x generalizing m with
    | nil => rfl
    | cons a x ih => exact ih _
  induction t with
  | zero => rfl
  | succ t ih =>
    show (pairLearner A B h).endOfString ((stream t).foldl (pairLearner A B h).readSymbol
      ((pairLearner A B h).memoryAt stream t)) = _
    rw [ih, hfold]
    rfl

end Pair

section Buffer

variable {σ : Type u}

/-- Strings of length at most `n`, as a type. -/
abbrev Short (σ : Type u) (n : ℕ) := {x : List σ // x.length ≤ n}

instance [Finite σ] (n : ℕ) : Finite (Short σ n) :=
  (shortStrings_finite σ n).to_subtype

/-- Extend the current string by one symbol, or give up once it is longer
than `n`. -/
def extendShort {n : ℕ} : Option (Short σ n) → σ → Option (Short σ n)
  | some x, a => if h : x.1.length + 1 ≤ n then some ⟨x.1 ++ [a], by simpa using h⟩ else none
  | none, _ => none

/-- U5. The fold of `extendShort` keeps the string while it is short. -/
theorem foldl_extendShort {n : ℕ} (x : Short σ n) (w : List σ) :
    w.foldl extendShort (some x) =
      if h : x.1.length + w.length ≤ n then some ⟨x.1 ++ w, by simpa using h⟩ else none := by
  have hnone : ∀ w : List σ, w.foldl (extendShort (n := n)) none = none := by
    intro w
    induction w with
    | nil => rfl
    | cons _ _ ih => exact ih
  induction w generalizing x with
  | nil =>
    have hx := x.2
    rw [dif_pos (by simpa using hx)]
    simp
  | cons a w ih =>
    show w.foldl extendShort (extendShort (some x) a) = _
    by_cases h : x.1.length + 1 ≤ n
    · have he : extendShort (some x) a = some ⟨x.1 ++ [a], by simpa using h⟩ := by
        simp [extendShort, h]
      rw [he, ih]
      by_cases hc : x.1.length + (w.length + 1) ≤ n
      · rw [dif_pos (by simp; omega), dif_pos (by simp; omega)]
        simp
      · rw [dif_neg (by simp; omega), dif_neg (by simp; omega)]
    · have he : extendShort (some x) a = none := by simp [extendShort, h]
      rw [he, hnone, dif_neg (by simp; omega)]

/-- The empty string as a short string. -/
def shortNil (n : ℕ) : Short σ n := ⟨[], Nat.zero_le _⟩

/-- U6. The buffer learner: the set of short strings seen so far and the
current string while it is short. Its own output is irrelevant. -/
def bufferLearner (n : ℕ) (H : FinDFA σ) :
    StreamingLearner σ (Set (Short σ n) × Option (Short σ n)) where
  init := (∅, some (shortNil n))
  readSymbol m a := (m.1, extendShort m.2 a)
  endOfString m :=
    (match m.2 with
      | some x => insert x m.1
      | none => m.1, some (shortNil n))
  hypothesis _ := H

theorem bufferLearner_memoryAt (n : ℕ) (H : FinDFA σ) (stream : ℕ → List σ) (t : ℕ) :
    (bufferLearner n H).memoryAt stream t =
      ({x | ∃ j < t, stream j = x.1}, some (shortNil n)) := by
  have hfold : ∀ (S : Set (Short σ n)) (o : Option (Short σ n)) (x : List σ),
      x.foldl (bufferLearner n H).readSymbol (S, o) = (S, x.foldl extendShort o) := by
    intro S o x
    induction x generalizing o with
    | nil => rfl
    | cons a x ih => exact ih _
  induction t with
  | zero =>
    show ((∅ : Set (Short σ n)), some (shortNil n)) = _
    congr 1
    ext x
    simp
  | succ t ih =>
    show (bufferLearner n H).endOfString ((stream t).foldl (bufferLearner n H).readSymbol
      ((bufferLearner n H).memoryAt stream t)) = _
    rw [ih, hfold, foldl_extendShort]
    by_cases h : (shortNil (σ := σ) n).1.length + (stream t).length ≤ n
    · rw [dif_pos h]
      show (insert _ _, some (shortNil n)) = _
      congr 1
      ext x
      simp only [Set.mem_insert_iff, Set.mem_setOf_eq, Subtype.ext_iff, shortNil, List.nil_append]
      constructor
      · rintro (hx | ⟨j, hj, hjx⟩)
        · exact ⟨t, Nat.lt_succ_self t, hx.symm⟩
        · exact ⟨j, by omega, hjx⟩
      · rintro ⟨j, hj, hjx⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
        · exact Or.inr ⟨j, hj', hjx⟩
        · exact Or.inl hjx.symm
    · rw [dif_neg h]
      show (_, some (shortNil n)) = _
      congr 1
      ext x
      simp only [Set.mem_setOf_eq]
      constructor
      · rintro ⟨j, hj, hjx⟩
        exact ⟨j, by omega, hjx⟩
      · rintro ⟨j, hj, hjx⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
        · exact ⟨j, hj', hjx⟩
        · exfalso
          apply h
          simp only [shortNil, List.length_nil, zero_add]
          rw [hjx]
          exact x.2

/-- U7. The automaton for a finite set of short strings. -/
def shortSetDFA (n : ℕ) (S : Set (Short σ n)) : DFA σ (Option (Short σ n)) where
  step := extendShort
  start := some (shortNil n)
  accept := {q | ∃ x ∈ S, q = some x}

theorem langOf_shortSetDFA (n : ℕ) (S : Set (Short σ n)) :
    langOf (shortSetDFA n S) = Subtype.val '' S := by
  ext w
  change w.foldl extendShort (some (shortNil n)) ∈ {q | ∃ x ∈ S, q = some x} ↔ _
  rw [foldl_extendShort]
  simp only [shortNil, List.nil_append, List.length_nil, zero_add, Set.mem_setOf_eq,
    Set.mem_image]
  by_cases h : w.length ≤ n
  · rw [dif_pos h]
    constructor
    · rintro ⟨x, hx, hxe⟩
      refine ⟨x, hx, ?_⟩
      have := Option.some.inj hxe
      rw [← this]
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
  · rw [dif_neg h]
    constructor
    · rintro ⟨x, -, hxe⟩
      exact absurd hxe (by simp)
    · rintro ⟨x, -, rfl⟩
      exact absurd x.2 h

end Buffer

section Learners

variable (σ : Type u) [Fintype σ] [DecidableEq σ]

omit [DecidableEq σ] in
/-- U8. The traversal with output `A_i ⊗ B` (rule `rule`), packaged: one
learner per sorted enumeration, with the convergence guarantee in terms of
`rule`. -/
theorem exists_traversal_learner (s : ℕ) (hs : 1 ≤ s) (rule : Prop → Prop → Prop) :
    ∃ (Mem : Type) (_ : Fintype Mem) (A : StreamingLearner σ Mem),
      Fintype.card Mem ≤ Nat.card (DFA σ (Fin s)) * s ∧
        (∀ m, (A.hypothesis m).size = 2 * s ^ 2) ∧
        ∀ K ∈ dfaClass σ s, ∀ stream : ℕ → List σ, Generic.Presents stream K →
          ∃ (T : ℕ) (L : Set (List σ)),
            (∀ x : List σ, 2 * s - 1 ≤ x.length → (x ∈ L ↔ x ∈ K)) ∧
              ∀ t, T ≤ t → A.hypLang stream t = {x | rule (x ∈ L) (2 * s - 1 ≤ x.length)} := by
  classical
  obtain ⟨N, dfas, hN, hsurj, hsort⟩ := exists_sorted_enumeration (σ := σ) s hs
  let out : Fin (N + 1) → FinDFA σ := fun i =>
    finProd (toFin (dfas i)) (lengthAtLeastDFA σ (2 * s - 1)) rule
  refine ⟨Σ i : Fin (N + 1), Fin (toFin (dfas i)).size, inferInstance,
    traversalLearner (fun i => toFin (dfas i)) out, ?_, ?_, ?_⟩
  · rw [Fintype.card_sigma]
    simp only [toFin, Fintype.card_fin, Finset.sum_const, Finset.card_univ]
    rw [hN]
    simp
  · intro m
    show s * (2 * s - 1 + 1) = 2 * s ^ 2
    have : 2 * s - 1 + 1 = 2 * s := by omega
    rw [this]
    ring
  · intro K hK stream hP
    obtain ⟨T, f, hTf⟩ := traversal_converges dfas hsurj hsort out hK hP
    refine ⟨T, langOf (dfas f), (hTf T le_rfl).2, fun t ht => ?_⟩
    have hmem := (hTf t ht).1
    show (out ((traversalLearner (fun i => toFin (dfas i)) out).memoryAt stream t).1).lang = _
    rw [hmem, finProd_lang, lengthAtLeastDFA_lang]
    rfl

/-- U9. Theorem 10 learner, with its memory count. -/
theorem theorem10_core (s : ℕ) (hs : 1 ≤ s) :
    ∃ (Mem : Type) (_ : Fintype Mem) (A : StreamingLearner σ Mem),
      Fintype.card Mem ≤ Nat.card (DFA σ (Fin s)) * s ∧
        (∀ m, (A.hypothesis m).size ≤ 2 * s ^ 2) ∧
          A.GeneratesOmittingOnlyShort (dfaClass σ s) (2 * s - 2) := by
  obtain ⟨Mem, inst, A, hcard, hsize, hconv⟩ :=
    exists_traversal_learner σ s hs (fun a b => a ∧ b)
  refine ⟨Mem, inst, A, hcard, fun m => (hsize m).le, ?_⟩
  intro K hK stream hP
  obtain ⟨T, L, hL, hT⟩ := hconv K hK stream hP
  refine ⟨T, fun t ht => ?_⟩
  rw [hT t ht]
  constructor
  · rintro x ⟨hxL, hlong⟩
    exact (hL x hlong).mp hxL
  · rintro x ⟨hxK, hxnot⟩
    simp only [shortStrings, Set.mem_setOf_eq]
    by_contra hlen
    push_neg at hlen
    exact hxnot ⟨(hL x (by omega)).mpr hxK, by omega⟩

/-- U10. The full-breadth learner, with its memory count. -/
theorem fullBreadth_core (s : ℕ) (hs : 1 ≤ s) :
    ∃ (Mem : Type) (_ : Fintype Mem) (A : StreamingLearner σ Mem),
      Fintype.card Mem ≤ Nat.card (DFA σ (Fin s)) * s ∧
        A.CoversWithShortHallucinations (dfaClass σ s) (2 * s - 2) := by
  obtain ⟨Mem, inst, A, hcard, -, hconv⟩ :=
    exists_traversal_learner σ s hs (fun a b => a ∨ ¬ b)
  refine ⟨Mem, inst, A, hcard, ?_⟩
  intro K hK stream hP
  obtain ⟨T, L, hL, hT⟩ := hconv K hK stream hP
  refine ⟨T, fun t ht => ?_⟩
  rw [hT t ht]
  constructor
  · intro x hxK
    by_cases hlong : 2 * s - 1 ≤ x.length
    · exact Or.inl ((hL x hlong).mpr hxK)
    · exact Or.inr hlong
  · rintro x ⟨hx, hxK⟩
    simp only [shortStrings, Set.mem_setOf_eq]
    rcases hx with hxL | hshort
    · by_contra hlen
      push_neg at hlen
      exact hxK ((hL x (by omega)).mp hxL)
    · omega

/-- U11. The identifier (traversal plus short-string buffer), with its memory
count. -/
theorem identification_core (s : ℕ) (hs : 1 ≤ s) :
    ∃ (Mem : Type) (_ : Fintype Mem) (A : StreamingLearner σ Mem),
      Fintype.card Mem ≤ Nat.card (DFA σ (Fin s)) * s *
          (2 ^ (∑ i ∈ Finset.range (2 * s - 1), Fintype.card σ ^ i) *
            ((∑ i ∈ Finset.range (2 * s - 1), Fintype.card σ ^ i) + 1)) ∧
        A.IdentifiesInLimit (dfaClass σ s) := by
  sorry

end Learners

section Arithmetic

/-- U12. Bit count of the traversal: `(N + 1) s ≤ 2^{4 (s(k+1))^4}`. -/
theorem traversal_bits (k s : ℕ) :
    s ^ (k * s) * s * 2 ^ s * s ≤ 2 ^ (4 * (s * (k + 1)) ^ 4) := by
  sorry

/-- U13. Bit count of the identifier: at most `2^{(k+1)^{8s}}` states. -/
theorem identification_bits (k s : ℕ) (hk : 1 ≤ k) (hs : 1 ≤ s) :
    s ^ (k * s) * s * 2 ^ s * s *
        (2 ^ (∑ i ∈ Finset.range (2 * s - 1), k ^ i) *
          ((∑ i ∈ Finset.range (2 * s - 1), k ^ i) + 1)) ≤ 2 ^ ((k + 1) ^ (8 * s)) := by
  sorry

/-- U14. Bit count of the unary identifier: at most `2^{7 s^7}` states. -/
theorem unary_bits (s : ℕ) (hs : 1 ≤ s) :
    s ^ (1 * s) * s * 2 ^ s * s *
        (2 ^ (∑ i ∈ Finset.range (2 * s - 1), 1 ^ i) *
          ((∑ i ∈ Finset.range (2 * s - 1), 1 ^ i) + 1)) ≤ 2 ^ (7 * s ^ 7) := by
  sorry

end Arithmetic

section Monotone

variable {σ : Type u} {Mem : Type v}

/-- U15. A larger gap bound is weaker. -/
theorem generatesWithGap_mono (A : StreamingLearner σ Mem) {C : Set (Set (List σ))}
    {Δ Δ' : ℕ} (h : A.GeneratesWithGap C Δ) (hΔ : Δ ≤ Δ') : A.GeneratesWithGap C Δ' := by
  intro K hK stream hP
  obtain ⟨T, hT⟩ := h K hK stream hP
  exact ⟨T, fun t ht => ⟨(hT t ht).1, (hT t ht).2.trans (by exact_mod_cast hΔ)⟩⟩

/-- U16. Omitting only short strings bounds the gap by `1 + k + ⋯ + kⁿ`. -/
theorem generatesWithGap_of_omittingOnlyShort [Fintype σ] (A : StreamingLearner σ Mem)
    {C : Set (Set (List σ))} {n : ℕ} (h : A.GeneratesOmittingOnlyShort C n) :
    A.GeneratesWithGap C (∑ i ∈ Finset.range (n + 1), Fintype.card σ ^ i) := by
  intro K hK stream hP
  obtain ⟨T, hT⟩ := h K hK stream hP
  exact ⟨T, fun t ht => ⟨(hT t ht).1,
    (Set.encard_le_encard (hT t ht).2).trans (encard_shortStrings σ n).le⟩⟩

end Monotone

end GenLimit.SpaceEfficientGeneration.Proofs
