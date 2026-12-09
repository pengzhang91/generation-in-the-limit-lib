import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Proofs.Common

/-!
# Paper 47 proofs: the counting witnesses of Theorems 7 and 10

Blueprint ids W1–W3.
-/

namespace GenLimit.SampleComplexityNPF.Proofs

open GenLimit.Generic GenLimit.ComplexityBarriers GenLimit.SampleComplexityNPF
open scoped Classical

/-- W0: the states reached by the counting automaton. -/
theorem countNFA_evalFrom (b : Bool) (s : ℕ) (w : List Bool) :
    (countNFA b s).evalFrom (countNFA b s).start w = {q | q.val = w.count b} := by
  induction w using List.reverseRecOn with
  | nil =>
    ext q
    simp [countNFA, NFA.evalFrom_nil]
  | append_singleton w c ih =>
    ext r
    rw [NFA.evalFrom_append_singleton, NFA.mem_stepSet, ih]
    by_cases hc : c = b
    · subst hc
      simp only [countNFA, if_true, Set.mem_setOf_eq, List.count_append, List.count_singleton_self]
      constructor
      · rintro ⟨q, hq, hr⟩
        omega
      · intro hr
        exact ⟨⟨w.count c, by omega⟩, rfl, by simp only; omega⟩
    · have hcnt : List.count b [c] = 0 := by
        simp only [List.count_cons, List.count_nil, beq_iff_eq]
        simp [hc]
      simp only [countNFA, hc, if_false, Set.mem_singleton_iff, Set.mem_setOf_eq,
        List.count_append, hcnt, add_zero]
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact hq
      · intro hr
        exact ⟨r, hr, rfl⟩

/-- W0': Theorem 7's counting automaton is partially ordered (copy of the
`Probes` fact, which cannot be imported here). -/
theorem countNFA_isPartiallyOrdered' (b : Bool) (s : ℕ) :
    IsPartiallyOrdered (countNFA b s) := by
  have key : ∀ (q : Fin s) (w : List Bool), ∀ q' ∈ (countNFA b s).evalFrom {q} w,
      q.val ≤ q'.val := by
    intro q w
    induction w using List.reverseRecOn with
    | nil => intro q' hq'; simp at hq'; rw [hq']
    | append_singleton w c ih =>
      intro q' hq'
      rw [NFA.evalFrom_append_singleton, NFA.mem_stepSet] at hq'
      obtain ⟨r, hr, hstep⟩ := hq'
      have := ih r hr
      by_cases hc : c = b
      · simp only [countNFA, hc, if_true, Set.mem_setOf_eq] at hstep
        omega
      · simp only [countNFA, hc, if_false, Set.mem_singleton_iff] at hstep
        rw [hstep]
        exact this
  rintro q q' ⟨w, hw⟩ ⟨w', hw'⟩
  exact Fin.ext (le_antisymm (key q w q' hw) (key q' w' q hw'))

/-- W0'': Theorem 7's languages are infinite (copy of the `Probes` fact). -/
theorem countAtMost_infinite' (b : Bool) (s : ℕ) : (countAtMost b s).Infinite := by
  have hinj : Function.Injective fun n : ℕ => List.replicate n (!b) := by
    intro m n h
    simpa using congrArg List.length h
  refine Set.infinite_of_injective_forall_mem hinj fun n => ?_
  simp [countAtMost, List.count_replicate]

/-- W3 (helper): words with at most `a` letters `true` and at most `b`
letters `false`, built by the first letter. -/
def boundedWords (a b : ℕ) : Finset (List Bool) :=
  insert [] ((if 0 < a then (boundedWords (a - 1) b).map ⟨List.cons true, List.cons_injective⟩
      else ∅) ∪
    (if 0 < b then (boundedWords a (b - 1)).map ⟨List.cons false, List.cons_injective⟩
      else ∅))
termination_by a + b

theorem mem_boundedWords (w : List Bool) : ∀ a b,
    w ∈ boundedWords a b ↔ w.count true ≤ a ∧ w.count false ≤ b := by
  induction w with
  | nil => intro a b; rw [boundedWords]; simp
  | cons c w ih =>
    intro a b
    rw [boundedWords]
    cases c with
    | true =>
      by_cases ha : 0 < a
      · simp only [ha, if_true, Finset.mem_insert, Finset.mem_union, Finset.mem_map,
          Function.Embedding.coeFn_mk, reduceCtorEq, false_or]
        constructor
        · rintro (⟨v, hv, he⟩ | h)
          · obtain rfl := List.cons_injective he
            rw [ih] at hv
            simp only [List.count_cons_self]
            refine ⟨by omega, ?_⟩
            simpa using hv.2
          · split_ifs at h
            · obtain ⟨v, -, he⟩ := Finset.mem_map.mp h
              simp at he
            · simp at h
        · intro h
          left
          refine ⟨w, (ih _ _).mpr ⟨?_, ?_⟩, rfl⟩
          · simp only [List.count_cons_self] at h; omega
          · simpa using h.2
      · simp only [ha, if_false, Finset.mem_insert, Finset.mem_union, Finset.notMem_empty,
          reduceCtorEq, false_or]
        constructor
        · intro h
          split_ifs at h
          · obtain ⟨v, -, he⟩ := Finset.mem_map.mp h
            simp at he
          · simp at h
        · intro h
          simp only [List.count_cons_self] at h
          omega
    | false =>
      by_cases hb : 0 < b
      · simp only [hb, if_true, Finset.mem_insert, Finset.mem_union, Finset.mem_map,
          Function.Embedding.coeFn_mk, reduceCtorEq, false_or]
        constructor
        · rintro (h | ⟨v, hv, he⟩)
          · split_ifs at h
            · obtain ⟨v, -, he⟩ := Finset.mem_map.mp h
              simp at he
            · simp at h
          · obtain rfl := List.cons_injective he
            rw [ih] at hv
            simp only [List.count_cons_self]
            refine ⟨?_, by omega⟩
            simpa using hv.1
        · intro h
          right
          refine ⟨w, (ih _ _).mpr ⟨?_, ?_⟩, rfl⟩
          · simpa using h.1
          · simp only [List.count_cons_self] at h; omega
      · simp only [hb, if_false, Finset.mem_insert, Finset.mem_union, Finset.notMem_empty,
          reduceCtorEq, false_or, or_false]
        constructor
        · intro h
          split_ifs at h
          · obtain ⟨v, -, he⟩ := Finset.mem_map.mp h
            simp at he
          · simp at h
        · intro h
          simp only [List.count_cons_self] at h
          omega

theorem boundedWords_card : ∀ n a b, a + b = n →
    (boundedWords a b).card + 1 = Nat.choose (a + b + 2) (a + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b hab
    rw [boundedWords]
    have hnot : ([] : List Bool) ∉
        ((if 0 < a then (boundedWords (a - 1) b).map ⟨List.cons true, List.cons_injective⟩
            else ∅) ∪
          (if 0 < b then (boundedWords a (b - 1)).map ⟨List.cons false, List.cons_injective⟩
            else ∅)) := by
      intro h
      rw [Finset.mem_union] at h
      rcases h with h | h <;> split_ifs at h <;> simp at h
    have hdisj : Disjoint
        (if 0 < a then (boundedWords (a - 1) b).map ⟨List.cons true, List.cons_injective⟩
          else ∅)
        (if 0 < b then (boundedWords a (b - 1)).map ⟨List.cons false, List.cons_injective⟩
          else ∅) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      split_ifs at hx hy <;> simp at hx hy
      obtain ⟨v, -, rfl⟩ := hx
      obtain ⟨u, -, hu⟩ := hy
      simp at hu
    rw [Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint hdisj]
    rcases Nat.eq_zero_or_pos a with rfl | ha <;> rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp
    · simp only [lt_irrefl, if_false, hb, if_true, Finset.card_empty, Finset.card_map, zero_add]
      have := ih (0 + (b - 1)) (by omega) 0 (b - 1) rfl
      have e : 0 + (b - 1) + 2 = b + 1 := by omega
      rw [e] at this
      simp only [Nat.choose_one_right, zero_add] at this ⊢
      omega
    · simp only [lt_irrefl, if_false, ha, if_true, Finset.card_empty, Finset.card_map]
      have := ih (a - 1 + 0) (by omega) (a - 1) 0 rfl
      have e : a - 1 + 0 + 2 = a + 1 := by omega
      have e' : a - 1 + 1 = a := by omega
      rw [e, e', Nat.choose_succ_self_right] at this
      have g : Nat.choose (a + 0 + 2) (a + 1) = a + 2 := by
        rw [show a + 0 + 2 = (a + 1) + 1 by omega, Nat.choose_succ_self_right]
      rw [g]
      omega
    · simp only [ha, hb, if_true, Finset.card_map]
      have h1 := ih (a - 1 + b) (by omega) (a - 1) b rfl
      have h2 := ih (a + (b - 1)) (by omega) a (b - 1) rfl
      have e1 : a - 1 + b + 2 = a + b + 1 := by omega
      have e2 : a - 1 + 1 = a := by omega
      have e3 : a + (b - 1) + 2 = a + b + 1 := by omega
      rw [e1, e2] at h1
      rw [e3] at h2
      have hp : Nat.choose (a + b + 2) (a + 1) =
          Nat.choose (a + b + 1) a + Nat.choose (a + b + 1) (a + 1) := by
        rw [show a + b + 2 = (a + b + 1) + 1 by omega, Nat.choose_succ_succ]
      omega

/-- W1: the counting automaton recognizes `countAtMost b s` (for `s ≥ 1`). -/
theorem countNFA_accepts (b : Bool) (s : ℕ) (hs : 1 ≤ s) :
    (countNFA b s).accepts = countAtMost b s := by
  ext w
  rw [NFA.mem_accepts, countNFA_evalFrom]
  simp only [countAtMost, Set.mem_setOf_eq]
  constructor
  · rintro ⟨q, -, hq⟩
    have := q.isLt
    change w.count b ≤ s - 1
    omega
  · intro h
    change w.count b ≤ s - 1 at h
    exact ⟨⟨w.count b, by omega⟩, by simp [countNFA], rfl⟩

/-- W2: the intersection of the two counting languages is finite. -/
theorem countAtMost_inter_finite (s : ℕ) :
    (countAtMost true s ∩ countAtMost false s).Finite := by
  have : countAtMost true s ∩ countAtMost false s = ↑(boundedWords (s - 1) (s - 1)) := by
    ext w
    simp only [Set.mem_inter_iff, countAtMost, Set.mem_setOf_eq, Finset.mem_coe,
      mem_boundedWords]
  rw [this]
  exact Finset.finite_toSet _

/-- W3: it has `C(2s, s) - 1` words: `Σ_{i,j<s} C(i+j, i) = C(2s, s) - 1`. -/
theorem countAtMost_inter_ncard (s : ℕ) (hs : 1 ≤ s) :
    (countAtMost true s ∩ countAtMost false s).ncard = Nat.choose (2 * s) s - 1 := by
  have : countAtMost true s ∩ countAtMost false s = ↑(boundedWords (s - 1) (s - 1)) := by
    ext w
    simp only [Set.mem_inter_iff, countAtMost, Set.mem_setOf_eq, Finset.mem_coe,
      mem_boundedWords]
  rw [this, Set.ncard_coe_finset]
  have h := boundedWords_card _ (s - 1) (s - 1) rfl
  have e1 : s - 1 + (s - 1) + 2 = 2 * s := by omega
  have e2 : s - 1 + 1 = s := by omega
  rw [e1, e2] at h
  omega

end GenLimit.SampleComplexityNPF.Proofs
