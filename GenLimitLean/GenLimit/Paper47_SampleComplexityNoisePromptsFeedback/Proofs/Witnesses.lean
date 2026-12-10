import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Proofs.Common
import GenLimit.Support.WordCounting

/-!
# Paper 47 proofs: the counting witnesses of Theorems 7 and 10

Blueprint ids W0–W3. The count of binary words with boundedly many letters
of each kind is `Support.boundedWords_card`.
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
  have : countAtMost true s ∩ countAtMost false s = ↑(Support.boundedWords (s - 1) (s - 1)) := by
    ext w
    simp only [Set.mem_inter_iff, countAtMost, Set.mem_setOf_eq, Finset.mem_coe,
      Support.mem_boundedWords]
  rw [this]
  exact Finset.finite_toSet _

/-- W3: it has `C(2s, s) - 1` words: `Σ_{i,j<s} C(i+j, i) = C(2s, s) - 1`. -/
theorem countAtMost_inter_ncard (s : ℕ) (hs : 1 ≤ s) :
    (countAtMost true s ∩ countAtMost false s).ncard = Nat.choose (2 * s) s - 1 := by
  have : countAtMost true s ∩ countAtMost false s = ↑(Support.boundedWords (s - 1) (s - 1)) := by
    ext w
    simp only [Set.mem_inter_iff, countAtMost, Set.mem_setOf_eq, Finset.mem_coe,
      Support.mem_boundedWords]
  rw [this, Set.ncard_coe_finset]
  have h := Support.boundedWords_card _ (s - 1) (s - 1) rfl
  have e1 : s - 1 + (s - 1) + 2 = 2 * s := by omega
  have e2 : s - 1 + 1 = s := by omega
  rw [e1, e2] at h
  omega

end GenLimit.SampleComplexityNPF.Proofs
