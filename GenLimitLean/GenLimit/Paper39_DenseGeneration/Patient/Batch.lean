import GenLimit.Paper39_DenseGeneration.Patient.Main

/-!
# The q-output patient-scope machine (Remark 3.16)

The focus schedule is exactly the patient-scope schedule: its transitions
depend only on observations, focus, scope, age, and the focus-change count.
The q-output machine selects the q least available values of that focus,
excluding all earlier batch outputs. Its accumulated output set contains the
single-output machine's accumulated output set after every round. This
domination permits reuse of the already proved switch-loss charging bound.
-/

namespace GenLimit.PatientMachine.Batch

/-- Sequentially fill a batch with least available elements. -/
noncomputable def fill (O : OracleFamily) (stream : ℕ → ℕ) (t focus : ℕ)
    (used : Finset ℕ) : ℕ → Finset ℕ
  | 0 => used
  | j + 1 => insert (leastAvailable O.language O.infinite' stream t
      (fill O stream t focus used j) focus) (fill O stream t focus used j)

theorem fill_mono (O : OracleFamily) (stream : ℕ → ℕ) (t f : ℕ) (used : Finset ℕ) :
    Monotone (fill O stream t f used) := by
  apply monotone_nat_of_le_succ
  intro j
  exact Finset.subset_insert _ _

theorem subset_fill (O : OracleFamily) (stream : ℕ → ℕ) (t f : ℕ) (used : Finset ℕ)
    (j : ℕ) : used ⊆ fill O stream t f used j := fill_mono O stream t f used (Nat.zero_le j)

theorem mem_fill_succ (O : OracleFamily) (stream : ℕ → ℕ) (t f : ℕ)
    (used : Finset ℕ) (j : ℕ) :
    leastAvailable O.language O.infinite' stream t (fill O stream t f used j) f ∈
      fill O stream t f used (j + 1) := Finset.mem_insert_self _ _

theorem mem_fill_iff (O : OracleFamily) (stream : ℕ → ℕ) (t f : ℕ)
    (initial : Finset ℕ) (j x : ℕ) :
    x ∈ fill O stream t f initial j ↔ x ∈ initial ∨ ∃ k < j,
      leastAvailable O.language O.infinite' stream t (fill O stream t f initial k) f = x := by
  classical
  induction j with
  | zero => simp [fill]
  | succ j ih =>
    simp only [fill, Finset.mem_insert, ih]
    constructor
    · rintro (heq | hx | ⟨k, hk, heq⟩)
      · exact Or.inr ⟨j, Nat.lt_succ_self j, heq.symm⟩
      · exact Or.inl hx
      · exact Or.inr ⟨k, by omega, heq⟩
    · rintro (hx | ⟨k, hk, heq⟩)
      · exact Or.inr (Or.inl hx)
      · by_cases hkj : k < j
        · exact Or.inr (Or.inr ⟨k, hkj, heq⟩)
        · have : k = j := by omega
          subst k
          exact Or.inl heq.symm

/-- Accumulated q-output announcements before macro round `t`. -/
noncomputable def used (O : OracleFamily) (stream : ℕ → ℕ) (q : ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | t + 1 => fill O stream (t + 1) (run O stream (t + 1)).focus (used O stream q t) q

/-- Output number `j` in macro round `t`; clients restrict to `j < q`. -/
noncomputable def output (O : OracleFamily) (stream : ℕ → ℕ) (q t j : ℕ) : ℕ :=
  leastAvailable O.language O.infinite' stream (t + 1)
    (fill O stream (t + 1) (run O stream (t + 1)).focus (used O stream q t) j)
    (run O stream (t + 1)).focus

theorem used_mono (O : OracleFamily) (stream : ℕ → ℕ) (q : ℕ) :
    Monotone (used O stream q) := by
  apply monotone_nat_of_le_succ
  intro t
  exact subset_fill O stream _ _ _ q

theorem mem_used_iff (O : OracleFamily) (stream : ℕ → ℕ) (q t x : ℕ) :
    x ∈ used O stream q t ↔ ∃ s < t, ∃ j < q, output O stream q s j = x := by
  induction t with
  | zero => simp [used]
  | succ t ih =>
    rw [used, mem_fill_iff, ih]
    constructor
    · rintro (⟨s, hs, j, hj, heq⟩ | ⟨j, hj, heq⟩)
      · exact ⟨s, by omega, j, hj, heq⟩
      · exact ⟨t, Nat.lt_succ_self t, j, hj, heq⟩
    · rintro ⟨s, hs, j, hj, heq⟩
      by_cases hst : s < t
      · exact Or.inl ⟨s, hst, j, hj, heq⟩
      · have : s = t := by omega
        subst s
        exact Or.inr ⟨j, hj, heq⟩

theorem output_available (O : OracleFamily) (stream : ℕ → ℕ) (q t j : ℕ) :
    Available O.language stream (t + 1)
      (fill O stream (t + 1) (run O stream (t + 1)).focus (used O stream q t) j)
      (run O stream (t + 1)).focus (output O stream q t j) :=
  leastAvailable_spec O.language O.infinite' stream (t + 1) _ _

theorem output_mem_used {O : OracleFamily} {stream : ℕ → ℕ} {q t j u : ℕ}
    (hj : j < q) (htu : t < u) : output O stream q t j ∈ used O stream q u := by
  apply used_mono O stream q (Nat.succ_le_of_lt htu)
  exact fill_mono O stream _ _ _ (Nat.succ_le_of_lt hj)
    (mem_fill_succ O stream _ _ _ j)

theorem output_not_mem_used (O : OracleFamily) (stream : ℕ → ℕ) (q t j : ℕ) :
    output O stream q t j ∉ used O stream q t := by
  exact fun hx => (output_available O stream q t j).2.2
    (subset_fill O stream _ _ _ j hx)

theorem output_injective (O : OracleFamily) (stream : ℕ → ℕ) (q : ℕ) :
    Set.InjOn (fun p : ℕ × ℕ => output O stream q p.1 p.2) {p | p.2 < q} := by
  intro a ha b hb hab
  change output O stream q a.1 a.2 = output O stream q b.1 b.2 at hab
  have hat : a.2 < q := ha
  have hbt : b.2 < q := hb
  have htime : a.1 = b.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact output_not_mem_used O stream q b.1 b.2
        (hab ▸ output_mem_used hat hlt)
    · exact output_not_mem_used O stream q a.1 a.2
        (hab.symm ▸ output_mem_used hbt hgt)
  have hindex : a.2 = b.2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · apply (output_available O stream q b.1 b.2).2.2
      rw [← hab, htime]
      exact fill_mono O stream _ _ _ (Nat.succ_le_of_lt hlt)
        (mem_fill_succ O stream _ _ _ a.2)
    · apply (output_available O stream q a.1 a.2).2.2
      rw [hab, ← htime]
      exact fill_mono O stream _ _ _ (Nat.succ_le_of_lt hgt)
        (mem_fill_succ O stream _ _ _ b.2)
  exact Prod.ext htime hindex

/-- The single-output machine's earlier announcements are already in the
q-output history. The focus schedule is shared, and `q` is positive. -/
theorem single_used_subset (O : OracleFamily) (stream : ℕ → ℕ) {q : ℕ} (hq : 0 < q) :
    ∀ t, (run O stream t).used ⊆ used O stream q t := by
  intro t
  induction t with
  | zero => simp [run, initialState, used]
  | succ t ih =>
    have hsingle : PatientMachine.output O stream t ∈ used O stream q (t + 1) := by
      by_cases hx : PatientMachine.output O stream t ∈ used O stream q t
      · exact used_mono O stream q (Nat.le_succ t) hx
      · have hsingleAv := output_available_post_focus O stream t
        have hbatchAv := output_available O stream q t 0
        have hbatchLe : output O stream q t 0 ≤ PatientMachine.output O stream t :=
          leastAvailable_minimal O.language O.infinite' stream (t + 1) _ _ _
            ⟨hsingleAv.1, hsingleAv.2.1, hx⟩
        have hsingleLe : PatientMachine.output O stream t ≤ output O stream q t 0 :=
          output_minimal_post_focus O stream t _
            ⟨hbatchAv.1, hbatchAv.2.1, fun hm => hbatchAv.2.2 (ih hm)⟩
        have heq := Nat.le_antisymm hsingleLe hbatchLe
        rw [heq]
        exact output_mem_used hq (Nat.lt_succ_self t)
    have hused : (run O stream (t + 1)).used =
        insert (PatientMachine.output O stream t) (run O stream t).used := by
      simp [run_used_eq_outputsBefore, outputsBefore]
    rw [hused]
    exact Finset.insert_subset hsingle (fun x hx => used_mono O stream q (Nat.le_succ t) (ih hx))

/-- Eventual validity and both kinds of novelty for all q outputs. -/
theorem validity (O : OracleFamily) {stream : ℕ → ℕ} {z : ℕ}
    (hP : Presents stream (O.language z)) (q : ℕ) :
    ∃ T, ∀ t, T ≤ t → ∀ j, j < q →
      output O stream q t j ∈ O.language z ∧
      (∀ s, s ≤ t → stream s ≠ output O stream q t j) ∧
      (∀ s k, s < t → k < q → output O stream q s k ≠ output O stream q t j) ∧
      (∀ k, k < j → output O stream q t k ≠ output O stream q t j) := by
  obtain ⟨Tc, hcrit⟩ := target_eventually_recursiveCritical hP
  obtain ⟨Ts, hscope⟩ := target_eventually_in_scope O stream hP
  refine ⟨max Tc Ts, fun t ht j hj => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact focus_subset_target (run_focus_isFocus O hP (t + 1))
      (hscope (t + 1) (by omega)) (hcrit (t + 1) (by omega))
      (output_available O stream q t j).1
  · intro s hs heq
    exact (output_available O stream q t j).2.1
      (heq ▸ value_mem_sample (Nat.lt_succ_of_le hs))
  · intro s k hst hk heq
    have := @output_injective O stream q (s, k) hk (t, j) hj heq
    have := congrArg Prod.fst this
    omega
  · intro k hkj heq
    have := @output_injective O stream q (t, k) (by omega : k < q) (t, j) hj heq
    have := congrArg Prod.snd this
    omega

end GenLimit.PatientMachine.Batch
