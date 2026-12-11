import GenLimit.Paper39_DenseGeneration.PublicV1.Machine
import GenLimit.Core.PartialPresentation
import GenLimit.Support.TurnTaking.Announcements

/-!
# Public v1: Lemma 3.11 and Fact 3.12

Validity of the public-v1 patient-scope machine (KM criticality).  The proof
follows the source.  Once an index is critical at every late time, it cannot
leave the scope: in a stable round the scope does not shrink, and in a
backtracking round that index is an old critical index that is still critical,
so the highest such index is at least as large.  Before the index enters the
scope, consistency on the finite prefix of indices up to it has stabilized, so
the focus no longer changes and the scope grows after `2 ^ tau` rounds.

The argument only uses an index that is critical at all late times and a
presented set contained in it.  The same statement therefore gives Lemma 3.18
for the closure family in `PublicV1.Closure`.

Fact 3.12 holds at every positive round, without a validity hypothesis.
-/

namespace GenLimit.DenseGeneration.PublicV1

open GenLimit GenLimit.PatientMachine

/-- KM criticality of `n` depends only on the consistency of indices up to
`n`. -/
theorem critical_iff_of_consistent_iff
    {C : LanguageFamily} {stream : ℕ → ℕ} {t u n : ℕ}
    (h : ∀ i, i ≤ n → (Consistent C stream t i ↔ Consistent C stream u i)) :
    Critical C stream t n ↔ Critical C stream u n := by
  unfold Critical
  constructor
  · rintro ⟨hn, hsub⟩
    exact ⟨(h n le_rfl).1 hn, fun i hi hci => hsub i hi ((h i hi).2 hci)⟩
  · rintro ⟨hn, hsub⟩
    exact ⟨(h n le_rfl).2 hn, fun i hi hci => hsub i hi ((h i hi).1 hci)⟩

theorem critical_consistent {C : LanguageFamily} {stream : ℕ → ℕ} {t n : ℕ}
    (h : Critical C stream t n) : Consistent C stream t n := h.1

theorem backtrackDecision_scope_of_survivor
    {C : LanguageFamily} {stream : ℕ → ℕ} {t : ℕ} {old : State}
    (hcon : (consistentIndices C stream (t + 1) old.scope).Nonempty)
    (hsurv : (survivingIndices C stream t old.scope).Nonempty) :
    (backtrackDecision C stream t old).scope =
      highestSurvivor C stream t old.scope old.focus + 1 := by
  simp [backtrackDecision, hcon, hsurv]

/-- An index that is critical before and after the round and lies in the old
scope lies in the new scope. -/
theorem processRound_preserves_witness_in_scope
    {O : OracleFamily} {stream : ℕ → ℕ} {t w : ℕ} {old : State}
    (hw : w < old.scope)
    (hwold : Critical O.language stream t w)
    (hwnew : Critical O.language stream (t + 1) w) :
    w < (processRound O stream t old).scope := by
  show w < (decide O.language stream t old).scope
  by_cases hcon : Consistent O.language stream (t + 1) old.focus
  · rw [decide_of_consistent hcon]
    exact lt_of_lt_of_le hw (stableDecision_scope_ge _ _ _ _)
  · rw [decide_of_not_consistent hcon]
    have hscopeCon : (consistentIndices O.language stream (t + 1) old.scope).Nonempty :=
      ⟨w, mem_consistentIndices.mpr ⟨hw, critical_consistent hwnew⟩⟩
    have hsurv : (survivingIndices O.language stream t old.scope).Nonempty :=
      ⟨w, mem_survivingIndices.mpr ⟨hw, hwold, hwnew⟩⟩
    rw [backtrackDecision_scope_of_survivor hscopeCon hsurv]
    exact Nat.lt_succ_of_le
      ((highestSurvivor_spec (fallback := old.focus) hsurv).2.2.2 w hw hwold hwnew)

/-- An index that is critical at all late times never leaves the scope once
it is inside. -/
theorem witness_in_scope_persistent
    (O : OracleFamily) (stream : ℕ → ℕ) {w T t : ℕ}
    (hcrit : ∀ u, T ≤ u → Critical O.language stream u w)
    (hTt : T ≤ t) (hw : w < (run O stream t).scope) :
    ∀ u, t ≤ u → w < (run O stream u).scope := by
  intro u htu
  induction u, htu using Nat.le_induction with
  | base => exact hw
  | succ u htu ih =>
      rw [run_succ]
      exact processRound_preserves_witness_in_scope ih (hcrit u (le_trans hTt htu))
        (hcrit (u + 1) (le_trans hTt (Nat.le_succ_of_le htu)))

/-- If consistency does not change on the scope during a round, the highest
critical index of that scope does not change. -/
theorem highestCritical_eq_focus_of_stable
    {C : LanguageFamily} {stream : ℕ → ℕ} {t s f : ℕ}
    (hf : IsFocus C stream t s f)
    (hstable : ∀ i, i < s →
      (Consistent C stream t i ↔ Consistent C stream (t + 1) i)) :
    highestCritical C stream (t + 1) s f = f := by
  apply highestCritical_eq_of_isFocus
  have hcrit : ∀ j, j < s → (Critical C stream t j ↔ Critical C stream (t + 1) j) :=
    fun j hj => critical_iff_of_consistent_iff fun i hi => hstable i (lt_of_le_of_lt hi hj)
  exact ⟨hf.1, (hcrit f hf.1).1 hf.2.1, fun j hj hcj => hf.2.2 j hj ((hcrit j hj).2 hcj)⟩

/-- Once consistency has stabilized on the indices up to `w`, a scope that
does not yet contain `w` grows later. -/
theorem exists_later_scope_increase_below_witness
    (O : OracleFamily) (stream : ℕ → ℕ) {E : Language} {w T t : ℕ}
    (hP : Presents stream E)
    (hOn : OnModel O stream)
    (hstable : ∀ u, T ≤ u → ∀ i, i ≤ w →
      (Consistent O.language stream u i ↔ E ⊆ O.language i))
    (hTt : T ≤ t)
    (hscope : (run O stream t).scope ≤ w) :
    ∃ u, t < u ∧ (run O stream t).scope < (run O stream u).scope := by
  generalize hn : 2 ^ (run O stream t).tau - (run O stream t).age = n
  induction n using Nat.strong_induction_on generalizing t with
  | h n ih =>
      have hfocus := run_isFocus O hOn t
      have hfocusLe : (run O stream t).focus ≤ w :=
        le_trans (Nat.le_of_lt hfocus.1) hscope
      have hESub : E ⊆ O.language (run O stream t).focus :=
        (hstable t hTt _ hfocusLe).1 (critical_consistent hfocus.2.1)
      have hnextCon : Consistent O.language stream (t + 1) (run O stream t).focus :=
        consistent_of_presented_subset hP hESub
      have hdec := decide_of_consistent hnextCon
      by_cases hwait : 2 ^ (run O stream t).tau ≤ (run O stream t).age
      · refine ⟨t + 1, Nat.lt_succ_self t, ?_⟩
        rw [run_succ_scope, hdec]
        simp [stableDecision, hwait]
      · have hconst : ∀ i, i < (run O stream t).scope →
            (Consistent O.language stream t i ↔
              Consistent O.language stream (t + 1) i) := by
          intro i hi
          have hiw : i ≤ w := by omega
          rw [hstable t hTt i hiw, hstable (t + 1) (Nat.le_succ_of_le hTt) i hiw]
        have hkeep := highestCritical_eq_focus_of_stable hfocus hconst
        have hnextScope : (run O stream (t + 1)).scope = (run O stream t).scope := by
          rw [run_succ_scope, hdec]
          simp [stableDecision, hwait]
        have hnextFocus : (run O stream (t + 1)).focus = (run O stream t).focus := by
          rw [run_succ_focus, hdec]
          simp [stableDecision, hwait, hkeep]
        have hnextTau : (run O stream (t + 1)).tau = (run O stream t).tau := by
          rw [run_succ_tau, hdec]
          simp [stableDecision, hwait, hkeep]
        have hnextAge : (run O stream (t + 1)).age = (run O stream t).age + 1 := by
          rw [run_succ_age, ← run_succ_focus, hnextFocus]
          simp
        have hageLt : (run O stream t).age < 2 ^ (run O stream t).tau :=
          Nat.lt_of_not_ge hwait
        have hmeasureLt :
            2 ^ (run O stream (t + 1)).tau - (run O stream (t + 1)).age < n := by
          rw [hnextTau, hnextAge, ← hn]
          omega
        have hscopeNext : (run O stream (t + 1)).scope ≤ w := by
          rw [hnextScope]
          exact hscope
        obtain ⟨u, htu, huScope⟩ :=
          ih _ hmeasureLt (t := t + 1) (Nat.le_succ_of_le hTt) hscopeNext rfl
        refine ⟨u, lt_trans (Nat.lt_succ_self t) htu, ?_⟩
        rw [← hnextScope]
        exact huScope

/-- An index that is critical at all late times eventually enters the scope
and stays there. -/
theorem critical_witness_eventually_in_scope
    (O : OracleFamily) (stream : ℕ → ℕ) {E : Language} {w Tc : ℕ}
    (hP : Presents stream E)
    (hOn : OnModel O stream)
    (hcrit : ∀ t, Tc ≤ t → Critical O.language stream t w) :
    ∃ T, ∀ t, T ≤ t → w < (run O stream t).scope := by
  obtain ⟨Ts, hstable⟩ :=
    finite_scope_eventually_consistent_iff_presented_subset
      (C := O.language) hP (w + 1)
  let T0 := max Ts Tc
  have hTs : Ts ≤ T0 := Nat.le_max_left _ _
  have hTc : Tc ≤ T0 := Nat.le_max_right _ _
  have hreachFrom : ∀ t, T0 ≤ t → ∃ u, t ≤ u ∧ w < (run O stream u).scope := by
    intro t hT0t
    generalize hn : w + 1 - (run O stream t).scope = n
    induction n using Nat.strong_induction_on generalizing t with
    | h n ih =>
        by_cases hwscope : w < (run O stream t).scope
        · exact ⟨t, Nat.le_refl _, hwscope⟩
        · have hscope : (run O stream t).scope ≤ w := Nat.le_of_not_gt hwscope
          obtain ⟨u, htu, hinc⟩ :=
            exists_later_scope_increase_below_witness O stream hP hOn
              (fun v hv i hi => hstable v (le_trans hTs hv) i (Nat.lt_succ_of_le hi))
              hT0t hscope
          by_cases huw : w < (run O stream u).scope
          · exact ⟨u, Nat.le_of_lt htu, huw⟩
          · have hmeasureLt : w + 1 - (run O stream u).scope < n := by
              rw [← hn]
              omega
            obtain ⟨v, huv, hvscope⟩ :=
              ih _ hmeasureLt (t := u) (le_trans hT0t (Nat.le_of_lt htu)) rfl
            exact ⟨v, le_trans (Nat.le_of_lt htu) huv, hvscope⟩
  obtain ⟨u, hT0u, huscope⟩ := hreachFrom T0 (Nat.le_refl _)
  exact ⟨u, witness_in_scope_persistent O stream
    (fun v hv => hcrit v (le_trans hTc (le_trans hT0u hv))) (Nat.le_refl u) huscope⟩

/-- The focus is contained in every critical language of the scope. -/
theorem focus_subset_of_critical_in_scope
    {C : LanguageFamily} {stream : ℕ → ℕ} {t s f w : ℕ}
    (hf : IsFocus C stream t s f) (hw : w < s) (hcrit : Critical C stream t w) :
    C f ⊆ C w :=
  critical_subset_of_le (hf.2.2 w hw hcrit) hcrit hf.2.1

/-- If some index is critical at all late times and contains the presented
set, the public-v1 machine eventually outputs only elements of that index. -/
theorem output_eventually_mem_of_critical_witness
    (O : OracleFamily) {stream : ℕ → ℕ} {E : Language} {w Tc : ℕ}
    (hP : Presents stream E) (hOn : OnModel O stream)
    (hcrit : ∀ t, Tc ≤ t → Critical O.language stream t w) :
    ∃ T, ∀ t, T ≤ t → output O stream t ∈ O.language w := by
  obtain ⟨Ts, hscope⟩ := critical_witness_eventually_in_scope O stream hP hOn hcrit
  refine ⟨max Tc Ts, fun t ht => ?_⟩
  have ht' : max Tc Ts ≤ t + 1 := le_trans ht (Nat.le_succ t)
  exact focus_subset_of_critical_in_scope (run_isFocus O hOn (t + 1))
    (hscope (t + 1) (le_trans (Nat.le_max_right _ _) ht'))
    (hcrit (t + 1) (le_trans (Nat.le_max_left _ _) ht'))
    (output_mem_focus O stream t)

/-- Public v1, Lemma 3.11: on every presentation of a family member
(repetitions allowed), the public-v1 patient-scope machine eventually outputs
only elements of that member, never repeats an output, and never outputs an
element already announced by the adversary. -/
theorem lemma_3_11 (O : OracleFamily) {stream : ℕ → ℕ} {z : ℕ}
    (hP : Presents stream (O.language z)) :
    ∃ T, ∀ t, T ≤ t → output O stream t ∈ O.language z ∧
      (∀ s, s ≤ t → stream s ≠ output O stream t) ∧
      (∀ s, s < t → output O stream s ≠ output O stream t) := by
  obtain ⟨Tc, hcrit⟩ := target_eventually_critical hP
  obtain ⟨T, hT⟩ :=
    output_eventually_mem_of_critical_witness O hP (onModel_of_presents O hP) hcrit
  exact ⟨T, fun t ht => ⟨hT t ht, fun s hs => stream_ne_output O stream hs,
    fun s hs => output_ne_of_lt O stream hs⟩⟩

/-! ## Fact 3.12 -/

/-- Definition 3.9: round `t` produces a switch loss when its adversary value
is outside the focus held at the end of the previous round. -/
def SwitchRound (O : OracleFamily) (stream : ℕ → ℕ) (t : ℕ) : Prop :=
  stream t ∉ O.language (run O stream t).focus

theorem mem_run_used_iff (O : OracleFamily) (stream : ℕ → ℕ) {t x : ℕ} :
    x ∈ (run O stream t).used ↔ ∃ r, r < t ∧ output O stream r = x := by
  classical
  rw [run_used_eq]
  simp

/-- Public v1, Fact 3.12: at every positive round, an adversary value that is
first announced by the adversary, at its first occurrence, and is not a switch
loss lies in the previous focus and is larger than the previous output.  The
source states the weak inequality; strictness follows from novelty. -/
theorem fact_3_12
    (O : OracleFamily) (stream : ℕ → ℕ) {t : ℕ}
    (ht : 0 < t)
    (hattacker : stream t ∈ AdversaryFirst stream (output O stream))
    (hfresh : stream t ∉ sample stream t)
    (hnotSwitch : ¬ SwitchRound O stream t) :
    stream t ∈ O.language (run O stream t).focus ∧
      output O stream (t - 1) < stream t := by
  have hfocus : stream t ∈ O.language (run O stream t).focus := by
    by_contra hout
    exact hnotSwitch hout
  refine ⟨hfocus, ?_⟩
  obtain ⟨q, hq, hnoOutput⟩ := hattacker
  have htq : t ≤ q := by
    by_contra hnot
    exact hfresh (by simpa [hq] using value_mem_sample (stream := stream) (Nat.lt_of_not_ge hnot))
  have hnone : ∀ r, r < t → output O stream r ≠ stream t :=
    fun r hr => hnoOutput r (lt_of_lt_of_le hr htq)
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  have hused : stream (s + 1) ∉ (run O stream s).used := by
    rw [mem_run_used_iff]
    rintro ⟨r, hr, hre⟩
    exact hnone r (Nat.lt_succ_of_lt hr) hre
  have hle : output O stream s ≤ stream (s + 1) :=
    output_minimal O stream s _ ⟨hfocus, hfresh, hused⟩
  exact lt_of_le_of_ne (by simpa using hle) (by simpa using hnone s (Nat.lt_succ_self s))

end GenLimit.DenseGeneration.PublicV1
