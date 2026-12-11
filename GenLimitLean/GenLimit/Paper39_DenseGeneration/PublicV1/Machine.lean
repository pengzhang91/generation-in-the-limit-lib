import GenLimit.Paper39_DenseGeneration.Patient.MachineInvariant
import GenLimit.Paper01_LanguageGeneration.Critical

/-!
# The public-v1 patient-scope machine

arXiv:2608.01320v1 states Definition 3.2 with KM criticality: a language is
critical when it is consistent and contained in every consistent language of
lower index.  This is `GenLimit.Critical` from #01.  The v2 machine in
`Patient.Machine` uses recursive criticality instead, so its theorems do not
apply to the public-v1 algorithm.

This file defines the v1 machine.  It reuses the v2 state record, the
consistency helpers and the least-available output rule, and changes only the
focus rule.

* Criticality is `GenLimit.Critical`.
* By Definition 3.6 the focus is the highest critical language in scope.  It is
  recomputed after every announcement, also when the scope does not change.
  Under KM criticality a consistent focus can stop being the highest critical
  language when an earlier blocker becomes inconsistent.
* The focus-change count `tau` is incremented whenever the focus changes, and
  by every backtracking step, as in the pseudocode.

Backtracking is the printed rule: keep the highest old critical language in
scope that is still critical, else the lowest consistent language in scope,
else grow the scope to the lowest consistent language.  Indices are zero-based
and a scope `s` contains the indices in `Finset.range s`.
-/

namespace GenLimit.DenseGeneration.PublicV1

open GenLimit GenLimit.PatientMachine

/-- KM-critical indices after `t` observations, inside the scope. -/
noncomputable def criticalIndices
    (C : LanguageFamily) (stream : ℕ → ℕ) (t scope : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range scope).filter (Critical C stream t)

/-- KM-critical indices before the round-`t` announcement that are still
KM-critical after it. -/
noncomputable def survivingIndices
    (C : LanguageFamily) (stream : ℕ → ℕ) (t scope : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range scope).filter fun i =>
    Critical C stream t i ∧ Critical C stream (t + 1) i

@[simp] theorem mem_criticalIndices
    {C : LanguageFamily} {stream : ℕ → ℕ} {t scope i : ℕ} :
    i ∈ criticalIndices C stream t scope ↔ i < scope ∧ Critical C stream t i := by
  classical
  simp [criticalIndices]

@[simp] theorem mem_survivingIndices
    {C : LanguageFamily} {stream : ℕ → ℕ} {t scope i : ℕ} :
    i ∈ survivingIndices C stream t scope ↔
      i < scope ∧ Critical C stream t i ∧ Critical C stream (t + 1) i := by
  classical
  simp [survivingIndices]

/-- Highest KM-critical index in scope, with a fallback outside the model. -/
noncomputable def highestCritical
    (C : LanguageFamily) (stream : ℕ → ℕ) (t scope fallback : ℕ) : ℕ :=
  GenLimit.Support.greatestCandidateWithFallback (criticalIndices C stream t scope) fallback

/-- Highest old KM-critical index that is still KM-critical. -/
noncomputable def highestSurvivor
    (C : LanguageFamily) (stream : ℕ → ℕ) (t scope fallback : ℕ) : ℕ :=
  GenLimit.Support.greatestCandidateWithFallback (survivingIndices C stream t scope) fallback

/-- Definition 3.6 with KM criticality: `f` is the highest critical index in
the scope `s`. -/
def IsFocus (C : LanguageFamily) (stream : ℕ → ℕ) (t s f : ℕ) : Prop :=
  f < s ∧ Critical C stream t f ∧ ∀ j, j < s → Critical C stream t j → j ≤ f

theorem IsFocus.unique {C : LanguageFamily} {stream : ℕ → ℕ} {t s f g : ℕ}
    (hf : IsFocus C stream t s f) (hg : IsFocus C stream t s g) : f = g :=
  le_antisymm (hg.2.2 f hf.1 hf.2.1) (hf.2.2 g hg.1 hg.2.1)

theorem highestCritical_isFocus
    {C : LanguageFamily} {stream : ℕ → ℕ} {t scope fallback : ℕ}
    (hne : (criticalIndices C stream t scope).Nonempty) :
    IsFocus C stream t scope (highestCritical C stream t scope fallback) := by
  have hmem := GenLimit.Support.greatestCandidateWithFallback_mem (fallback := fallback) hne
  rw [mem_criticalIndices] at hmem
  refine ⟨hmem.1, hmem.2, fun j hj hcrit => ?_⟩
  exact GenLimit.Support.le_greatestCandidateWithFallback
    (mem_criticalIndices.mpr ⟨hj, hcrit⟩)

theorem highestCritical_eq_of_isFocus
    {C : LanguageFamily} {stream : ℕ → ℕ} {t scope fallback f : ℕ}
    (hf : IsFocus C stream t scope f) :
    highestCritical C stream t scope fallback = f :=
  (highestCritical_isFocus ⟨f, mem_criticalIndices.mpr ⟨hf.1, hf.2.1⟩⟩).unique hf

theorem highestSurvivor_spec
    {C : LanguageFamily} {stream : ℕ → ℕ} {t scope fallback : ℕ}
    (hne : (survivingIndices C stream t scope).Nonempty) :
    let i := highestSurvivor C stream t scope fallback
    i < scope ∧ Critical C stream t i ∧ Critical C stream (t + 1) i ∧
      ∀ j, j < scope → Critical C stream t j → Critical C stream (t + 1) j → j ≤ i := by
  have hmem := GenLimit.Support.greatestCandidateWithFallback_mem (fallback := fallback) hne
  rw [mem_survivingIndices] at hmem
  refine ⟨hmem.1, hmem.2.1, hmem.2.2, fun j hj h1 h2 => ?_⟩
  exact GenLimit.Support.le_greatestCandidateWithFallback
    (mem_survivingIndices.mpr ⟨hj, h1, h2⟩)

/-- If a scope contains a consistent index, its lowest consistent index is the
globally lowest one and is therefore KM-critical. -/
theorem lowestConsistentInScope_critical
    {C : LanguageFamily} {stream : ℕ → ℕ} {t scope fallback : ℕ}
    (hne : (consistentIndices C stream t scope).Nonempty) :
    Critical C stream t (lowestConsistentInScope C stream t scope fallback) := by
  obtain ⟨_, hcon, hmin⟩ := lowestConsistentInScope_spec (fallback := fallback) hne
  exact least_consistent_critical hcon hmin

theorem criticalIndices_nonempty
    {C : LanguageFamily} {stream : ℕ → ℕ} {t scope i : ℕ}
    (hi : i < scope) (hcon : Consistent C stream t i) :
    (criticalIndices C stream t scope).Nonempty := by
  have hne : (consistentIndices C stream t scope).Nonempty :=
    ⟨i, mem_consistentIndices.mpr ⟨hi, hcon⟩⟩
  obtain ⟨hlt, -, -⟩ := lowestConsistentInScope_spec (fallback := 0) hne
  exact ⟨_, mem_criticalIndices.mpr ⟨hlt, lowestConsistentInScope_critical (fallback := 0) hne⟩⟩

/-- Backtracking after the round-`t` announcement falsifies the old focus.
Criticality before the announcement is evaluated at `t`, after it at `t + 1`. -/
noncomputable def backtrackDecision
    (C : LanguageFamily) (stream : ℕ → ℕ) (t : ℕ) (old : State) : Decision := by
  classical
  let consistent := consistentIndices C stream (t + 1) old.scope
  if consistent.Nonempty then
    let survivors := survivingIndices C stream t old.scope
    let i := if survivors.Nonempty then
      highestSurvivor C stream t old.scope old.focus
    else
      lowestConsistentInScope C stream (t + 1) old.scope old.focus
    exact ⟨i + 1, old.tau + 1, i, .backtrack⟩
  else
    let i := lowestConsistent C stream (t + 1) old.focus
    if ∃ j, Consistent C stream (t + 1) j then
      exact ⟨i + 1, old.tau + 1, i, .backtrack⟩
    else
      exact ⟨max old.scope 1, old.tau + 1, old.focus, .backtrack⟩

/-- The focus survived the announcement.  After `2 ^ tau` completed rounds
with the same focus the scope grows by one.  In either case the focus is the
highest KM-critical index of the new scope, and `tau` counts a change. -/
noncomputable def stableDecision
    (C : LanguageFamily) (stream : ℕ → ℕ) (t : ℕ) (old : State) : Decision := by
  classical
  let newScope := if 2 ^ old.tau ≤ old.age then old.scope + 1 else old.scope
  let newFocus := highestCritical C stream (t + 1) newScope old.focus
  exact ⟨newScope, if newFocus = old.focus then old.tau else old.tau + 1, newFocus,
    if 2 ^ old.tau ≤ old.age then .expand else .stay⟩

/-- Focus update after the round-`t` announcement. -/
noncomputable def decide
    (C : LanguageFamily) (stream : ℕ → ℕ) (t : ℕ) (old : State) : Decision := by
  classical
  exact if Consistent C stream (t + 1) old.focus then stableDecision C stream t old
    else backtrackDecision C stream t old

/-- Execute round `t`: receive `stream t`, update the focus and announce the
least fresh element of the new focus. -/
noncomputable def processRound (O : OracleFamily) (stream : ℕ → ℕ) (t : ℕ)
    (old : State) : State :=
  let d := decide O.language stream t old
  let x := leastAvailable O.language O.infinite' stream (t + 1) old.used d.focus
  { scope := d.scope
    tau := d.tau
    age := if d.focus = old.focus then old.age + 1 else 1
    focus := d.focus
    used := insert x old.used
    lastOutput := some x
    move := d.move }

/-- State of the public-v1 machine after `t` complete rounds. -/
noncomputable def run (O : OracleFamily) (stream : ℕ → ℕ) : ℕ → State
  | 0 => initialState
  | t + 1 => processRound O stream t (run O stream t)

/-- The public-v1 generator's round-`t` announcement. -/
noncomputable def output (O : OracleFamily) (stream : ℕ → ℕ) (t : ℕ) : ℕ :=
  leastAvailable O.language O.infinite' stream (t + 1) (run O stream t).used
    (decide O.language stream t (run O stream t)).focus

@[simp] theorem run_zero (O : OracleFamily) (stream : ℕ → ℕ) :
    run O stream 0 = initialState := rfl

theorem run_succ (O : OracleFamily) (stream : ℕ → ℕ) (t : ℕ) :
    run O stream (t + 1) = processRound O stream t (run O stream t) := rfl

@[simp] theorem run_succ_scope (O : OracleFamily) (stream : ℕ → ℕ) (t : ℕ) :
    (run O stream (t + 1)).scope = (decide O.language stream t (run O stream t)).scope := rfl

@[simp] theorem run_succ_tau (O : OracleFamily) (stream : ℕ → ℕ) (t : ℕ) :
    (run O stream (t + 1)).tau = (decide O.language stream t (run O stream t)).tau := rfl

@[simp] theorem run_succ_focus (O : OracleFamily) (stream : ℕ → ℕ) (t : ℕ) :
    (run O stream (t + 1)).focus = (decide O.language stream t (run O stream t)).focus := rfl

@[simp] theorem run_succ_age (O : OracleFamily) (stream : ℕ → ℕ) (t : ℕ) :
    (run O stream (t + 1)).age =
      if (decide O.language stream t (run O stream t)).focus = (run O stream t).focus then
        (run O stream t).age + 1 else 1 := rfl

@[simp] theorem run_succ_used (O : OracleFamily) (stream : ℕ → ℕ) (t : ℕ) :
    (run O stream (t + 1)).used = insert (output O stream t) (run O stream t).used := rfl

/-! ## Basic decision facts -/

theorem decide_of_consistent {C : LanguageFamily} {stream : ℕ → ℕ} {t : ℕ} {old : State}
    (h : Consistent C stream (t + 1) old.focus) :
    decide C stream t old = stableDecision C stream t old := by
  simp [decide, h]

theorem decide_of_not_consistent {C : LanguageFamily} {stream : ℕ → ℕ} {t : ℕ} {old : State}
    (h : ¬ Consistent C stream (t + 1) old.focus) :
    decide C stream t old = backtrackDecision C stream t old := by
  simp [decide, h]

theorem stableDecision_scope_ge (C : LanguageFamily) (stream : ℕ → ℕ) (t : ℕ) (old : State) :
    old.scope ≤ (stableDecision C stream t old).scope := by
  simp only [stableDecision]
  split <;> omega

/-- When the focus survives and the scope contains a consistent index, the
new focus is the highest KM-critical index of the new scope. -/
theorem stableDecision_isFocus {C : LanguageFamily} {stream : ℕ → ℕ} {t : ℕ} {old : State}
    (hlt : old.focus < old.scope) (hcon : Consistent C stream (t + 1) old.focus) :
    IsFocus C stream (t + 1) (stableDecision C stream t old).scope
      (stableDecision C stream t old).focus := by
  have hscope := stableDecision_scope_ge C stream t old
  apply highestCritical_isFocus
  exact criticalIndices_nonempty (lt_of_lt_of_le hlt hscope) hcon

theorem backtrackDecision_isFocus {C : LanguageFamily} {stream : ℕ → ℕ} {t : ℕ} {old : State}
    (hexists : ∃ i, Consistent C stream (t + 1) i) :
    IsFocus C stream (t + 1) (backtrackDecision C stream t old).scope
      (backtrackDecision C stream t old).focus := by
  classical
  -- In each case the new focus is the top index of the new scope.
  have htop : ∀ i, Critical C stream (t + 1) i → IsFocus C stream (t + 1) (i + 1) i :=
    fun i hi => ⟨Nat.lt_succ_self i, hi, fun j hj _ => Nat.le_of_lt_succ hj⟩
  unfold backtrackDecision
  by_cases hcon : (consistentIndices C stream (t + 1) old.scope).Nonempty
  · simp only [hcon]
    by_cases hsurv : (survivingIndices C stream t old.scope).Nonempty
    · simp only [hsurv, if_true]
      exact htop _ (highestSurvivor_spec (fallback := old.focus) hsurv).2.2.1
    · simp only [hsurv, if_false]
      exact htop _ (lowestConsistentInScope_critical hcon)
  · simp only [hcon, hexists]
    obtain ⟨hspec, hmin⟩ := lowestConsistent_spec (fallback := old.focus) hexists
    exact htop _ (least_consistent_critical hspec hmin)

/-- The KM focus invariant is preserved by every on-model round. -/
theorem decide_isFocus {C : LanguageFamily} {stream : ℕ → ℕ} {t : ℕ} {old : State}
    (hold : IsFocus C stream t old.scope old.focus)
    (hexists : ∃ i, Consistent C stream (t + 1) i) :
    IsFocus C stream (t + 1) (decide C stream t old).scope (decide C stream t old).focus := by
  by_cases hcon : Consistent C stream (t + 1) old.focus
  · rw [decide_of_consistent hcon]
    exact stableDecision_isFocus hold.1 hcon
  · rw [decide_of_not_consistent hcon]
    exact backtrackDecision_isFocus hexists

theorem initial_isFocus (C : LanguageFamily) (stream : ℕ → ℕ) :
    IsFocus C stream 0 initialState.scope initialState.focus := by
  refine ⟨by simp [initialState], ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    simp [sample] at hx
  · intro i hi _
    rw [Nat.le_zero.mp hi]
    exact fun _ hx => hx
  · intro j hj _
    simp [initialState] at hj
    omega

/-- On an on-model run, the stored focus is the highest KM-critical index in
the stored scope at every time. -/
theorem run_isFocus (O : OracleFamily) {stream : ℕ → ℕ} (hOn : OnModel O stream) :
    ∀ t, IsFocus O.language stream t (run O stream t).scope (run O stream t).focus := by
  intro t
  induction t with
  | zero => exact initial_isFocus O.language stream
  | succ t ih => exact decide_isFocus ih (hOn (t + 1))

/-! ## Output facts -/

theorem output_available (O : OracleFamily) (stream : ℕ → ℕ) (t : ℕ) :
    Available O.language stream (t + 1) (run O stream t).used
      (run O stream (t + 1)).focus (output O stream t) :=
  leastAvailable_spec O.language O.infinite' stream (t + 1) _ _

theorem output_minimal (O : OracleFamily) (stream : ℕ → ℕ) (t x : ℕ)
    (hx : Available O.language stream (t + 1) (run O stream t).used
      (run O stream (t + 1)).focus x) :
    output O stream t ≤ x :=
  leastAvailable_minimal O.language O.infinite' stream (t + 1) _ _ x hx

theorem output_mem_focus (O : OracleFamily) (stream : ℕ → ℕ) (t : ℕ) :
    output O stream t ∈ O.language (run O stream (t + 1)).focus :=
  (output_available O stream t).1

theorem run_used_eq (O : OracleFamily) (stream : ℕ → ℕ) :
    ∀ t, (run O stream t).used = (Finset.range t).image (output O stream) := by
  intro t
  induction t with
  | zero => simp [initialState]
  | succ t ih =>
      rw [run_succ_used, ih, Finset.range_add_one, Finset.image_insert]

theorem output_mem_run_used (O : OracleFamily) (stream : ℕ → ℕ) {s t : ℕ} (hst : s < t) :
    output O stream s ∈ (run O stream t).used := by
  rw [run_used_eq]
  exact Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hst, rfl⟩

/-- Generator announcements are pairwise distinct. -/
theorem output_ne_of_lt (O : OracleFamily) (stream : ℕ → ℕ) {s t : ℕ} (hst : s < t) :
    output O stream s ≠ output O stream t := by
  intro heq
  have hmem := output_mem_run_used O stream hst
  rw [heq] at hmem
  exact (output_available O stream t).2.2 hmem

/-- The round-`t` output differs from every adversary announcement through
round `t`. -/
theorem stream_ne_output (O : OracleFamily) (stream : ℕ → ℕ) {s t : ℕ} (hst : s ≤ t) :
    stream s ≠ output O stream t := by
  intro heq
  have hmem : stream s ∈ sample stream (t + 1) := value_mem_sample (Nat.lt_succ_of_le hst)
  rw [heq] at hmem
  exact (output_available O stream t).2.1 hmem

end GenLimit.DenseGeneration.PublicV1
