import GenLimit.Paper39_DenseGeneration.Patient.Validity

/-!
# Patient scope with a block-creation clock

In the block algorithms, the exponential waiting rule counts new reservations
under the current focus. This module reuses the actual focus decision and
proves eventual target containment for every cofinal sequence of creations.
-/

namespace GenLimit.DenseGeneration.Blocks

open PatientMachine

/-- Commit a focus decision, counting this round only when it created a block. -/
def advance (old : State) (d : Decision) (created : Bool) : State :=
  { old with
    scope := d.scope
    tau := d.tau
    focus := d.focus
    move := d.move
    age := (if d.focus = old.focus then old.age else 0) + created.toNat }

/-- The input clock may depend on the entire realized play. -/
noncomputable def control (C : LanguageFamily) (a : ℕ → ℕ) (tick : ℕ → Bool) : ℕ → State
  | 0 => initialState
  | t+1 =>
    let old := control C a tick t
    advance old (decide C a t old) (tick t)

variable (O : OracleFamily) (a : ℕ → ℕ) (tick : ℕ → Bool)

theorem focus_ok (hOn : OnModel O a) (t : ℕ) :
    let q := control O.language a tick t
    IsFocus O.language a t q.scope q.focus := by
  induction t with
  | zero => exact initial_focus_isFocus _ _
  | succ t ih => exact decide_isFocus ih (hOn (t+1))

private theorem scope_increases {z t : ℕ} (hp : Presents a (O.language z))
    (hstable : ∀ u, t ≤ u → ∀ i, i ≤ z → (Consistent O.language a u i ↔ O.language z ⊆ O.language i))
    (hsmall : (control O.language a tick t).scope ≤ z)
    (hclock : ∀ n, ∃ u ≥ n, tick u = true) :
    ∃ u ≥ t, (control O.language a tick t).scope < (control O.language a tick u).scope := by
  classical
  let q := control O.language a tick
  by_contra! hnone
  have hstep (u : ℕ) (hu : t ≤ u) (hscope : (q u).scope = (q t).scope) :
      (q (u+1)).scope = (q t).scope ∧ (q (u+1)).tau = (q u).tau ∧
      (q (u+1)).age = (q u).age + (tick u).toNat ∧ (q u).age < 2^(q u).tau := by
    have hf := focus_ok O a tick (onModel_of_presents O hp) u
    have hlow : (q u).focus ≤ z := (Nat.le_of_lt hf.1).trans (hscope ▸ hsmall)
    have hcon : Consistent O.language a (u+1) (q u).focus :=
      consistent_of_presented_subset hp ((hstable u hu _ hlow).mp (recursiveCritical_consistent hf.2.1))
    have hle : (q (u+1)).scope ≤ (q t).scope := hnone (u+1) (by omega)
    have heq : q (u+1) = advance (q u) (decide O.language a u (q u)) (tick u) := rfl
    rw [heq,PatientMachine.decide,if_pos hcon] at hle ⊢
    by_cases hw : 2^(q u).tau ≤ (q u).age
    · simp [advance,stableDecision,hw,hscope] at hle
      omega
    · simp [advance,stableDecision,hw,hscope,Nat.lt_of_not_ge hw]
  have hsame (u : ℕ) (hu : t ≤ u) :
      (q u).scope = (q t).scope ∧ (q u).tau = (q t).tau := by
    induction u,hu using Nat.le_induction with
    | base => exact ⟨rfl,rfl⟩
    | succ u hu ih =>
      have hs := hstep u hu ih.1
      exact ⟨hs.1,hs.2.1.trans ih.2⟩
  have hgrows (u v : ℕ) (hu : t ≤ u) (hv : u ≤ v) : (q u).age ≤ (q v).age := by
    induction v,hv using Nat.le_induction with
    | base => rfl
    | succ v hv ih =>
      rw [(hstep v (hu.trans hv) (hsame v (hu.trans hv)).1).2.2.1]
      omega
  have hreach (n : ℕ) : ∃ u ≥ t, n ≤ (q u).age := by
    induction n with
    | zero => exact ⟨t,le_rfl,Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨u,hu,hn⟩ := ih
      obtain ⟨v,hv,hv'⟩ := hclock u
      have htv := hu.trans hv
      refine ⟨v+1,by omega,?_⟩
      rw [(hstep v htv (hsame v htv).1).2.2.1,hv']
      simpa using Nat.succ_le_succ (hn.trans (hgrows u v hu hv))
  obtain ⟨v,hv,hage⟩ := hreach (2^(q t).tau)
  obtain ⟨hs,htau⟩ := hsame v hv
  have hbound := (hstep v hv hs).2.2.2
  rw [htau] at hbound
  omega

/-- Eventual target criticality and scope membership for a cofinal creation clock. -/
theorem eventually_settled {z : ℕ} (hp : Presents a (O.language z))
    (hclock : ∀ n, ∃ u ≥ n, tick u = true) :
    ∃ T, ∀ t ≥ T, z < (control O.language a tick t).scope ∧ RecursiveCritical O.language a t z := by
  let q := control O.language a tick
  obtain ⟨Ts,hst⟩ := finite_scope_eventually_consistent_iff_presented_subset
    (C := O.language) hp (z+1)
  obtain ⟨Tc,hcrit⟩ := target_eventually_recursiveCritical hp
  let start := max Ts Tc
  have hreach (t : ℕ) (ht : start ≤ t) : ∃ u ≥ t, z < (q u).scope := by
    generalize he : z+1 - (q t).scope = d
    induction d using Nat.strong_induction_on generalizing t with
    | h d ih =>
      by_cases hz : z < (q t).scope
      · exact ⟨t,le_rfl,hz⟩
      obtain ⟨u,hu,hinc⟩ := scope_increases O a tick hp
        (t := t) (fun v hv i hi => hst v ((le_max_left Ts Tc).trans (ht.trans hv)) i (by omega))
        (Nat.le_of_not_gt hz) hclock
      by_cases hzu : z < (q u).scope
      · exact ⟨u,hu,hzu⟩
      change (q t).scope < (q u).scope at hinc
      obtain ⟨v,hv,hzv⟩ := ih (z+1-(q u).scope) (by omega) u (ht.trans hu) rfl
      exact ⟨v,hu.trans hv,hzv⟩
  obtain ⟨T,hT,hentry⟩ := hreach start le_rfl
  have hcritical (u : ℕ) (hu : T ≤ u) := hcrit u ((le_max_right Ts Tc).trans (hT.trans hu))
  have hin (u : ℕ) (hu : T ≤ u) : z < (q u).scope := by
    induction u,hu using Nat.le_induction with
    | base => exact hentry
    | succ u hu ih =>
      exact processRound_preserves_target_in_scope (O := O) (old := q u) ih
        (hcritical u hu) (hcritical (u+1) (by omega))
  exact ⟨T, fun t ht => ⟨hin t ht, hcritical t ht⟩⟩

/-- Every sufficiently late focus lies in the target for every cofinal
sequence of creations. -/
theorem eventual_focus_subset {z : ℕ} (hp : Presents a (O.language z))
    (hclock : ∀ n, ∃ u ≥ n, tick u = true) :
    ∃ T, ∀ t ≥ T, O.language (control O.language a tick t).focus ⊆ O.language z := by
  obtain ⟨T,hT⟩ := eventually_settled O a tick hp hclock
  exact ⟨T,fun t ht => focus_subset_target (focus_ok O a tick (onModel_of_presents O hp) t)
    (hT t ht).1 (hT t ht).2⟩

end GenLimit.DenseGeneration.Blocks
