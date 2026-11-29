import GenLimit.Paper39_DenseGeneration.Blocks.Clock
import GenLimit.Paper39_DenseGeneration.Patient.Departure

/-!
# Charging a return of the block machine to an earlier focus

A lower critical index has a historical upward departure. Selecting the
latest such departure makes the focus-change counters at charged returns
distinct. Its age counts creations, which will supply disjoint heads below
a still unreserved point in the returning focus.
-/

namespace GenLimit.DenseGeneration.Blocks

open PatientMachine
open scoped Classical

variable (O : OracleFamily) (a : ℕ → ℕ) (tick : ℕ → Bool)

local notation "q" => control O.language a tick

def Departure (i t : ℕ) : Prop :=
  (q t).focus = i ∧ i < (q (t+1)).focus ∧ 2^(q t).tau ≤ (q t).age

/-- A return whose new focus was already critical before the backtrack. -/
def Landing (t : ℕ) : Prop :=
  RecursiveCritical O.language a t (q (t+1)).focus ∧ (q (t+1)).focus < (q t).focus

private theorem step_below (hOn : OnModel O a) {i t : ℕ}
    (hc : RecursiveCritical O.language a (t+1) i) (hi : i < (q (t+1)).focus) :
    (RecursiveCritical O.language a t i ∧ i < (q t).focus) ∨ Departure O a tick i t := by
  let old := q t
  have hf := focus_ok O a tick hOn t
  have hn : (q (t+1)).focus = (PatientMachine.decide O.language a t old).focus := rfl
  by_cases hs : Consistent O.language a (t+1) old.focus
  · have hd : (q (t+1)).focus = (stableDecision O.language a t old).focus := by
      rw [hn,PatientMachine.decide,if_pos hs]
    have hfixed := fixed_scope_one_step hf hs
    by_cases he : (q (t+1)).focus = old.focus
    · have hlt : i < old.focus := he ▸ hi
      exact Or.inl ⟨(hfixed.1 i (hlt.trans hf.1)).mp hc,hlt⟩
    · have hchange := stableDecision_changed hf hs (hd ▸ he)
      have hscope : i < old.scope := (hd.trans hchange.2) ▸ hi
      have hold := (hfixed.1 i hscope).mp hc
      rcases eq_or_lt_of_le (hf.2.2 i hscope hold) with heq | hlt
      · exact Or.inr ⟨heq.symm,hi,hchange.1⟩
      · exact Or.inl ⟨hold,hlt⟩
  · rw [hn,PatientMachine.decide,if_neg hs] at hi
    exact Or.inl (critical_below_backtrack_was_below_old_focus hf hs (hOn _) hc hi)

private theorem departure_since (hOn : OnModel O a) {u t i : ℕ}
    (hut : u ≤ t) (hstart : (q u).focus ≤ i)
    (hc : RecursiveCritical O.language a t i) (hi : i < (q t).focus) :
    ∃ d, u ≤ d ∧ d < t ∧ Departure O a tick i d := by
  induction t,hut using Nat.le_induction with
  | base => omega
  | succ t hut ih =>
    rcases step_below O a tick hOn hc hi with ⟨hc',hi'⟩ | h
    · obtain ⟨d,hu,hd,h⟩ := ih hc' hi'
      exact ⟨d,hu,by omega,h⟩
    · exact ⟨t,hut,Nat.lt_succ_self t,h⟩

noncomputable def lastDeparture (t : ℕ) : ℕ :=
  Nat.findGreatest (Departure O a tick (q (t+1)).focus) t

noncomputable def landingLabel (t : ℕ) : ℕ := (q (lastDeparture O a tick t)).tau

theorem lastDeparture_spec (hOn : OnModel O a) {t : ℕ} (h : Landing O a tick t) :
    lastDeparture O a tick t < t ∧ Departure O a tick (q (t+1)).focus (lastDeparture O a tick t) := by
  obtain ⟨d,_,hd,hdep⟩ := departure_since O a tick hOn (Nat.zero_le t) (Nat.zero_le _) h.1 h.2
  have hspec := Nat.findGreatest_spec hd.le hdep
  change Departure O a tick _ (lastDeparture O a tick t) at hspec
  have hle : lastDeparture O a tick t ≤ t := Nat.findGreatest_le _
  refine ⟨lt_of_le_of_ne hle (fun he => ?_),hspec⟩
  rw [he] at hspec
  exact h.2.ne hspec.1.symm

theorem tau_mono : Monotone (fun u => (q u).tau) :=
  monotone_nat_of_le_succ (fun u => decide_tau_mono O.language a u (q u))

theorem tau_pos (t : ℕ) : 0 < (q t).tau :=
  lt_of_lt_of_le (show 0 < (q 0).tau by exact Nat.zero_lt_one) (tau_mono O a tick (Nat.zero_le t))

theorem label_order (hOn : OnModel O a) {d e i : ℕ} (h : Departure O a tick i d)
    (hde : d < e) : (q d).tau < (q e).tau := by
  have hneq : (q (d+1)).focus ≠ (q d).focus := (h.1 ▸ h.2.1).ne'
  have hτ := decide_tau_eq_focus_test (focus_ok O a tick hOn d) (hOn (d+1))
  change (q (d+1)).tau = if (q (d+1)).focus = (q d).focus then _ else _ at hτ
  rw [if_neg hneq] at hτ
  have := tau_mono O a tick hde
  change (q (d+1)).tau ≤ (q e).tau at this
  omega

theorem landingLabel_inj (hOn : OnModel O a) : Set.InjOn (landingLabel O a tick) {t | Landing O a tick t} := by
  have sep {t s : ℕ} (ht : Landing O a tick t) (hs : Landing O a tick s) (hts : t < s) :
      landingLabel O a tick t ≠ landingLabel O a tick s := by
    intro he
    let d := lastDeparture O a tick t
    let e := lastDeparture O a tick s
    obtain ⟨hd,hdt⟩ := lastDeparture_spec O a tick hOn ht
    obtain ⟨_,hes⟩ := lastDeparture_spec O a tick hOn hs
    have hde : d = e := by
      rcases lt_trichotomy d e with h | h | h
      · exact ((label_order O a tick hOn hdt h).ne he).elim
      · exact h
      · exact ((label_order O a tick hOn hes h).ne he.symm).elim
    have hf : (q (t+1)).focus = (q (s+1)).focus := (hdt.1.symm.trans ((congrArg (fun v => (q v).focus) hde).trans hes.1))
    obtain ⟨v,hv,hvs,hh⟩ := departure_since O a tick hOn hts hf.le hs.1 hs.2
    have hl : v ≤ e := le_of_not_gt (fun h => Nat.findGreatest_is_greatest h hvs.le hh)
    change d < t at hd
    omega
  intro t ht s hs he
  rcases lt_trichotomy t s with h | h | h
  · exact (sep ht hs h he).elim
  · exact h
  · exact (sep hs ht h he.symm).elim

theorem landing_of_backtrack {z t : ℕ} (hOn : OnModel O a)
    (hscope : z < (q t).scope) (hc : RecursiveCritical O.language a t z)
    (hc' : RecursiveCritical O.language a (t+1) z)
    (hcon : ¬ Consistent O.language a (t+1) (q t).focus) : Landing O a tick t := by
  let old := q t
  have hf := focus_ok O a tick hOn t
  have he : (q (t+1)).focus = (PatientMachine.decide O.language a t old).focus := rfl
  have hci : (consistentIndices O.language a (t+1) old.scope).Nonempty :=
    ⟨z,mem_consistentIndices.mpr ⟨hscope,recursiveCritical_consistent hc'⟩⟩
  have hsv : (survivingCriticalIndices O.language a t old.scope).Nonempty :=
    ⟨z,mem_survivingCriticalIndices.mpr ⟨hscope,hc,hc'⟩⟩
  have hb : (q (t+1)).focus = (backtrackDecision O.language a t old).focus := by rw [he,PatientMachine.decide,if_neg hcon]
  have hback := backtrackDecision_of_survivor (old := old) hci hsv
  refine ⟨?_,by rw [hb]; exact backtrackDecision_focus_lt_of_survivor hf hcon hci hsv⟩
  rw [hb,hback]
  exact (highestSurvivor_spec (fallback := old.focus) hsv).2.1

/-- A newly admitted point after stabilization is in the focus of a genuine
return. A surviving focus can only shrink. -/
theorem landing_of_entered {z t x : ℕ} (hOn : OnModel O a)
    (hscope : z < (q t).scope) (hc : RecursiveCritical O.language a t z)
    (hc' : RecursiveCritical O.language a (t+1) z)
    (hold : x ∉ O.language (q t).focus) (hnew : x ∈ O.language (q (t+1)).focus) :
    Landing O a tick t := by
  let old := q t
  have hf := focus_ok O a tick hOn t
  have he : (q (t+1)).focus = (PatientMachine.decide O.language a t old).focus := rfl
  by_cases hcon : Consistent O.language a (t+1) old.focus
  · have hcrit := (focus_next_of_consistent hf hcon).2.1
    have hge := stableDecision_focus_le hf hcon
    have hend := focus_ok O a tick hOn (t+1)
    have hd : (q (t+1)).focus = (stableDecision O.language a t old).focus := by rw [he,PatientMachine.decide,if_pos hcon]
    rw [← hd] at hge
    exact (hold (recursiveCritical_subset_of_le (show old.focus ≤ (q (t+1)).focus from hge) hcrit hend.2.1 hnew)).elim
  · exact landing_of_backtrack O a tick hOn hscope hc hc' hcon

end GenLimit.DenseGeneration.Blocks
