import GenLimit.Paper39_DenseGeneration.Blocks.Incomplete

/-! # Distinct foci meeting a target prefix

For two relevant creations with different foci, take the last intervening
change. Its new focus contains the later witness. A rise has already waited
for enough creations in the old focus. A return charges the corresponding
historical departure. Each kind supplies distinct positive counters.
-/

namespace GenLimit.DenseGeneration.Blocks

open PatientMachine
open scoped Classical

variable {O : OracleFamily} (rule : Rule O) (a : ℕ → ℕ)
local notation "q" => control O.language a (tick rule a)

private theorem last_change {c u : ℕ} (hcu : c < u)
    (hne : (q (c+1)).focus ≠ (q (u+1)).focus) :
    ∃ l, c < l ∧ l ≤ u ∧ (q l).focus ≠ (q (l+1)).focus ∧ (q (l+1)).focus = (q (u+1)).focus := by
  induction u,hcu using Nat.le_induction with
  | base => exact ⟨_,Nat.lt_succ_self _,le_rfl,hne,rfl⟩
  | succ u hcu ih =>
    by_cases he : (q (u+1)).focus = (q (u+2)).focus
    · obtain ⟨l,hl,hlu,hn,hf⟩ := ih (fun h => hne (h.trans he))
      exact ⟨l,hl,by omega,hn,hf.trans he⟩
    · exact ⟨_,by omega,le_rfl,he,rfl⟩

/-- The common counting statement of Lemmas C.3, D.3 and E.3. -/
theorem distinct_focus_bound {z T : ℕ} (hp : Presents a (O.language z)) (hi : Function.Injective a)
    (settled : ∀ t ≥ T, z < (q t).scope ∧ RecursiveCritical O.language a t z)
    {rank : ℕ → ℕ} (D : HeadData rule a rank 1) (cut : Finset ℕ)
    (hcut : ∀ x ∈ O.language z, ∀ y ∈ cut, rank x ≤ rank y → x ∈ cut)
    (S : Finset ℕ) (hS : ∀ t ∈ S, T ≤ t ∧ ∃ x ∈ augmented rule a t, x ∈ cut) :
    (S.image (fun t => (decision rule a t).focus)).card ≤ 2*Nat.log2 cut.card+1 := by
  classical
  let f (t : ℕ) := (decision rule a t).focus
  let cap := Nat.log2 cut.card
  let down := Landing O a (tick rule a)
  let up (t : ℕ) := Departure O a (tick rule a) (q t).focus t
  let dlabel := landingLabel O a (tick rule a)
  let P (t : ℕ) := (down t ∧ dlabel t ≤ cap) ∨ up t
  let label (t : ℕ) := if down t then dlabel t else cap + (q t).tau
  have hOn := onModel_of_presents O hp
  have hpos (t : ℕ) : 0 < label t := by
    dsimp only [label]
    split_ifs
    · exact tau_pos O a (tick rule a) _
    · have := tau_pos O a (tick rule a) t
      omega
  have hexcl {t : ℕ} (hu : up t) : ¬ down t := fun hd => hd.2.not_gt hu.2.1
  have hup {t s : ℕ} (ht : up t) (hs : up s) (he : (q t).tau = (q s).tau) : t = s := by
    rcases lt_trichotomy t s with h | h | h
    · exact ((label_order O a (tick rule a) hOn ht h).ne he).elim
    · exact h
    · exact ((label_order O a (tick rule a) hOn hs h).ne he.symm).elim
  have hinj : Set.InjOn label {t | P t} := by
    intro t ht s hs he
    rcases ht with ⟨ht,htb⟩ | ht <;> rcases hs with ⟨hs,hsb⟩ | hs
    · rw [show label t = dlabel t from if_pos ht, show label s = dlabel s from if_pos hs] at he
      exact landingLabel_inj O a (tick rule a) hOn ht hs he
    · rw [show label t = dlabel t from if_pos ht, show label s = _ from if_neg (hexcl hs)] at he
      have := tau_pos O a (tick rule a) s
      omega
    · rw [show label t = _ from if_neg (hexcl ht),show label s = dlabel s from if_pos hs] at he
      have := tau_pos O a (tick rule a) t
      omega
    · rw [show label t = _ from if_neg (hexcl ht),show label s = _ from if_neg (hexcl hs)] at he
      exact hup ht hs (Nat.add_left_cancel he)
  have hsub (t : ℕ) (ht : T ≤ t) : O.language (q t).focus ⊆ O.language z :=
    focus_subset_target (focus_ok O a (tick rule a) hOn t) (settled t ht).1 (settled t ht).2
  have hsur : (S : Set ℕ).SurjOn f (S.image f) := by
    intro i hi'
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hi'
    exact ⟨t,ht,rfl⟩
  obtain ⟨R,hR,hf,he⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn _ _ hsur
  change (S.image f).card ≤ _
  rw [← he, Finset.card_image_of_injOn hf]
  apply gap_card R P label (2*cap) hinj hpos
  intro c hc u hu hcu
  obtain ⟨hTc,_⟩ := hS c (hR hc)
  obtain ⟨_,x,hx,hxc⟩ := hS u (hR hu)
  have hne : (q (c+1)).focus ≠ (q (u+1)).focus := by
    rw [← decision_focus,← decision_focus]
    exact fun h => hcu.ne (hf hc hu h)
  obtain ⟨l,hcl,hlu,hn,hend⟩ := last_change rule a hcu hne
  have hT : T ≤ l := by omega
  have hxnew := augmented_in_focus rule a hOn hx
  rw [decision_focus,← hend] at hxnew
  have hlog {τ : ℕ} (h : 2^τ*1 ≤ cut.card) : τ ≤ cap := by
    dsimp only [cap]
    rw [Nat.log2_eq_log_two]
    exact Nat.le_log_of_pow_le (by decide) (by simpa using h)
  let old := q l
  have hfo := focus_ok O a (tick rule a) hOn l
  have hdec : (q (l+1)).focus = (PatientMachine.decide O.language a l old).focus := rfl
  by_cases hcon : Consistent O.language a (l+1) old.focus
  · have hst : (q (l+1)).focus = (stableDecision O.language a l old).focus := by
      rw [hdec,PatientMachine.decide,if_pos hcon]
    have hch := stableDecision_changed hfo hcon (hst ▸ Ne.symm hn)
    have hle := stableDecision_focus_le hfo hcon
    rw [← hst] at hle
    have hxold := recursiveCritical_subset_of_le hle (focus_next_of_consistent hfo hcon).2.1
      (focus_ok O a (tick rule a) hOn (l+1)).2.1 hxnew
    have hpay := hlog (paid_wait rule a D cut hcut hi hlu hx hxc hxold (hsub l hT) hch.1)
    have hupl : up l := ⟨rfl,lt_of_le_of_ne hle hn,hch.1⟩
    exact ⟨l,hcl,hlu,Or.inr hupl,by dsimp only [label]; rw [if_neg (hexcl hupl)]; omega⟩
  · have hd := landing_of_backtrack O a (tick rule a) hOn (settled l hT).1 (settled l hT).2
        (settled (l+1) (by omega)).2 hcon
    obtain ⟨hdl,hdep⟩ := lastDeparture_spec O a (tick rule a) hOn hd
    have hpay : dlabel l ≤ cap := hlog (paid_wait rule a D cut hcut hi (hdl.le.trans hlu) hx hxc
      (hdep.1.symm ▸ hxnew) (hdep.1.symm ▸ hsub (l+1) (by omega)) hdep.2.2)
    exact ⟨l,hcl,hlu,Or.inl ⟨hd,hpay⟩,by dsimp only [label]; rw [if_pos hd]; omega⟩

end GenLimit.DenseGeneration.Blocks
