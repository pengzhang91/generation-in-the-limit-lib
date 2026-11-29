import GenLimit.Paper39_DenseGeneration.Blocks.Departures
import GenLimit.Paper39_DenseGeneration.Blocks.Ownership
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Counting contributing incomplete heads

Two distinct incomplete creations that meet the target cut must be separated
by a genuine return to an earlier focus. A still-free witness in the later
creation bounds the age at the historical departure from that focus. The
distinct positive departure labels therefore lie below the logarithm of the
number of cut points divided by the minimum head width.
-/

namespace GenLimit.DenseGeneration.Blocks

open PatientMachine
open scoped Classical BigOperators

variable {O : OracleFamily} (rule : Rule O) (a : ℕ → ℕ)
local notation "q" => control O.language a (tick rule a)

theorem decision_focus (t : ℕ) : (decision rule a t).focus = (q (t+1)).focus := by
  rw [← scopeState_eq rule a]
  rfl

/-- Creation rounds before time `d` whose post-decision focus is `i`. -/
noncomputable def visits (d i : ℕ) : Finset ℕ :=
  (Finset.range d).filter fun v => tick rule a v = true ∧ (q (v+1)).focus = i

theorem age_le_visits (d : ℕ) : (q d).age ≤ (visits rule a d (q d).focus).card := by
  induction d with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    have he : (q (d+1)).age = (if (q (d+1)).focus = (q d).focus then (q d).age else 0) +
        (tick rule a d).toNat := rfl
    rw [he]
    by_cases h : (q (d+1)).focus = (q d).focus
    · rw [if_pos h,h]
      change (q d).age ≤ ((Finset.range d).filter _).card at ih
      cases hb : tick rule a d <;>
        simpa [visits, Finset.range_add_one,Finset.filter_insert,h,hb] using ih
    · rw [if_neg h,zero_add]
      cases hb : tick rule a d with
      | false => exact Nat.zero_le _
      | true => exact Finset.card_pos.mpr ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hb,rfl⟩⟩

/-- Conditions shared by the order heads of the five source algorithms. -/
structure HeadData (rank : ℕ → ℕ) (m : ℕ) where
  head : ℕ → Finset ℕ
  subset_block : ∀ t, head t ⊆ blockSet rule a t
  min_size : ∀ t, tick rule a t = true → m ≤ (head t).card
  before : ∀ t x, x ∈ eligibleAt rule a t → x ∉ blockSet rule a t →
    ∀ y ∈ head t, rank y < rank x

variable {rank : ℕ → ℕ} {m : ℕ}

/-- Every head element from such an earlier focus belongs to the target cut. -/
theorem paid_wait {z : ℕ} (D : HeadData rule a rank m) (cut : Finset ℕ)
    (hcut : ∀ x ∈ O.language z, ∀ y ∈ cut, rank x ≤ rank y → x ∈ cut)
    (hi : Function.Injective a) {u d x : ℕ} (hdu : d ≤ u)
    (hx : x ∈ augmented rule a u) (hxc : x ∈ cut)
    (hfocus : x ∈ O.language (q d).focus) (hsub : O.language (q d).focus ⊆ O.language z)
    (hwait : 2^(q d).tau ≤ (q d).age) :
    2^(q d).tau * m ≤ cut.card := by
  let V := visits rule a d (q d).focus
  have hhead {v : ℕ} (hv : v ∈ V) : D.head v ⊆ cut := by
    obtain ⟨hvd,_,hfi⟩ := Finset.mem_filter.mp hv
    have hvd' := Finset.mem_range.mp hvd
    obtain ⟨hban,hnot⟩ := later_point_free rule a (by omega : v < u) hi hx
    have he : (decision rule a v).focus = (q d).focus :=
      (decision_focus rule a v).trans hfi
    have hxe : x ∈ eligibleAt rule a v := ⟨he ▸ hfocus,hban⟩
    intro y hy
    have hyF := (block_eligible rule a v (D.subset_block v hy)).1
    rw [he] at hyF
    exact hcut y (hsub hyF) x hxc (D.before v x hxe hnot y hy).le
  have hdis : (V : Set ℕ).PairwiseDisjoint D.head := by
    intro v _ w _ hne
    exact (augmented_disjoint rule a hi hne).mono
      ((D.subset_block v).trans (block_subset_augmented rule a v))
      ((D.subset_block w).trans (block_subset_augmented rule a w))
  calc
    _ ≤ V.card * m := Nat.mul_le_mul_right _ (hwait.trans (age_le_visits rule a d))
    _ = ∑ _v ∈ V, m := by simp; rfl
    _ ≤ ∑ v ∈ V, (D.head v).card := Finset.sum_le_sum (fun v hv => D.min_size v (Finset.mem_filter.mp hv).2.1)
    _ = (V.biUnion D.head).card := (Finset.card_biUnion hdis).symm
    _ ≤ _ := Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ hv => hhead hv))

private theorem entered_between {c u x : ℕ} (hcu : c < u)
    (hc : x ∉ O.language (q (c+1)).focus) (hu : x ∈ O.language (q (u+1)).focus) :
    ∃ l, c < l ∧ l ≤ u ∧ x ∉ O.language (q l).focus ∧ x ∈ O.language (q (l+1)).focus := by
  induction u,hcu using Nat.le_induction with
  | base => exact ⟨_,Nat.lt_succ_self _,le_rfl,hc,hu⟩
  | succ u hcu ih =>
    by_cases hm : x ∈ O.language (q (u+1)).focus
    · obtain ⟨l,hl,hlu,ha,hb⟩ := ih hm
      exact ⟨l,hl,by omega,ha,hb⟩
    · exact ⟨_,by omega,le_rfl,hm,hu⟩

theorem gap_card (S : Finset ℕ) (P : ℕ → Prop) (label : ℕ → ℕ) (cap : ℕ)
    (hinj : Set.InjOn label {t | P t}) (hpos : ∀ t, 0 < label t)
    (hgap : ∀ c ∈ S, ∀ u ∈ S, c < u → ∃ l, c < l ∧ l ≤ u ∧ P l ∧ label l ≤ cap) :
    S.card ≤ cap+1 := by
  classical
  let L := (Finset.range (S.sup id + 1)).filter (fun l => P l ∧ label l ≤ cap)
  have hc : L.card ≤ cap := by
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using
      (Finset.card_le_card_of_injOn (s := L) (t := Finset.Icc 1 cap) label
        (fun l hl => Finset.mem_Icc.mpr ⟨hpos l,(Finset.mem_filter.mp hl).2.2⟩)
        (fun l hl v hv => hinj (Finset.mem_filter.mp hl).2.1 (Finset.mem_filter.mp hv).2.1))
  let f (u : ℕ) := (L.filter (· ≤ u)).card
  have hstrict {c u : ℕ} (hc : c ∈ S) (hu : u ∈ S) (hcu : c < u) : f c < f u := by
    obtain ⟨l,hl,hlu,hP,hcap⟩ := hgap c hc u hu hcu
    have hmax : u ≤ S.sup id := Finset.le_sup (f := id) hu
    have hL : l ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hP,hcap⟩
    apply Finset.card_lt_card
    exact (Finset.ssubset_iff_of_subset (Finset.monotone_filter_right _ (fun _ hx => hx.trans hcu.le))).mpr
      ⟨l,Finset.mem_filter.mpr ⟨hL,hlu⟩,fun hm => hl.not_ge (Finset.mem_filter.mp hm).2⟩
  have hf : Set.InjOn f (S : Set ℕ) := by
    intro c hc u hu he
    rcases lt_trichotomy c u with ht | ht | ht
    · exact ((hstrict hc hu ht).ne he).elim
    · exact ht
    · exact ((hstrict hu hc ht).ne he.symm).elim
  simpa using (Finset.card_le_card_of_injOn (s := S) (t := Finset.range (cap+1)) f
    (fun _ _ => Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.card_filter_le ..).trans hc))) hf)

/-- Uniform finite-family bound for contributing incomplete heads after
settling. `cut` is an initial segment of the target under the chosen rank. -/
theorem incomplete_bound {z T : ℕ} (hp : Presents a (O.language z)) (hi : Function.Injective a)
    (settled : ∀ t ≥ T, z < (q t).scope ∧ RecursiveCritical O.language a t z)
    (D : HeadData rule a rank m) (hm : 0 < m) (cut : Finset ℕ)
    (hcut : ∀ x ∈ O.language z, ∀ y ∈ cut, rank x ≤ rank y → x ∈ cut)
    (S : Finset ℕ) (hS : ∀ t ∈ S, T ≤ t ∧ ¬ D.head t ⊆ cut ∧
      ∃ x ∈ augmented rule a t, x ∈ cut) : S.card ≤ Nat.log2 (cut.card / m) + 1 := by
  have hOn := onModel_of_presents O hp
  have hsub (t : ℕ) (ht : T ≤ t) : O.language (q t).focus ⊆ O.language z :=
    focus_subset_target (focus_ok O a (tick rule a) hOn t) (settled t ht).1 (settled t ht).2
  apply gap_card S (Landing O a (tick rule a)) (landingLabel O a (tick rule a)) _
    (landingLabel_inj O a (tick rule a) hOn) (fun t => tau_pos O a (tick rule a) _)
  intro c hc u hu hcu
  obtain ⟨hTc,hinc,_⟩ := hS c hc
  obtain ⟨_,_,x,hx,hcutx⟩ := hS u hu
  have hmiss : x ∉ O.language (q (c+1)).focus := by
    intro hf
    obtain ⟨hban,hout⟩ := later_point_free rule a hcu hi hx
    have he : x ∈ eligibleAt rule a c := ⟨decision_focus rule a c ▸ hf,hban⟩
    apply hinc
    intro y hy
    have hyF := (block_eligible rule a c (D.subset_block c hy)).1
    rw [decision_focus] at hyF
    exact hcut y (hsub _ (by omega) hyF) x hcutx (D.before c x he hout y hy).le
  have hnew := augmented_in_focus rule a hOn hx
  rw [decision_focus] at hnew
  obtain ⟨l,hcl,hlu,ho,hn⟩ := entered_between rule a hcu hmiss hnew
  have hT : T ≤ l := by omega
  have hl := landing_of_entered O a (tick rule a) hOn (settled l hT).1 (settled l hT).2
    (settled (l+1) (by omega)).2 ho hn
  obtain ⟨hdl,hd⟩ := lastDeparture_spec O a (tick rule a) hOn hl
  have hpay := paid_wait rule a D cut hcut hi (hdl.le.trans hlu) hx hcutx (hd.1.symm ▸ hn)
    (hd.1.symm ▸ hsub (l+1) (by omega)) hd.2.2
  refine ⟨l,hcl,hlu,hl,?_⟩
  rw [Nat.log2_eq_log_two]
  exact Nat.le_log_of_pow_le (by decide) ((Nat.le_div_iff_mul_le hm).mpr hpay)

end GenLimit.DenseGeneration.Blocks
