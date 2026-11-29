import GenLimit.Paper39_DenseGeneration.Blocks.Sums
import GenLimit.Support.TurnTaking.Announcements

/-! # A deterministic finite horizon for a fixed input prefix -/

namespace GenLimit.DenseGeneration.Blocks

open scoped Classical BigOperators

noncomputable def deadline (a : ℕ → ℕ) (cut : Finset ℕ) := cut.sup (firstAnnouncementTime a) + 1

theorem mass_at_deadline {O : OracleFamily} (rule : Rule O) (a : ℕ → ℕ) (hi : Function.Injective a)
    (cut : Finset ℕ) (hc : (cut : Set ℕ) ⊆ Set.range a) :
    ∑ t ∈ Finset.range (deadline a cut), (augmented rule a t ∩ cut).card = cut.card := by
  let S := Finset.range (deadline a cut)
  have hdis : (S : Set ℕ).PairwiseDisjoint (fun t => augmented rule a t ∩ cut) := fun _ _ _ _ h =>
    (augmented_disjoint rule a hi h).mono Finset.inter_subset_left Finset.inter_subset_left
  have he : S.biUnion (fun t => augmented rule a t ∩ cut) = cut := by
    apply Finset.Subset.antisymm (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
    intro x hx
    have hdate := firstAnnouncementTime_spec (hc hx)
    obtain ⟨t,ht,h⟩ := covered rule a (firstAnnouncementTime a x)
    have hu := Finset.le_sup (f := firstAnnouncementTime a) hx
    exact Finset.mem_biUnion.mpr ⟨t,Finset.mem_range.mpr (Nat.lt_succ_of_le (ht.trans hu)),
      Finset.mem_inter.mpr ⟨hdate ▸ h,hx⟩⟩
  rw [← Finset.card_biUnion hdis,he]

/-- A common pathwise loss budget for complete, sufficiently large blocks.
Small blocks and incomplete blocks may overlap. Each family only needs an
upper bound on its total contributing mass. -/
theorem loss_budget {O : OracleFamily} (rule : Rule O) (a : ℕ → ℕ) (hi : Function.Injective a)
    (cut : Finset ℕ) (hc : (cut : Set ℕ) ⊆ Set.range a) (T B Sbound Ibound : ℕ)
    (w g : ℕ → ℕ) (complete : ℕ → Prop) :
    let mass := fun t => (augmented rule a t ∩ cut).card
    (∀ t, T ≤ t → B ≤ w t → complete t → g t = mass t) →
    (∀ S : Finset ℕ, (∀ t ∈ S, T ≤ t ∧ (∃ x ∈ augmented rule a t, x ∈ cut) ∧ w t < B) →
      ∑ t ∈ S, mass t ≤ Sbound) →
    (∀ S : Finset ℕ, (∀ t ∈ S, T ≤ t ∧ ¬ complete t ∧ ∃ x ∈ augmented rule a t, x ∈ cut) →
      ∑ t ∈ S, mass t ≤ Ibound) →
    cut.card ≤ (∑ t ∈ Finset.range (deadline a cut), g t) +
      ((∑ t ∈ Finset.range T, (augmented rule a t).card) + Sbound + Ibound) := by
  classical
  intro mass hgood hsmall hinc
  let R := Finset.range (deadline a cut)
  let small := R.filter (fun t => T ≤ t ∧ 0 < mass t ∧ w t < B)
  let inc := R.filter (fun t => T ≤ t ∧ 0 < mass t ∧ ¬ complete t)
  have hhit {t : ℕ} (ht : 0 < mass t) : ∃ x ∈ augmented rule a t, x ∈ cut := by
    obtain ⟨x,hx⟩ := Finset.card_pos.mp ht
    exact ⟨x,Finset.mem_inter.mp hx⟩
  have hs := hsmall small (fun t ht => by
    obtain ⟨_,hl,hm,hw'⟩ := Finset.mem_filter.mp ht
    exact ⟨hl,hhit hm,hw'⟩)
  have hic := hinc inc (fun t ht => by
    obtain ⟨_,hl,hm,hn⟩ := Finset.mem_filter.mp ht
    exact ⟨hl,hn,hhit hm⟩)
  have hstep (t : ℕ) (hr : t ∈ R) : mass t ≤ g t + ((if t < T then (augmented rule a t).card else 0) +
      (if t ∈ small then mass t else 0) + (if t ∈ inc then mass t else 0)) := by
    by_cases hzero : mass t = 0
    · rw [hzero]; exact Nat.zero_le _
    by_cases ht : t < T
    · rw [if_pos ht]
      have h : mass t ≤ (augmented rule a t).card := Finset.card_le_card Finset.inter_subset_left
      omega
    by_cases hwidth : w t < B
    · have hs : t ∈ small := Finset.mem_filter.mpr ⟨hr,by omega,by omega,hwidth⟩
      rw [if_pos hs]; omega
    by_cases hcomp : complete t
    · have he : g t = mass t := hgood t (by omega) (by omega) hcomp
      omega
    · have hh : t ∈ inc := Finset.mem_filter.mpr ⟨hr,by omega,by omega,hcomp⟩
      rw [if_pos hh]; omega
  have hsum := Finset.sum_le_sum hstep
  simp only [Finset.sum_add_distrib,← Finset.sum_filter] at hsum
  have hearly : ∑ t ∈ R.filter (· < T), (augmented rule a t).card ≤ ∑ t ∈ Finset.range T, (augmented rule a t).card :=
    Finset.sum_le_sum_of_subset (fun _ h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2)
  have hsm : R.filter (· ∈ small) = small := by ext t; simp [small]
  have hin : R.filter (· ∈ inc) = inc := by ext t; simp [inc]
  rw [hsm,hin] at hsum
  have he : ∑ t ∈ R, mass t = cut.card := mass_at_deadline rule a hi cut hc
  rw [he] at hsum
  exact hsum.trans (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add hearly hs) hic) _)

end GenLimit.DenseGeneration.Blocks
