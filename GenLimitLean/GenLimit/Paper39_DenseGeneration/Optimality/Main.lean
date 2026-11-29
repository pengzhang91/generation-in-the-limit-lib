import GenLimit.Paper39_DenseGeneration.Optimality.Adaptive

/-!
# Optimality in Theorem 3.15

The hard target is the full natural-number universe. The sparse adaptive
adversary is a permutation, even for generators with repeated or invalid
outputs. Ordinary generator-owned points have distinct smaller adversary-owned
partners. Catch-up credits contribute at most `log₂ n + 1` points to a prefix.
-/

namespace GenLimit.DenseGeneration.Optimality

open Filter
open scoped Topology

noncomputable def label (g : Generator) (x : ℕ) : ℕ := Nat.log2 (firstOutput g x) - 1

theorem label_eq {g : Generator} {x k : ℕ} (hk : firstOutput g x = 2 ^ (k + 1)) :
    label g x = k := by
  simp only [label, hk, Nat.log2_eq_log_two, Nat.log_pow (by omega : 1 < 2),
    Nat.add_sub_cancel]

theorem firstOutput_eq_pow {g : Generator} {x : ℕ} (hx : Catchup (firstOutput g x)) :
    firstOutput g x = 2 ^ (label g x + 1) := by
  obtain ⟨k, hk⟩ := hx
  rw [label_eq hk]
  exact hk

noncomputable def credits (g : Generator) (n : ℕ) : Finset ℕ :=
  PatientScope.prefixFinset (GeneratorFirst (adversary g) (output g)) n

noncomputable def exceptions (g : Generator) (n : ℕ) : Finset ℕ := by
  classical
  exact (credits g n).filter fun x => Catchup (firstOutput g x)

noncomputable def paired (g : Generator) (n : ℕ) : Finset ℕ :=
  credits g n \ exceptions g n

noncomputable def partner (g : Generator) (x : ℕ) : ℕ := adversary g (firstOutput g x)

theorem exceptions_card_le (g : Generator) (n : ℕ) :
    (exceptions g n).card ≤ Nat.log2 n + 1 := by
  classical
  have hmap : Set.MapsTo (label g) (exceptions g n) (Finset.range (Nat.log2 n + 1)) := by
    intro x hx
    obtain ⟨hxcredit, hxcatch⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxn, hxowned⟩ := PatientScope.mem_prefixFinset.mp hxcredit
    have hpow := catchup_index_le_owned hxowned (firstOutput_eq_pow hxcatch)
    have hlog : label g x ≤ Nat.log2 n := by
      rw [Nat.log2_eq_log_two]
      exact Nat.le_log_of_pow_le (by omega) (by omega)
    exact Finset.mem_range.mpr (by omega)
  have hinj : Set.InjOn (label g) (exceptions g n) := by
    intro x hx y hy hxy
    obtain ⟨hxcredit, hxcatch⟩ := Finset.mem_filter.mp hx
    obtain ⟨hycredit, hycatch⟩ := Finset.mem_filter.mp hy
    have hqx := (firstOutput_data (PatientScope.mem_prefixFinset.mp hxcredit).2).1
    have hqy := (firstOutput_data (PatientScope.mem_prefixFinset.mp hycredit).2).1
    have htime : firstOutput g x = firstOutput g y := by
      rw [firstOutput_eq_pow hxcatch, firstOutput_eq_pow hycatch, hxy]
    exact hqx.symm.trans ((congrArg (output g) htime).trans hqy)
  simpa only [Finset.card_range] using Finset.card_le_card_of_injOn _ hmap hinj

theorem paired_data {g : Generator} {n x : ℕ} (hx : x ∈ paired g n) :
    x < n ∧ x ∈ GeneratorFirst (adversary g) (output g) ∧
      ¬ Catchup (firstOutput g x) := by
  classical
  obtain ⟨hxcredit, hxex⟩ := Finset.mem_sdiff.mp hx
  have hxdata := PatientScope.mem_prefixFinset.mp hxcredit
  refine ⟨hxdata.1, hxdata.2, fun hcatch => ?_⟩
  exact hxex (Finset.mem_filter.mpr ⟨hxcredit, hcatch⟩)

theorem partner_lt {g : Generator} {n x : ℕ} (hx : x ∈ paired g n) : partner g x < x := by
  obtain ⟨_, hxowned, hxordinary⟩ := paired_data hx
  obtain ⟨_, hmin, hfirst⟩ := firstOutput_data hxowned
  exact ordinary_le_owned hmin hfirst le_rfl hxordinary

theorem partner_not_owned {g : Generator} {n x : ℕ} (hx : x ∈ paired g n) :
    partner g x ∉ GeneratorFirst (adversary g) (output g) := by
  obtain ⟨_, hxowned, hxordinary⟩ := paired_data hx
  obtain ⟨_, _, hfirst⟩ := firstOutput_data hxowned
  have hnotout : partner g x ∉ (run g (firstOutput g x)).outputs.toFinset := by
    classical
    have hf := leastMissing_not_mem
      ((run g (firstOutput g x)).observations.toFinset ∪
        (run g (firstOutput g x)).outputs.toFinset)
    change adversary g (firstOutput g x) ∉ _
    simpa only [adversary, announcement, if_neg hxordinary] using
      (fun hh => hf (Finset.mem_union_right _ hh))
  rintro ⟨t, ht, hnovel⟩
  by_cases hlt : t < firstOutput g x
  · exact hnotout (mem_outputs.mpr ⟨t, hlt, ht⟩)
  · exact hnovel (firstOutput g x) (Nat.le_of_not_gt hlt) rfl

theorem partner_injective (g : Generator) (n : ℕ) : Set.InjOn (partner g) (paired g n) := by
  intro x hx y hy hxy
  have htime := adversary_injective g hxy
  have hxspec := (firstOutput_data (paired_data hx).2.1).1
  have hyspec := (firstOutput_data (paired_data hy).2.1).1
  exact hxspec.symm.trans ((congrArg (output g) htime).trans hyspec)

/-- The finite counting version of Section 2's greedy adversary argument. -/
theorem finite_upper_bound (g : Generator) (n : ℕ) :
    2 * (credits g n).card ≤ n + 2 * (Nat.log2 n + 1) := by
  classical
  apply TurnTaking.finite_upper_bound (prefixSet := Finset.range n)
    (credited := credits g n) (paired := paired g n) (exceptions := exceptions g n)
    (partner g) (by simp)
  · intro x hx
    exact Finset.mem_range.mpr (PatientScope.mem_prefixFinset.mp hx).1
  · intro x hx
    by_cases hex : x ∈ exceptions g n
    · exact Finset.mem_union_right _ hex
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hex⟩)
  · exact Finset.sdiff_subset
  · exact exceptions_card_le g n
  · intro x hx
    exact Finset.mem_range.mpr (lt_trans (partner_lt hx) (paired_data hx).1)
  · intro x hx hcredit
    exact partner_not_owned hx (PatientScope.mem_prefixFinset.mp hcredit).2
  · exact partner_injective g n

/-- Section 2 / Theorem 3.15 optimality: every deterministic generator has
an adaptive, duplicate-free exact presentation of `ℕ` on which its lower
density is at most one half. -/
theorem deterministic_upper_bound (g : Generator) :
    Function.Injective (adversary g) ∧ Presents (adversary g) Set.univ ∧
      PatientScope.relativeLowerDensity (GeneratorFirst (adversary g) (output g))
        Set.univ Set.infinite_univ ≤ (1 / 2 : ℝ) := by
  refine ⟨adversary_injective g, presents g, ?_⟩
  rw [PatientScope.relativeLowerDensity_eq_liminf _ _ _ (Set.subset_univ _)]
  simp only [PatientScope.prefixCount, PatientScope.prefixFinset, Set.mem_univ,
    Finset.filter_true, Finset.card_range]
  change liminf (fun n : ℕ => ((credits g n).card : ℝ) / (n : ℝ)) atTop ≤ _
  let upper : ℕ → ℝ := fun n => (1 / 2 : ℝ) + ((Nat.log2 n + 1 : ℕ) : ℝ) / (n : ℝ)
  have hupper : Tendsto upper atTop (𝓝 (1 / 2 : ℝ)) := by
    simpa only [upper, Nat.add_comm, add_zero] using
      (tendsto_const_nhds.add (GenLimit.tendsto_countingError_div 1))
  have hcompare : ∀ᶠ n : ℕ in atTop, ((credits g n).card : ℝ) / (n : ℝ) ≤ upper n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hcount : (2 : ℝ) * (credits g n).card ≤
        (n : ℝ) + 2 * ((Nat.log2 n + 1 : ℕ) : ℝ) := by
      exact_mod_cast finite_upper_bound g n
    dsimp only [upper]
    rw [div_le_iff₀ hnR]
    field_simp
    linarith
  calc
    _ ≤ liminf upper atTop := liminf_le_liminf hcompare
      (isBoundedUnder_of ⟨0, fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩)
      hupper.isCoboundedUnder_ge
    _ = _ := hupper.liminf_eq

end GenLimit.DenseGeneration.Optimality
