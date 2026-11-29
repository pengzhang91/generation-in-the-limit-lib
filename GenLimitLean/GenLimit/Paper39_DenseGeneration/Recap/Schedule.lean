import GenLimit.Paper39_DenseGeneration.Recap.Example39
import Mathlib.Order.OrderIsoNat

/-!
# Zero density for every predetermined monotone unbounded scope

At special rounds, the adversary announces the next element outside the powers
of two. Between these rounds it presents the powers of two bijectively. By the
time of each special round the schedule has reached a language containing all
powers of two and precisely the special observations so far. The recap can
therefore only announce powers of two, even for arbitrarily slow scope growth.
-/

namespace GenLimit.DenseGeneration.Recap.Schedule

open PatientMachine PatientScope Filter
open scoped Topology Classical

private def powers : Set ℕ := Set.range (fun j : ℕ => 2^(j+1))

private theorem partition_bijection (U V : Set ℕ) (hu : U.Infinite) (hv : V.Infinite)
    (huc : Uᶜ.Infinite) (hvc : Vᶜ.Infinite) :
    ∃ a : ℕ ≃ ℕ, ∀ t, a t ∈ V ↔ t ∈ U := by
  classical
  letI := hu.to_subtype
  letI := hv.to_subtype
  letI := huc.to_subtype
  letI := hvc.to_subtype
  let f := (Nat.Subtype.orderIsoOfNat U).toEquiv.symm.trans (Nat.Subtype.orderIsoOfNat V).toEquiv
  let g := (Nat.Subtype.orderIsoOfNat Uᶜ).toEquiv.symm.trans (Nat.Subtype.orderIsoOfNat Vᶜ).toEquiv
  refine ⟨(Equiv.Set.sumCompl U).symm.trans ((Equiv.sumCongr f g).trans (Equiv.Set.sumCompl V)), ?_⟩
  intro t
  by_cases ht : t ∈ U
  · simp only [Equiv.trans_apply, Equiv.Set.sumCompl_symm_apply_of_mem ht, Equiv.sumCongr_apply,
      Sum.map_inl, Equiv.Set.sumCompl_apply_inl]
    exact iff_of_true (f ⟨t,ht⟩).property ht
  · simp only [Equiv.trans_apply, Equiv.Set.sumCompl_symm_apply_of_notMem ht, Equiv.sumCongr_apply,
      Sum.map_inr, Equiv.Set.sumCompl_apply_inr]
    exact iff_of_false (g ⟨t,ht⟩).property ht

private def slots (w : ℕ → ℕ) : ℕ → ℕ
  | 0 => 2 * (w 0 + 1)
  | i+1 => 2 * (max (slots w i) (w (i+1)) + 1)

private theorem slots_strict (w : ℕ → ℕ) : StrictMono (slots w) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [slots]
  omega

private theorem le_slot (w : ℕ → ℕ) (i : ℕ) : w i ≤ slots w i := by
  cases i <;> rw [slots] <;> omega

private theorem clocks_infinite {f : ℕ → ℕ} (h : ∀ i, ∃ k, f i = 2*k) :
    (Set.range f)ᶜ.Infinite := by
  apply (Set.infinite_range_of_injective
    (show Function.Injective (fun i : ℕ => 2*i+1) by intro i j he; dsimp at he; omega)).mono
  rintro x ⟨i,rfl⟩ ⟨j,hj⟩
  obtain ⟨k,hk⟩ := h j
  change f j = 2*i+1 at hj
  omega

private def family (a slot : ℕ → ℕ) : LanguageFamily
  | 0 => powers
  | 1 => Set.univ
  | i+2 => powers ∪ {x | ∃ j ≤ i, a (slot j) = x}

private theorem powers_infinite : powers.Infinite :=
  Set.infinite_range_of_injective (by
    intro i j h
    exact Nat.add_right_cancel ((Nat.pow_right_injective (by decide : 1 < 2)) h))

private noncomputable def oracle (a slot : ℕ → ℕ) : OracleFamily := by
  classical
  refine ⟨family a slot, ?_, fun i x => decide (x ∈ family a slot i), by simp⟩
  rintro (_ | _ | i)
  · exact powers_infinite
  · exact Set.infinite_univ
  · exact powers_infinite.mono Set.subset_union_left

private theorem outputs_in_powers (scope slot : ℕ → ℕ) (a : ℕ ≃ ℕ)
    (hm : Monotone scope) (hi : StrictMono slot)
    (hs : ∀ i, i+3 ≤ scope (slot i)) (ha : ∀ t, a t ∉ powers ↔ t ∈ Set.range slot)
    (t : ℕ) : scheduledOutput scope (oracle a slot) a t ∈ powers := by
  let C := family a slot
  let O := oracle a slot
  let f := scheduledFocus scope C a t
  let y := scheduledOutput scope O a t
  have hy : Available C a (t+1) (scheduledUsed scope O a t) f y :=
    leastAvailable_spec _ _ _ _ _ _
  have hfocus (i : ℕ) (hisc : i < scope t) (hc : RecursiveCritical C a (t+1) i) :
      C f ⊆ C i :=
    focus_subset_target (highestCritical_isFocus
      ⟨i, mem_criticalIndices.mpr ⟨hisc,hc⟩⟩) hisc hc
  have hn : ∃ i, t < slot i := ⟨t+1, Nat.lt_of_lt_of_le (Nat.lt_succ_self t) (hi.id_le _)⟩
  let k := Nat.find hn
  have hnext : t < slot k := Nat.find_spec hn
  have hearlier {j : ℕ} (hj : j < k) : slot j ≤ t := Nat.le_of_not_gt (Nat.find_min hn hj)
  have hobs {u : ℕ} (hut : u ≤ t) (hu : a u ∉ powers) : ∃ j < k, slot j = u := by
    obtain ⟨j,hj⟩ := (ha u).mp hu
    refine ⟨j,?_,hj⟩
    by_contra! hh
    have := hi.monotone hh
    omega
  cases hk : k with
  | zero =>
    have hc : RecursiveCritical C a (t+1) 0 := by
      rw [RecursiveCritical]
      intro x hx
      obtain ⟨u,hu,rfl⟩ := mem_sample_iff.mp hx
      change a u ∈ powers
      by_contra h
      obtain ⟨j,hj,_⟩ := hobs (by omega) h
      omega
    by_cases hsize : 0 < scope t
    · exact hfocus 0 hsize hc hy.1
    · have he : f = 0 := by
        simp [f, scheduledFocus, highestCritical, criticalIndices, Support.greatestCandidateWithFallback, show scope t = 0 by omega]
      exact (he ▸ hy.1 : y ∈ C 0)
  | succ i =>
    have htime : slot i ≤ t := hearlier (by omega)
    have hmem : a (slot i) ∈ sample a (t+1) := value_mem_sample (by omega)
    have hnot : a (slot i) ∉ powers := (ha _).mpr ⟨i,rfl⟩
    have hc : RecursiveCritical C a (t+1) (i+2) := by
      rw [RecursiveCritical]
      constructor
      · intro x hx
        obtain ⟨u,hu,rfl⟩ := mem_sample_iff.mp hx
        by_cases h : a u ∈ powers
        · exact Or.inl h
        · obtain ⟨j,hj,he⟩ := hobs (by omega) h
          exact Or.inr ⟨j,by omega,congrArg a he⟩
      · intro j hj hcrit
        have hmj := recursiveCritical_consistent hcrit hmem
        rcases j with _ | _ | j
        · exact (hnot hmj).elim
        · exact Set.subset_univ _
        · rcases hmj with h | ⟨v,hv,he⟩
          · exact (hnot h).elim
          · have := hi.injective (a.injective he)
            omega
    have hin := hfocus (i+2) (by have := (hs i).trans (hm htime); omega) hc hy.1
    rcases hin with hyP | ⟨j,hj,he⟩
    · exact hyP
    · exact (hy.2.1 (he ▸ value_mem_sample (by have := hi.monotone hj; omega))).elim

private theorem sparse_density {D : Set ℕ} (hD : D ⊆ powers) :
    relativeLowerDensity D Set.univ Set.infinite_univ = 0 := by
  have hcount (n : ℕ) : prefixCount D n ≤ Nat.log2 n + 1 := by
    apply (prefixCount_mono hD n).trans
    have h := Example39.output_prefix_le_log n
    rwa [Example39.generatorFirst_eq_range] at h
  rw [relativeLowerDensity_eq_liminf _ _ _ (Set.subset_univ _)]
  simp only [prefixCount, prefixFinset, Set.mem_univ, Finset.filter_true, Finset.card_range]
  apply Tendsto.liminf_eq
  have hzero : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => ((Nat.log2 n : ℝ) + 1) / n) atTop (𝓝 0) := by
    simpa only [add_div, zero_add] using GenLimit.tendsto_natLog2_div.add hzero
  apply squeeze_zero (fun _ => by positivity) _ hlog
  intro n
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast hcount n

/-- The observation following Example 3.9. Every predetermined monotone
unbounded scope has an indexed infinite-language family and a repetition-free
full presentation on which the scheduled KM recap has zero lower density. -/
theorem zero_density_of_schedule (scope : ℕ → ℕ) (hm : Monotone scope)
    (hu : ∀ n, ∃ t, n ≤ scope t) :
    ∃ (O : OracleFamily) (a : ℕ → ℕ), O.language 1 = Set.univ ∧ Function.Bijective a ∧
      Presents a (O.language 1) ∧
      relativeLowerDensity (GeneratorFirst a (scheduledOutput scope O a) ∩ O.language 1)
        (O.language 1) (O.infinite' 1) = 0 := by
  classical
  let w (i : ℕ) := Nat.find (hu (i+3))
  let slot := slots w
  have hs : StrictMono slot := slots_strict w
  have hsc (i : ℕ) : i+3 ≤ scope (slot i) :=
    (Nat.find_spec (hu (i+3))).trans (hm (le_slot w i))
  have huc : (Set.range slot)ᶜ.Infinite := by
    apply clocks_infinite
    rintro (_ | i) <;> exact ⟨_,rfl⟩
  have hpc : powersᶜ.Infinite := by
    apply clocks_infinite
    intro i
    exact ⟨2^i, by rw [pow_succ, Nat.mul_comm]⟩
  obtain ⟨a,ha⟩ := partition_bijection (Set.range slot) powersᶜ
    (Set.infinite_range_of_injective hs.injective) hpc huc (by simpa using powers_infinite)
  let O := oracle a slot
  refine ⟨O,a,rfl,a.bijective,?_,?_⟩
  · exact Set.range_eq_univ.mpr a.surjective
  · have hD : GeneratorFirst a (scheduledOutput scope O a) ⊆ powers := by
      rintro y ⟨t,rfl,_⟩
      exact outputs_in_powers scope slot a hm hs hsc ha t
    change relativeLowerDensity (_ ∩ Set.univ) Set.univ _ = 0
    rw [Set.inter_univ]
    exact sparse_density hD

end GenLimit.DenseGeneration.Recap.Schedule
