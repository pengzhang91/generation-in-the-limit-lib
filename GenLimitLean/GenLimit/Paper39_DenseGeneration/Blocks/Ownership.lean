import GenLimit.Paper39_DenseGeneration.Blocks.Responses

/-!
# The disjoint partition by blocks and triggers

Index blocks by their creation rounds. Empty rounds contribute the empty
set. The sets augmented by their optional triggers cover every observation;
on a repetition-free presentation their intersections with the target form
a disjoint partition. These facts allow finite summation on any target prefix.
-/

namespace GenLimit.DenseGeneration.Blocks

open scoped Classical

variable {O : OracleFamily} (rule : Rule O) (a : ℕ → ℕ)

noncomputable def blockSet (t : ℕ) : Finset ℕ :=
  match (play rule a t).newBlock with
  | none => ∅
  | some B => B.flatten.toFinset

noncomputable def augmented (t : ℕ) : Finset ℕ :=
  match (play rule a t).newBlock with
  | none => ∅
  | some B => withTrigger rule a t B.flatten.toFinset

noncomputable def prior (t : ℕ) := reserved (run rule a t).blocks

theorem prior_succ (t : ℕ) : prior rule a (t+1) = blockSet rule a t ∪ prior rule a t := by
  unfold prior blockSet
  rw [blocks_step]
  cases (play rule a t).newBlock <;> simp [reserved_cons]

theorem prior_mono : Monotone (prior rule a) :=
  monotone_nat_of_le_succ fun t => prior_succ rule a t ▸ Finset.subset_union_right

theorem used_subset_prior (t : ℕ) : (run rule a t).used ⊆ prior rule a t := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    change insert (output rule a t) (run rule a t).used ⊆ _
    rw [prior_succ]
    apply Finset.insert_subset_iff.mpr ⟨?_,ih.trans Finset.subset_union_right⟩
    have h := (step_spec rule a t).2
    cases he : (play rule a t).newBlock with
    | none => rw [he] at h; exact Finset.mem_union_right _ h
    | some B => rw [he] at h; exact Finset.mem_union_left _ (by simpa [blockSet,he,output] using h.1)

theorem bannedAt_eq (t : ℕ) : bannedAt rule a t = sample a (t+1) ∪ prior rule a t := by
  ext x
  simp only [bannedAt,Finset.mem_union]
  have h : x ∈ (run rule a t).used → x ∈ prior rule a t := fun hx => used_subset_prior rule a t hx
  change (_ ∨ _) ∨ x ∈ prior rule a t ↔ _ ∨ _
  tauto

theorem block_eligible (t : ℕ) {x : ℕ} (hx : x ∈ blockSet rule a t) :
    x ∈ eligibleAt rule a t := by
  cases he : (play rule a t).newBlock with
  | none => simp [blockSet,he] at hx
  | some B => exact created_eligible rule a he (by simpa [blockSet,he] using hx)

theorem block_subset_augmented (t : ℕ) : blockSet rule a t ⊆ augmented rule a t := by
  unfold blockSet augmented
  cases (play rule a t).newBlock with
  | none => rfl
  | some B => exact subset_withTrigger _ _ _ _

theorem augmented_subset (t : ℕ) : augmented rule a t ⊆ insert (a t) (blockSet rule a t) := by
  unfold blockSet augmented
  cases (play rule a t).newBlock <;> simp [withTrigger]
  split <;> simp

theorem augmented_not_prior (t : ℕ) {x : ℕ} (hx : x ∈ augmented rule a t) :
    x ∉ prior rule a t := by
  have hb {y : ℕ} (hy : y ∈ blockSet rule a t) : y ∉ prior rule a t := by
    have h := (block_eligible rule a t hy).2
    rw [bannedAt_eq] at h
    exact fun hp => h (Finset.mem_union_right _ hp)
  by_cases hy : x ∈ blockSet rule a t
  · exact hb hy
  cases he : (play rule a t).newBlock with
  | none => simp [augmented,he] at hx
  | some B =>
    have hB : x ∉ B.flatten.toFinset := by simpa [blockSet,he] using hy
    by_cases h : a t ∈ prior rule a t
    · change a t ∈ reserved (run rule a t).blocks at h
      exact (hB (by simpa only [augmented,he,withTrigger,if_pos h] using hx)).elim
    · have heq : x = a t := ((Finset.mem_insert.mp (augmented_subset rule a t hx)).resolve_right hy)
      exact heq ▸ h

theorem later_point_free {t u x : ℕ} (htu : t < u) (hi : Function.Injective a)
    (hx : x ∈ augmented rule a u) :
    x ∉ bannedAt rule a t ∧ x ∉ blockSet rule a t := by
  have hprior := augmented_not_prior rule a u hx
  have hpre : x ∉ prior rule a (t+1) := fun h => hprior (prior_mono rule a htu h)
  rw [prior_succ] at hpre
  have hsam : x ∉ sample a (t+1) := by
    by_cases hb : x ∈ blockSet rule a u
    · have h := (block_eligible rule a u hb).2
      rw [bannedAt_eq] at h
      exact fun hm => h (Finset.mem_union_left _ (sample_mono (by omega : t+1 ≤ u+1) hm))
    · have heq := (Finset.mem_insert.mp (augmented_subset rule a u hx)).resolve_right hb
      rintro hm
      obtain ⟨v,hv,hv'⟩ := mem_sample_iff.mp hm
      have := hi (hv'.trans heq)
      omega
  rw [bannedAt_eq]
  exact ⟨fun h => (Finset.mem_union.mp h).elim hsam (fun hp => hpre (Finset.mem_union_right _ hp)),
    fun h => hpre (Finset.mem_union_left _ h)⟩

theorem augmented_disjoint (hi : Function.Injective a) :
    Pairwise (fun t u => Disjoint (augmented rule a t) (augmented rule a u)) := by
  suffices h : ∀ t u, t < u → Disjoint (augmented rule a t) (augmented rule a u) by
    intro t u hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact h t u hl
    · exact (h u t hl).symm
  intro t u htu
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨hn,hb⟩ := later_point_free rule a htu hi hy
  rcases Finset.mem_insert.mp (augmented_subset rule a t hx) with rfl | h
  · rw [bannedAt_eq] at hn
    exact hn (Finset.mem_union_left _ (value_mem_sample (by omega)))
  · exact hb h

theorem augmented_in_focus (hOn : PatientMachine.OnModel O a) {t x : ℕ} (hx : x ∈ augmented rule a t) :
    x ∈ O.language (decision rule a t).focus := by
  rcases Finset.mem_insert.mp (augmented_subset rule a t hx) with he | hb
  · have h := (focus_ok O a (tick rule a) hOn (t+1)).2.1
    rw [← scopeState_eq rule a] at h
    exact he ▸ recursiveCritical_consistent h (value_mem_sample (by omega))
  · exact (block_eligible rule a t hb).1

private theorem create_of_unreserved {t : ℕ} (hx : a t ∉ prior rule a t) :
    (play rule a t).newBlock.isSome := by
  have hn : reply (run rule a t).blocks (a t) (sample a (t+1) ∪ (run rule a t).used) = none := by
    apply List.find?_eq_none.mpr
    intro y hy
    obtain ⟨g,hg,_⟩ := List.mem_flatten.mp hy
    obtain ⟨hg',hx'⟩ := List.mem_filter.mp hg
    have hm : a t ∈ g := by simpa using hx'
    exact (hx (List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨g,hg',hm⟩))).elim
  simp [play,move,hn]

theorem covered (t : ℕ) : ∃ u ≤ t, a t ∈ augmented rule a u := by
  by_cases h : a t ∈ prior rule a t
  · have hprev (v : ℕ) (hv : a t ∈ prior rule a v) : ∃ u < v, a t ∈ blockSet rule a u := by
      induction v with
      | zero => simp [prior,reserved,run] at hv
      | succ v ih =>
        rw [prior_succ] at hv
        rcases Finset.mem_union.mp hv with h | h
        · exact ⟨v,Nat.lt_succ_self _,h⟩
        · obtain ⟨u,hu,hm⟩ := ih h
          exact ⟨u,by omega,hm⟩
    obtain ⟨u,hu,hx⟩ := hprev t h
    exact ⟨u,hu.le,block_subset_augmented rule a u hx⟩
  · refine ⟨t,le_rfl,?_⟩
    obtain ⟨B,hB⟩ := Option.isSome_iff_exists.mp (create_of_unreserved rule a h)
    change a t ∉ reserved (run rule a t).blocks at h
    simp [augmented,hB,withTrigger,h]

end GenLimit.DenseGeneration.Blocks
