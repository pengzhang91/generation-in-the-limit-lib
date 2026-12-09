import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Examples
import GenLimit.Support.Presentations

/-!
# Paper 47 proofs: shared helpers

Blueprint ids C1–C4 (`p47/02_blueprint.md`): threshold monotonicity, a
threshold for every finite collection, the two-language obstruction read
backwards, and a presentation that starts with a given finite list.
-/

namespace GenLimit.SampleComplexityNPF.Proofs

open GenLimit.Generic GenLimit.ComplexityBarriers GenLimit.SampleComplexityNPF
open scoped Classical

variable {α : Type*}

/-- C1: a larger noiseless threshold is easier. -/
theorem mGeneratable_mono {C : Generic.LanguageClass α} {m m' : ℕ} (hm : m ≤ m')
    (h : MGeneratable C m) : MGeneratable C m' := by
  obtain ⟨G, hG⟩ := h
  exact ⟨G, fun L hL X hX hc => hG L hL X hX (hm.trans hc)⟩

/-- C2: every finite collection has some noiseless threshold. -/
theorem exists_mGeneratable_of_finset [Nonempty α] (F : Finset (Set α)) :
    ∃ b, MGeneratable (F : Set (Set α)) b := by
  refine ⟨(F.powerset.sum fun S => (Support.classIntersection (S : Set (Set α))).ncard) + 1, ?_⟩
  apply mGeneratable_of_small_intersections
  intro S hS _ _
  obtain ⟨T, hTF, hTS⟩ : ∃ T : Finset (Set α), T ⊆ F ∧ (T : Set (Set α)) = S := by
    refine ⟨F.filter (· ∈ S), Finset.filter_subset _ _, ?_⟩
    ext L
    simp only [Finset.coe_filter, Set.mem_setOf_eq]
    exact ⟨fun h => h.2, fun h => ⟨hS h, h⟩⟩
  subst hTS
  have hle := Finset.single_le_sum
    (f := fun S : Finset (Set α) => (Support.classIntersection (S : Set (Set α))).ncard)
    (fun _ _ => Nat.zero_le _) (Finset.mem_powerset.mpr hTF)
  simp only at hle
  omega

/-- C3: two infinite languages without threshold `m` meet in a finite set
with at least `m` elements. -/
theorem pair_inter_of_not_mGeneratable {L₁ L₂ : Set α} (h₁ : L₁.Infinite)
    (h₂ : L₂.Infinite) {m : ℕ} (h : ¬ MGeneratable {L₁, L₂} m) :
    (L₁ ∩ L₂).Finite ∧ m ≤ (L₁ ∩ L₂).ncard := by
  haveI : Nonempty α := ⟨h₁.nonempty.some⟩
  obtain ⟨S, hS, _, hfin, hm⟩ := (not_mGeneratable_iff _ m).mp h
  have hcases : ∀ L ∈ S, L = L₁ ∨ L = L₂ := fun L hL => by
    rcases Set.mem_insert_iff.mp (hS hL) with h | h
    · exact Or.inl h
    · exact Or.inr (Set.mem_singleton_iff.mp h)
  have h1 : L₁ ∈ S := by
    by_contra h1
    apply h₂
    apply hfin.subset
    intro x hx L hL
    rcases hcases L hL with rfl | rfl
    · exact absurd hL h1
    · exact hx
  have h2 : L₂ ∈ S := by
    by_contra h2
    apply h₁
    apply hfin.subset
    intro x hx L hL
    rcases hcases L hL with rfl | rfl
    · exact hx
    · exact absurd hL h2
  have heq : Support.classIntersection S = L₁ ∩ L₂ := by
    apply Set.Subset.antisymm
    · intro x hx
      exact ⟨hx L₁ h1, hx L₂ h2⟩
    · intro x hx L hL
      rcases hcases L hL with rfl | rfl
      · exact hx.1
      · exact hx.2
  rw [heq] at hfin hm
  exact ⟨hfin, hm⟩

/-- C4: a presentation of a nonempty language that starts with a given list
of its elements. -/
theorem exists_presents_list [Countable α] {L : Set α} (l : List α) (hl : ∀ x ∈ l, x ∈ L)
    (hL : L.Nonempty) :
    ∃ stream : Generic.Stream α, Generic.Presents stream L ∧
      (fun i : Fin l.length => stream i) = l.get ∧
        ∀ x, x ∈ Generic.sample stream l.length ↔ x ∈ l := by
  have hxs : ∀ i : Fin l.length, l.get i ∈ L := fun i => hl _ (List.get_mem l i)
  refine ⟨Support.prefixThenPresentation l.get L hxs hL,
    Support.prefixThenPresentation_presents _ _ _ _, ?_, ?_⟩
  · funext i
    exact Support.prefixThenPresentation_apply_of_lt _ _ _ _ i.isLt
  · intro x
    simp only [Generic.mem_sample_iff]
    constructor
    · rintro ⟨s, hs, rfl⟩
      rw [Support.prefixThenPresentation_apply_of_lt _ _ _ _ hs]
      exact List.get_mem l ⟨s, hs⟩
    · intro hx
      obtain ⟨i, rfl⟩ := List.get_of_mem hx
      exact ⟨i, i.isLt, Support.prefixThenPresentation_apply_of_lt _ _ _ _ i.isLt⟩

end GenLimit.SampleComplexityNPF.Proofs
