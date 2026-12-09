import GenLimit.FiniteWitness.Width.CoverConditions

/-!
# Classes on disjoint universes

Two classes placed on the two sides of `α ⊕ β` never interact once every witness is nonempty:
an active target on one side forces the sample into that side. Validity and bounded witnesses
therefore combine. Conversely, each cover condition on the combined class restricts to each
side by pulling layers back along the injections.
-/

namespace GenLimit.FiniteWitness

variable {α β : Type*}

/-- The class obtained by placing `H₁` on the left and `H₂` on the right of `α ⊕ β`. -/
def sumClass (H₁ : Set (Set α)) (H₂ : Set (Set β)) : Set (Set (α ⊕ β)) :=
  Set.image Sum.inl '' H₁ ∪ Set.image Sum.inr '' H₂

/-- Transport witnesses from each side. -/
noncomputable def sumAssignment (H₁ : Set (Set α)) (H₂ : Set (Set β))
    (T₁ : Set α → Finset α) (T₂ : Set β → Finset β) (M : Set (α ⊕ β)) : Finset (α ⊕ β) := by
  classical
  exact if h : ∃ L ∈ H₁, M = Sum.inl '' L then (T₁ h.choose).map Function.Embedding.inl
    else if h' : ∃ L ∈ H₂, M = Sum.inr '' L then (T₂ h'.choose).map Function.Embedding.inr
    else ∅

theorem image_inl_ne_image_inr {L : Set α} {L' : Set β} (hL : L.Nonempty) :
    (Sum.inl '' L : Set (α ⊕ β)) ≠ Sum.inr '' L' := by
  intro h
  obtain ⟨a, ha⟩ := hL
  have hmem : (Sum.inl a : α ⊕ β) ∈ Sum.inr '' L' := h ▸ ⟨a, ha, rfl⟩
  obtain ⟨b, _, hb⟩ := hmem
  exact Sum.inr_ne_inl hb

theorem sumAssignment_inl {H₁ : Set (Set α)} {H₂ : Set (Set β)} {T₁ : Set α → Finset α}
    {T₂ : Set β → Finset β} {L : Set α} (hL : L ∈ H₁) :
    sumAssignment H₁ H₂ T₁ T₂ (Sum.inl '' L) = (T₁ L).map Function.Embedding.inl := by
  classical
  have h : ∃ L' ∈ H₁, (Sum.inl '' L : Set (α ⊕ β)) = Sum.inl '' L' := ⟨L, hL, rfl⟩
  have hc : h.choose = L :=
    (Set.image_injective.mpr Sum.inl_injective h.choose_spec.2).symm
  simp only [sumAssignment, dif_pos h, hc]

theorem sumAssignment_inr {H₁ : Set (Set α)} {H₂ : Set (Set β)} {T₁ : Set α → Finset α}
    {T₂ : Set β → Finset β} (hUUS₁ : Generic.UUS H₁) {L : Set β} (hL : L ∈ H₂) :
    sumAssignment H₁ H₂ T₁ T₂ (Sum.inr '' L) = (T₂ L).map Function.Embedding.inr := by
  classical
  have hn : ¬ ∃ L' ∈ H₁, (Sum.inr '' L : Set (α ⊕ β)) = Sum.inl '' L' := by
    rintro ⟨L', hL', h⟩
    exact image_inl_ne_image_inr (hUUS₁ L' hL').nonempty h.symm
  have h : ∃ L' ∈ H₂, (Sum.inr '' L : Set (α ⊕ β)) = Sum.inr '' L' := ⟨L, hL, rfl⟩
  have hc : h.choose = L :=
    (Set.image_injective.mpr Sum.inr_injective h.choose_spec.2).symm
  simp only [sumAssignment, dif_neg hn, dif_pos h, hc]

/-- On one side, activity in the combined class is activity at the pulled-back sample. -/
theorem active_inl_iff {H₁ : Set (Set α)} {H₂ : Set (Set β)} {T₁ : Set α → Finset α}
    {T₂ : Set β → Finset β} {L : Set α} (hL : L ∈ H₁) {S : Finset (α ⊕ β)} :
    Sum.inl '' L ∈ active (sumClass H₁ H₂) (sumAssignment H₁ H₂ T₁ T₂) S ↔
      L ∈ active H₁ T₁ (S.preimage Sum.inl Sum.inl_injective.injOn) ∧
        (↑S : Set (α ⊕ β)) ⊆ Set.range Sum.inl := by
  classical
  simp only [active, Set.mem_setOf_eq, sumAssignment_inl hL]
  constructor
  · rintro ⟨_, hT, hS⟩
    refine ⟨⟨hL, ?_, ?_⟩, ?_⟩
    · intro a ha
      exact Finset.mem_preimage.mpr (hT (Finset.mem_map_of_mem _ ha))
    · intro a ha
      obtain ⟨a', ha', h⟩ := hS (Finset.mem_preimage.mp ha)
      exact Sum.inl_injective h ▸ ha'
    · intro x hx
      obtain ⟨a, _, rfl⟩ := hS hx
      exact ⟨a, rfl⟩
  · rintro ⟨⟨_, hT, hS⟩, hrange⟩
    refine ⟨Or.inl ⟨L, hL, rfl⟩, ?_, ?_⟩
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_preimage.mp (hT ha)
    · intro x hx
      obtain ⟨a, rfl⟩ := hrange hx
      exact ⟨a, hS (Finset.mem_preimage.mpr hx), rfl⟩

theorem active_inr_iff {H₁ : Set (Set α)} {H₂ : Set (Set β)} {T₁ : Set α → Finset α}
    {T₂ : Set β → Finset β} (hUUS₁ : Generic.UUS H₁) {L : Set β} (hL : L ∈ H₂)
    {S : Finset (α ⊕ β)} :
    Sum.inr '' L ∈ active (sumClass H₁ H₂) (sumAssignment H₁ H₂ T₁ T₂) S ↔
      L ∈ active H₂ T₂ (S.preimage Sum.inr Sum.inr_injective.injOn) ∧
        (↑S : Set (α ⊕ β)) ⊆ Set.range Sum.inr := by
  classical
  simp only [active, Set.mem_setOf_eq, sumAssignment_inr hUUS₁ hL]
  constructor
  · rintro ⟨_, hT, hS⟩
    refine ⟨⟨hL, ?_, ?_⟩, ?_⟩
    · intro b hb
      exact Finset.mem_preimage.mpr (hT (Finset.mem_map_of_mem _ hb))
    · intro b hb
      obtain ⟨b', hb', h⟩ := hS (Finset.mem_preimage.mp hb)
      exact Sum.inr_injective h ▸ hb'
    · intro x hx
      obtain ⟨b, _, rfl⟩ := hS hx
      exact ⟨b, rfl⟩
  · rintro ⟨⟨_, hT, hS⟩, hrange⟩
    refine ⟨Or.inr ⟨L, hL, rfl⟩, ?_, ?_⟩
    · intro x hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_preimage.mp (hT hb)
    · intro x hx
      obtain ⟨b, rfl⟩ := hrange hx
      exact ⟨b, hS (Finset.mem_preimage.mpr hx), rfl⟩

/-- Valid assignments with nonempty witnesses combine on disjoint universes. -/
theorem Valid.sum {H₁ : Set (Set α)} {H₂ : Set (Set β)} {T₁ : Set α → Finset α}
    {T₂ : Set β → Finset β} (h₁ : Valid H₁ T₁) (h₂ : Valid H₂ T₂)
    (hUUS₁ : Generic.UUS H₁) (hne₁ : ∀ L ∈ H₁, (T₁ L).Nonempty)
    (hne₂ : ∀ L ∈ H₂, (T₂ L).Nonempty) :
    Valid (sumClass H₁ H₂) (sumAssignment H₁ H₂ T₁ T₂) := by
  classical
  refine ⟨?_, ?_⟩
  · rintro M (⟨L, hL, rfl⟩ | ⟨L, hL, rfl⟩)
    · rw [sumAssignment_inl hL]
      intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      exact ⟨a, h₁.1 L hL ha, rfl⟩
    · rw [sumAssignment_inr hUUS₁ hL]
      intro x hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hx
      exact ⟨b, h₂.1 L hL hb, rfl⟩
  · rintro S ⟨M, hM⟩
    rcases hM.1 with ⟨L, hL, rfl⟩ | ⟨L, hL, rfl⟩
    · obtain ⟨hL₁, hrange⟩ := (active_inl_iff hL).mp hM
      apply ((h₁.2 _ ⟨L, hL₁⟩).image Sum.inl_injective.injOn).mono
      rintro _ ⟨a, ha, rfl⟩ M' hM'
      rcases hM'.1 with ⟨L', hL', rfl⟩ | ⟨L', hL', rfl⟩
      · exact ⟨a, ha L' ((active_inl_iff hL').mp hM').1, rfl⟩
      · obtain ⟨b, hb⟩ := hne₂ L' hL'
        have hx : Sum.inr b ∈ (↑S : Set (α ⊕ β)) := by
          have hT := hM'.2.1
          rw [sumAssignment_inr hUUS₁ hL'] at hT
          exact hT (Finset.mem_map_of_mem _ hb)
        obtain ⟨a', ha'⟩ := hrange hx
        exact absurd ha' Sum.inl_ne_inr
    · obtain ⟨hL₂, hrange⟩ := (active_inr_iff hUUS₁ hL).mp hM
      apply ((h₂.2 _ ⟨L, hL₂⟩).image Sum.inr_injective.injOn).mono
      rintro _ ⟨b, hb, rfl⟩ M' hM'
      rcases hM'.1 with ⟨L', hL', rfl⟩ | ⟨L', hL', rfl⟩
      · obtain ⟨a, ha⟩ := hne₁ L' hL'
        have hx : Sum.inl a ∈ (↑S : Set (α ⊕ β)) := by
          have hT := hM'.2.1
          rw [sumAssignment_inl hL'] at hT
          exact hT (Finset.mem_map_of_mem _ ha)
        obtain ⟨b', hb'⟩ := hrange hx
        exact absurd hb' Sum.inr_ne_inl
      · exact ⟨b, hb L' ((active_inr_iff hUUS₁ hL').mp hM').1, rfl⟩

/-- An increasing EUC cover of the combined class restricts to the left side. -/
theorem HasIncreasingEUCCover.sum_left {H₁ : Set (Set α)} {H₂ : Set (Set β)}
    (h : HasIncreasingEUCCover (sumClass H₁ H₂)) :
    ∃ K : ℕ → Set (Set α), Monotone K ∧ H₁ ⊆ ⋃ n, K n ∧
      ∀ n, EventuallyUnboundedClosure (K n) := by
  obtain ⟨K, hmono, hcover, hEUC⟩ := h
  refine ⟨fun n => {L | Sum.inl '' L ∈ K n}, fun m n hmn L hL => hmono hmn hL, ?_,
    fun n => (hEUC n).preimage_image Sum.inl_injective⟩
  intro L hL
  have hmem : (Sum.inl '' L : Set (α ⊕ β)) ∈ ⋃ n, K n := hcover ▸ Or.inl ⟨L, hL, rfl⟩
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hmem
  exact Set.mem_iUnion.mpr ⟨n, hn⟩

/-- A finite EUC union covering the combined class restricts to the right side. -/
theorem IsFiniteEUCUnion.sum_right {H₁ : Set (Set α)} {H₂ : Set (Set β)}
    (h : IsFiniteEUCUnion (sumClass H₁ H₂)) :
    ∃ k, ∃ K : Fin k → Set (Set β), H₂ ⊆ ⋃ i, K i ∧ ∀ i, EventuallyUnboundedClosure (K i) := by
  obtain ⟨k, K, hcover, hEUC⟩ := h
  refine ⟨k, fun i => {L | Sum.inr '' L ∈ K i}, ?_,
    fun i => (hEUC i).preimage_image Sum.inr_injective⟩
  intro L hL
  have hmem : (Sum.inr '' L : Set (α ⊕ β)) ∈ ⋃ i, K i := hcover ▸ Or.inr ⟨L, hL, rfl⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmem
  exact Set.mem_iUnion.mpr ⟨i, hi⟩

theorem sumClass_uus {H₁ : Set (Set α)} {H₂ : Set (Set β)} (h₁ : Generic.UUS H₁)
    (h₂ : Generic.UUS H₂) : Generic.UUS (sumClass H₁ H₂) := by
  rintro M (⟨L, hL, rfl⟩ | ⟨L, hL, rfl⟩)
  · exact (h₁ L hL).image Sum.inl_injective.injOn
  · exact (h₂ L hL).image Sum.inr_injective.injOn

/-- A left and a right target are disjoint, so a class with members on both sides has empty
full intersection. -/
theorem sumClass_core_empty {H₁ : Set (Set α)} {H₂ : Set (Set β)} {L : Set α} {L' : Set β}
    (hL : L ∈ H₁) (hL' : L' ∈ H₂) : ⋂₀ sumClass H₁ H₂ = ∅ := by
  ext x
  simp only [Set.mem_sInter, Set.mem_empty_iff_false, iff_false]
  intro hx
  obtain ⟨a, _, rfl⟩ := hx _ (Or.inl ⟨L, hL, rfl⟩)
  obtain ⟨b, _, hb⟩ := hx _ (Or.inr ⟨L', hL', rfl⟩)
  exact Sum.inr_ne_inl hb

end GenLimit.FiniteWitness
