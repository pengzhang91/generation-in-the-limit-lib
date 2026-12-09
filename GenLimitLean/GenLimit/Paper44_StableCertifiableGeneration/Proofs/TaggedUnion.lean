import GenLimit.Paper44_StableCertifiableGeneration.Proofs.MarkerClass

/-!
# Corollary C.3: a tagged disjoint union

The domain is `Σ n, Dom (n + 1)` and the collection consists of the tagged
copies of every `markerClass (n + 1)`. Restricting an admissible assignment
to one component gives an admissible assignment of that component, so
`SNC⁺ ≥ n + 1` for every `n`; the tagged generator applies the component
generator to sequences inside one component.
-/

namespace GenLimit.StableCertifiableGeneration

universe u v

/-- Restricting along an injective map: if every `ι '' L` (for `L ∈ H`) lies in
`H'`, then `SNC⁺ H ≤ SNC⁺ H'`. -/
theorem sncPlus_le_of_injective_image {Y : Type u} {Z : Type v} {ι : Y → Z}
    (hι : Function.Injective ι) {H : Set (Set Y)} {H' : Set (Set Z)}
    (hH : ∀ L ∈ H, ι '' L ∈ H') : SNCPlus H ≤ SNCPlus H' := by
  classical
  refine le_iInf₂ fun T' hT' => ?_
  obtain ⟨hT1, hT2, hT3⟩ := hT'
  let T : Set Y → Finset Y := fun L => (T' (ι '' L)).preimage ι hι.injOn
  have hcoe : ∀ L ∈ H, (↑(T' (ι '' L)) : Set Z) = ι '' ↑(T L) := by
    intro L hL
    have hsub : (↑(T' (ι '' L)) : Set Z) ⊆ Set.range ι :=
      (hT1 _ (hH L hL)).trans (Set.image_subset_range _ _)
    simp only [T, Finset.coe_preimage]
    exact (Set.image_preimage_eq_of_subset hsub).symm
  have hTL : ∀ L ∈ H, (↑(T L) : Set Y) ⊆ L := by
    intro L hL x hx
    have : ι x ∈ (↑(T' (ι '' L)) : Set Z) := by
      rw [hcoe L hL]; exact ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hyx⟩ := hT1 _ (hH L hL) this
    exact hι hyx ▸ hy
  have hcard : ∀ L ∈ H, (T L).card = (T' (ι '' L)).card := by
    intro L hL
    have : T' (ι '' L) = (T L).image ι := Finset.coe_injective (by rw [hcoe L hL]; simp)
    rw [this, Finset.card_image_of_injective _ hι]
  have hadm : IsStableWitnessAssignment H T := by
    refine ⟨hTL, ?_, ?_⟩
    · intro L hL
      have hfam : ∀ L' ∈ H, T L' = T L → T' (ι '' L') = T' (ι '' L) := by
        intro L' hL' h
        apply Finset.coe_injective
        rw [hcoe L' hL', hcoe L hL, h]
      have hinf := hT2 (ι '' L) (hH L hL)
      have hCsub : Generic.subclassCore {M | M ∈ H' ∧ T' M = T' (ι '' L)} ⊆ Set.range ι := by
        intro x hx
        obtain ⟨y, _, rfl⟩ := hx (ι '' L) ⟨hH L hL, rfl⟩
        exact ⟨y, rfl⟩
      refine (hinf.preimage hCsub).mono ?_
      intro x hx L' ⟨hL', hTT⟩
      have := hx (ι '' L') ⟨hH L' hL', hfam L' hL' hTT⟩
      obtain ⟨y, hy, hyx⟩ := this
      exact hι hyx ▸ hy
    · intro L hL L' hL' h1 h2
      have e1 : (↑(T' (ι '' L)) : Set Z) ⊆ ι '' L' := by
        rw [hcoe L hL]; exact Set.image_mono h1
      have e2 : (↑(T' (ι '' L')) : Set Z) ⊆ ι '' L := by
        rw [hcoe L' hL']; exact Set.image_mono h2
      have := hT3 _ (hH L hL) _ (hH L' hL') e1 e2
      simp only [T]
      rw [this]
  refine (iInf₂_le T hadm).trans ?_
  refine iSup₂_le fun L hL => ?_
  rw [hcard L hL]
  exact le_iSup₂ (f := fun L _ => ((T' L).card : ℕ∞)) (ι '' L) (hH L hL)

namespace MarkerConstruction

/-- The domain of Corollary C.3. -/
abbrev TaggedDom : Type := Σ n : ℕ, Dom (n + 1)

/-- The collection of Corollary C.3. -/
def taggedClass : Set (Set TaggedDom) :=
  {L | ∃ n : ℕ, ∃ L₀ ∈ markerClass (n + 1), L = Sigma.mk n '' L₀}

theorem tag_inj (n : ℕ) : Function.Injective (fun y : Dom (n + 1) => (⟨n, y⟩ : TaggedDom)) :=
  fun _ _ h => by simpa using h

theorem taggedClass_countable : taggedClass.Countable := by
  have : taggedClass ⊆ ⋃ n : ℕ, (fun L₀ : Set (Dom (n + 1)) => Sigma.mk n '' L₀) '' markerClass (n + 1) := by
    rintro L ⟨n, L₀, hL₀, rfl⟩
    exact Set.mem_iUnion.2 ⟨n, L₀, hL₀, rfl⟩
  refine Set.Countable.mono this (Set.countable_iUnion fun n => ?_)
  exact (markerClass_countable (n + 1)).image _

theorem taggedClass_infinite : taggedClass.Infinite := by
  have hinj : Set.InjOn (fun L₀ : Set (Dom (0 + 1)) => (Sigma.mk 0 '' L₀ : Set TaggedDom))
      (markerClass (0 + 1)) :=
    fun a _ b _ h => Set.image_injective.2 (tag_inj 0) h
  refine ((markerClass_infinite 1).image hinj).mono ?_
  rintro _ ⟨L₀, hL₀, rfl⟩
  exact ⟨0, L₀, hL₀, rfl⟩

theorem taggedClass_uus : Generic.UUS taggedClass := by
  rintro L ⟨n, L₀, hL₀, rfl⟩
  exact (markerClass_uus (n + 1) L₀ hL₀).image (tag_inj _).injOn

theorem tagged_exists_map {n : ℕ} (σ : List TaggedDom) (h : ∀ x ∈ σ, ∃ y, x = Sigma.mk n y) :
    ∃ τ : List (Dom (n + 1)), σ = τ.map (Sigma.mk n) := by
  induction σ with
  | nil => exact ⟨[], rfl⟩
  | cons x σ ih =>
    obtain ⟨y, rfl⟩ := h x (by simp)
    obtain ⟨τ, rfl⟩ := ih fun z hz => h z (by simp [hz])
    exact ⟨y :: τ, rfl⟩

open Classical in
/-- The tagged generator. -/
noncomputable def taggedGenerator : Generator TaggedDom where
  toFun σ :=
    if h : ∃ p : (Σ n : ℕ, List (Dom (n + 1))), σ = p.2.map (Sigma.mk p.1) ∧ p.2 ≠ [] then
      Sigma.mk (Classical.choose h).1 '' markerGenerator ((Classical.choose h).1 + 1)
        (Classical.choose h).2
    else Sigma.mk 0 '' U 1
  infinite_toFun σ := by
    split_ifs
    · exact ((markerGenerator _).infinite_toFun _).image (tag_inj _).injOn
    · exact (U_infinite 1).image (tag_inj _).injOn

theorem taggedGenerator_apply {n : ℕ} (τ : List (Dom (n + 1))) (hτ : τ ≠ []) :
    taggedGenerator (τ.map (Sigma.mk n)) = Sigma.mk n '' markerGenerator (n + 1) τ := by
  classical
  have h : ∃ p : (Σ n : ℕ, List (Dom (n + 1))), (τ.map (Sigma.mk n) : List TaggedDom) = p.2.map (Sigma.mk p.1) ∧
      p.2 ≠ [] := by
    refine ⟨⟨n, τ⟩, ?_, hτ⟩
    rfl
  show (if h : ∃ p : (Σ n : ℕ, List (Dom (n + 1))), (τ.map (Sigma.mk n) : List TaggedDom) = p.2.map (Sigma.mk p.1) ∧
      p.2 ≠ [] then _ else _) = _
  rw [dif_pos h]
  obtain ⟨hs, hne⟩ := Classical.choose_spec h
  generalize Classical.choose h = p at hs hne
  obtain ⟨m, ρ⟩ := p
  simp only at hs hne ⊢
  cases τ with
  | nil => exact absurd rfl hτ
  | cons x τ' =>
    cases ρ with
    | nil => exact absurd rfl hne
    | cons y ρ' =>
      simp only [List.map_cons, List.cons.injEq] at hs
      obtain ⟨h1, h2⟩ := hs
      have hm : m = n := (congrArg Sigma.fst h1).symm
      subst hm
      have := (tag_inj m) h1
      subst this
      have h3 := List.map_injective_iff.2 (tag_inj m) h2
      subst h3
      rfl

theorem taggedClass_sgtd_le : SGTD taggedClass ≤ 1 := by
  refine (SGTD_le_iff taggedClass 1).2 ⟨taggedGenerator, (SGTDWith_le_iff _ _ 1).2 ?_⟩
  rintro K ⟨n, L₀, hL₀, rfl⟩
  obtain ⟨t, ht⟩ := markerGenerator_teachingSet (n + 1) L₀ hL₀
  refine ⟨{Sigma.mk n t}, ⟨?_, ?_⟩, by simp⟩
  · intro x hx
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨t, ht.1 (by simp), rfl⟩
  · intro σ σ' hσ hT hσ' 
    have hmem : Sigma.mk n t ∈ σ := hT (by simp)
    have hσK : ∀ x ∈ σ, ∃ y, x = Sigma.mk n y := fun x hx => by
      obtain ⟨y, _, hy⟩ := hσ hx
      exact ⟨y, hy.symm⟩
    have hσ'K : ∀ x ∈ σ', ∃ y, x = Sigma.mk n y := fun x hx => by
      obtain ⟨y, _, hy⟩ := (hσ' hx).1
      exact ⟨y, hy.symm⟩
    obtain ⟨τ, rfl⟩ := tagged_exists_map σ hσK
    obtain ⟨τ', rfl⟩ := tagged_exists_map σ' hσ'K
    have hτL : supp τ ⊆ L₀ := fun y hy => by
      obtain ⟨z, hz, hzy⟩ := hσ (List.mem_map.2 ⟨y, hy, rfl⟩)
      exact (tag_inj n) hzy ▸ hz
    have htτ : t ∈ supp τ := by
      obtain ⟨y, hy, hyt⟩ := List.mem_map.1 hmem
      exact (tag_inj n) hyt ▸ hy
    have hτ'L : supp τ' ⊆ L₀ \ supp τ := fun y hy => by
      obtain ⟨h1, h2⟩ := hσ' (List.mem_map.2 ⟨y, hy, rfl⟩)
      obtain ⟨z, hz, hzy⟩ := h1
      have : z = y := (tag_inj n) hzy
      subst this
      exact ⟨hz, fun hy' => h2 (List.mem_map.2 ⟨z, hy', rfl⟩)⟩
    obtain ⟨e1, e2⟩ := ht.2 τ τ' hτL (by simpa using htτ) hτ'L
    have hne : τ ≠ [] := by rintro rfl; simp [supp] at htτ
    have hne' : τ ++ τ' ≠ [] := by simp [hne]
    rw [← List.map_append, taggedGenerator_apply τ hne, taggedGenerator_apply _ hne', e1]
    exact ⟨rfl, Set.image_mono e2⟩

theorem taggedClass_sgtd : SGTD taggedClass = 1 := by
  refine le_antisymm taggedClass_sgtd_le ?_
  have hinf : Infinite TaggedDom :=
    Infinite.of_injective (fun n : ℕ => (⟨n, .inr (.inl 0)⟩ : TaggedDom)) fun a b h => by
      simpa using congrArg Sigma.fst h
  have hcore : (Generic.subclassCore taggedClass).Finite := by
    refine (Set.finite_empty).subset ?_
    rintro ⟨n, y⟩ hx
    obtain ⟨L₀, hL₀⟩ := (markerClass_infinite (n + 1 + 1)).nonempty
    have := hx (Sigma.mk (n + 1) '' L₀) ⟨n + 1, L₀, hL₀, rfl⟩
    obtain ⟨z, _, hz⟩ := this
    have := congrArg Sigma.fst hz
    simp at this
  exact (one_le_gtd_of_core_finite hcore).trans (gtd_le_sgtd _)

theorem taggedClass_sncPlus : SNCPlus taggedClass = ⊤ := by
  rw [enat_eq_top_iff_forall_not_le]
  intro m hm
  have h1 : ((m + 1 : ℕ) : ℕ∞) ≤ SNCPlus taggedClass :=
    (markerClass_le_sncPlus (m + 1) (by omega)).trans
      (sncPlus_le_of_injective_image (ι := Sigma.mk m (β := fun n => Dom (n + 1)))
        (tag_inj m) fun L hL => ⟨m, L, hL, rfl⟩)
  have := h1.trans hm
  exact absurd (by exact_mod_cast this) (by omega : ¬ m + 1 ≤ m)

end MarkerConstruction

end GenLimit.StableCertifiableGeneration
