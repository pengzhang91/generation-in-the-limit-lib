import GenLimit.Paper44_StableCertifiableGeneration.Proofs.Teaching

/-!
# Theorem 5.8: the two-block collections

`L_n = {X} ∪ {A ∪ F : F ⊆ B, |F| ≤ n − 1} ∪ {B ∪ F : F ⊆ A, |F| ≤ n − 1}` on
`X = A ⊔ B`. The sets `{a₀, …, a_{n−1}}` and `{b₀, …, b_{n−1}}` certify every
target, so `CGTD ≤ n`. Every `T` with `|T| ≤ n − 1` has common core `T`
(equation (6)), which forces `SGTD ≥ n`.
-/

namespace GenLimit.StableCertifiableGeneration

open Examples

theorem twoBlockClass_countable (n : ℕ) : (twoBlockClass n).Countable := by
  have h : (({Set.univ} ∪ Set.range (fun F : Finset ℕ => Set.range (Sum.inl : ℕ → ℕ ⊕ ℕ) ∪
        Sum.inr '' (↑F : Set ℕ)) ∪ Set.range (fun F : Finset ℕ =>
        Set.range (Sum.inr : ℕ → ℕ ⊕ ℕ) ∪ Sum.inl '' (↑F : Set ℕ))) :
      Set (Set (ℕ ⊕ ℕ))).Countable :=
    (((Set.countable_singleton _).union (Set.countable_range _)).union (Set.countable_range _))
  refine h.mono ?_
  rintro L (rfl | ⟨F, -, rfl⟩ | ⟨F, -, rfl⟩)
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inr ⟨F, rfl⟩)
  · exact Or.inr ⟨F, rfl⟩

theorem twoBlockClass_uus (n : ℕ) : Generic.UUS (twoBlockClass n) := by
  have hA : (Set.range (Sum.inl : ℕ → ℕ ⊕ ℕ)).Infinite :=
    Set.infinite_range_of_injective Sum.inl_injective
  have hB : (Set.range (Sum.inr : ℕ → ℕ ⊕ ℕ)).Infinite :=
    Set.infinite_range_of_injective Sum.inr_injective
  intro L hL
  rcases hL with rfl | ⟨F, -, rfl⟩ | ⟨F, -, rfl⟩
  · exact hA.mono (Set.subset_univ _)
  · exact hA.mono Set.subset_union_left
  · exact hB.mono Set.subset_union_left

/-- Equation (6): a set of at most `n − 1` points is its own common core. -/
theorem twoBlockClass_commonCore_small {n : ℕ} (hn : 1 ≤ n) (T : Finset (ℕ ⊕ ℕ))
    (hT : T.card ≤ n - 1) : Generic.commonCore (twoBlockClass n) T = ↑T := by
  ext x
  constructor
  · intro hx
    by_contra hxT
    rcases x with a | b
    · let F : Finset ℕ := T.preimage Sum.inl Sum.inl_injective.injOn
      have hF : F.card ≤ n - 1 := by
        refine le_trans ?_ hT
        exact Finset.card_le_card_of_injOn Sum.inl (fun a ha => by simpa [F] using ha)
          Sum.inl_injective.injOn
      have hL : (Set.range (Sum.inr : ℕ → ℕ ⊕ ℕ) ∪ Sum.inl '' (↑F : Set ℕ)) ∈ twoBlockClass n :=
        Or.inr (Or.inr ⟨F, hF, rfl⟩)
      have hmem := hx _ ⟨hL, by
        intro y hy
        rcases y with a' | b'
        · exact Or.inr ⟨a', by simpa [F] using hy, rfl⟩
        · exact Or.inl ⟨b', rfl⟩⟩
      rcases hmem with ⟨b, hb⟩ | ⟨a', ha', h⟩
      · exact Sum.noConfusion hb
      · have : a' = a := Sum.inl_injective h
        subst this
        exact hxT (by simpa [F] using ha')
    · let F : Finset ℕ := T.preimage Sum.inr Sum.inr_injective.injOn
      have hF : F.card ≤ n - 1 := by
        refine le_trans ?_ hT
        exact Finset.card_le_card_of_injOn Sum.inr (fun a ha => by simpa [F] using ha)
          Sum.inr_injective.injOn
      have hL : (Set.range (Sum.inl : ℕ → ℕ ⊕ ℕ) ∪ Sum.inr '' (↑F : Set ℕ)) ∈ twoBlockClass n :=
        Or.inr (Or.inl ⟨F, hF, rfl⟩)
      have hmem := hx _ ⟨hL, by
        intro y hy
        rcases y with a' | b'
        · exact Or.inl ⟨a', rfl⟩
        · exact Or.inr ⟨b', by simpa [F] using hy, rfl⟩⟩
      rcases hmem with ⟨a, ha⟩ | ⟨b', hb', h⟩
      · exact Sum.noConfusion ha
      · have : b' = b := Sum.inr_injective h
        subst this
        exact hxT (by simpa [F] using hb')
  · intro hx L hL
    exact hL.2 hx

theorem twoBlockClass_key_inl {n : ℕ} (hn : 1 ≤ n) {L : Set (ℕ ⊕ ℕ)} (hL : L ∈ twoBlockClass n)
    (h : (↑((Finset.range n).image (Sum.inl : ℕ → ℕ ⊕ ℕ)) : Set (ℕ ⊕ ℕ)) ⊆ L) :
    Set.range (Sum.inl : ℕ → ℕ ⊕ ℕ) ⊆ L := by
  rcases hL with rfl | ⟨F, -, rfl⟩ | ⟨F, hF, rfl⟩
  · exact Set.subset_univ _
  · exact Set.subset_union_left
  · exfalso
    have hsub : Finset.range n ⊆ F := by
      intro k hk
      have : (Sum.inl k : ℕ ⊕ ℕ) ∈ Set.range (Sum.inr : ℕ → ℕ ⊕ ℕ) ∪ Sum.inl '' (↑F : Set ℕ) :=
        h (by simpa using Finset.mem_range.1 hk)
      rcases this with ⟨b, hb⟩ | ⟨a, ha, hh⟩
      · exact Sum.noConfusion hb
      · have : a = k := Sum.inl_injective hh
        subst this; exact ha
    have := Finset.card_le_card hsub
    simp at this
    omega

theorem twoBlockClass_key_inr {n : ℕ} (hn : 1 ≤ n) {L : Set (ℕ ⊕ ℕ)} (hL : L ∈ twoBlockClass n)
    (h : (↑((Finset.range n).image (Sum.inr : ℕ → ℕ ⊕ ℕ)) : Set (ℕ ⊕ ℕ)) ⊆ L) :
    Set.range (Sum.inr : ℕ → ℕ ⊕ ℕ) ⊆ L := by
  rcases hL with rfl | ⟨F, hF, rfl⟩ | ⟨F, -, rfl⟩
  · exact Set.subset_univ _
  · exfalso
    have hsub : Finset.range n ⊆ F := by
      intro k hk
      have : (Sum.inr k : ℕ ⊕ ℕ) ∈ Set.range (Sum.inl : ℕ → ℕ ⊕ ℕ) ∪ Sum.inr '' (↑F : Set ℕ) :=
        h (by simpa using Finset.mem_range.1 hk)
      rcases this with ⟨b, hb⟩ | ⟨a, ha, hh⟩
      · exact Sum.noConfusion hb
      · have : a = k := Sum.inr_injective hh
        subst this; exact ha
    have := Finset.card_le_card hsub
    simp at this
    omega
  · exact Set.subset_union_left

theorem twoBlockClass_cgtd_le (n : ℕ) (hn : 1 ≤ n) : CGTD (twoBlockClass n) ≤ n := by
  rw [CGTD_le_iff]
  intro K hK
  have hA : (Set.range (Sum.inl : ℕ → ℕ ⊕ ℕ)).Infinite :=
    Set.infinite_range_of_injective Sum.inl_injective
  have hB : (Set.range (Sum.inr : ℕ → ℕ ⊕ ℕ)).Infinite :=
    Set.infinite_range_of_injective Sum.inr_injective
  have hcard : ∀ f : ℕ → ℕ ⊕ ℕ, ((Finset.range n).image f).card ≤ n := fun f =>
    Finset.card_image_le.trans (by simp)
  have hinl : ∀ k : ℕ, (Sum.inl k : ℕ ⊕ ℕ) ∈ Set.range (Sum.inl : ℕ → ℕ ⊕ ℕ) := fun k => ⟨k, rfl⟩
  have hinr : ∀ k : ℕ, (Sum.inr k : ℕ ⊕ ℕ) ∈ Set.range (Sum.inr : ℕ → ℕ ⊕ ℕ) := fun k => ⟨k, rfl⟩
  have hK' := hK
  rcases hK with rfl | ⟨F, -, rfl⟩ | ⟨F, -, rfl⟩
  · refine ⟨(Finset.range n).image Sum.inl, ⟨fun _ _ => Set.mem_univ _, ?_⟩, hcard _⟩
    refine hA.mono ?_
    intro x hx L hL
    exact twoBlockClass_key_inl hn hL.1 hL.2 hx
  · refine ⟨(Finset.range n).image Sum.inl, ⟨?_, ?_⟩, hcard _⟩
    · intro x hx
      simp only [Finset.coe_image, Set.mem_image] at hx
      obtain ⟨k, -, rfl⟩ := hx
      exact Or.inl (hinl k)
    · refine hA.mono ?_
      intro x hx L hL
      exact twoBlockClass_key_inl hn hL.1 hL.2 hx
  · refine ⟨(Finset.range n).image Sum.inr, ⟨?_, ?_⟩, hcard _⟩
    · intro x hx
      simp only [Finset.coe_image, Set.mem_image] at hx
      obtain ⟨k, -, rfl⟩ := hx
      exact Or.inl (hinr k)
    · refine hB.mono ?_
      intro x hx L hL
      exact twoBlockClass_key_inr hn hL.1 hL.2 hx

theorem twoBlockClass_stable_aux {G : Generator (ℕ ⊕ ℕ)} {TX TK : Finset (ℕ ⊕ ℕ)}
    {K : Set (ℕ ⊕ ℕ)} (hX : IsStableGenerationTeachingSet G Set.univ TX)
    (hK : IsStableGenerationTeachingSet G K TK) (hTXK : (↑TX : Set (ℕ ⊕ ℕ)) ⊆ K) :
    G TX.toList ⊆ K := by
  classical
  have h1 : supp TX.toList = ↑TX := by
    ext x; simp [supp]
  have h2 := (hX.2 TX.toList (TK \ TX).toList (Set.subset_univ _) (by rw [h1])
    (by
      intro y hy
      refine ⟨Set.mem_univ _, ?_⟩
      rw [h1]
      have : y ∈ TK \ TX := by simpa [supp] using hy
      exact (Finset.mem_sdiff.1 this).2)).1
  have hsupp : supp (TX.toList ++ (TK \ TX).toList) ⊆ K := by
    rw [supp_append, h1]
    refine Set.union_subset hTXK ?_
    intro y hy
    have : y ∈ TK \ TX := by simpa [supp] using hy
    exact hK.1 (Finset.mem_sdiff.1 this).1
  have h3 := (hK.2 (TX.toList ++ (TK \ TX).toList) [] hsupp (by
      intro y hy
      rw [supp_append, h1]
      by_cases hyX : y ∈ TX
      · exact Or.inl hyX
      · exact Or.inr (by simpa [supp] using And.intro hy hyX))
    (by intro y hy; simp [supp] at hy)).2
  rw [h2]
  simpa using h3

theorem twoBlockClass_le_sgtd (n : ℕ) (hn : 1 ≤ n) : (n : ℕ∞) ≤ SGTD (twoBlockClass n) := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt hlt)
  have hmn : m < n := by
    rw [← hm] at hlt
    exact_mod_cast hlt
  obtain ⟨G, hG⟩ := (SGTD_le_iff (twoBlockClass n) m).1 (by rw [← hm])
  rw [SGTDWith_le_iff] at hG
  obtain ⟨TX, hX, hXc⟩ := hG Set.univ (Or.inl rfl)
  let FA : Finset ℕ := TX.preimage Sum.inr Sum.inr_injective.injOn
  let FB : Finset ℕ := TX.preimage Sum.inl Sum.inl_injective.injOn
  have hFA : FA.card ≤ n - 1 :=
    (Finset.card_le_card_of_injOn Sum.inr (fun a ha => by simpa [FA] using ha)
      Sum.inr_injective.injOn).trans (hXc.trans (by omega))
  have hFB : FB.card ≤ n - 1 :=
    (Finset.card_le_card_of_injOn Sum.inl (fun a ha => by simpa [FB] using ha)
      Sum.inl_injective.injOn).trans (hXc.trans (by omega))
  have hKA : (Set.range (Sum.inl : ℕ → ℕ ⊕ ℕ) ∪ Sum.inr '' (↑FA : Set ℕ)) ∈ twoBlockClass n :=
    Or.inr (Or.inl ⟨FA, hFA, rfl⟩)
  have hKB : (Set.range (Sum.inr : ℕ → ℕ ⊕ ℕ) ∪ Sum.inl '' (↑FB : Set ℕ)) ∈ twoBlockClass n :=
    Or.inr (Or.inr ⟨FB, hFB, rfl⟩)
  obtain ⟨TA, hA, -⟩ := hG _ hKA
  obtain ⟨TB, hB, -⟩ := hG _ hKB
  have hXA : (↑TX : Set (ℕ ⊕ ℕ)) ⊆ Set.range (Sum.inl : ℕ → ℕ ⊕ ℕ) ∪ Sum.inr '' (↑FA : Set ℕ) := by
    intro x hx
    rcases x with a | b
    · exact Or.inl ⟨a, rfl⟩
    · exact Or.inr ⟨b, by simpa [FA] using hx, rfl⟩
  have hXB : (↑TX : Set (ℕ ⊕ ℕ)) ⊆ Set.range (Sum.inr : ℕ → ℕ ⊕ ℕ) ∪ Sum.inl '' (↑FB : Set ℕ) := by
    intro x hx
    rcases x with a | b
    · exact Or.inr ⟨a, by simpa [FB] using hx, rfl⟩
    · exact Or.inl ⟨b, rfl⟩
  have h1 := twoBlockClass_stable_aux hX hA hXA
  have h2 := twoBlockClass_stable_aux hX hB hXB
  have hfin : (↑TX : Set (ℕ ⊕ ℕ)).Finite := TX.finite_toSet
  refine (G.infinite_toFun TX.toList) (hfin.subset ?_)
  intro x hx
  have hxA := h1 hx
  have hxB := h2 hx
  rcases x with a | b
  · rcases hxB with ⟨b, hb⟩ | ⟨a', ha', h⟩
    · exact Sum.noConfusion hb
    · have : a' = a := Sum.inl_injective h
      subst this
      simpa [FB] using ha'
  · rcases hxA with ⟨a, ha⟩ | ⟨b', hb', h⟩
    · exact Sum.noConfusion ha
    · have : b' = b := Sum.inr_injective h
      subst this
      simpa [FA] using hb'

theorem twoBlockClass_dimensions (n : ℕ) (hn : 1 ≤ n) :
    SGTD (twoBlockClass n) = n ∧ SNCPlus (twoBlockClass n) = n ∧
      CGTD (twoBlockClass n) = n := by
  have h1 := sgtd_le_sncPlus (twoBlockClass n)
  have h2 := sncPlus_le_cgtd (twoBlockClass n)
  have h3 := twoBlockClass_cgtd_le n hn
  have h4 := twoBlockClass_le_sgtd n hn
  refine ⟨le_antisymm (h1.trans (h2.trans h3)) h4,
    le_antisymm (h2.trans h3) (h4.trans h1), le_antisymm h3 (h4.trans (h1.trans h2))⟩

end GenLimit.StableCertifiableGeneration
