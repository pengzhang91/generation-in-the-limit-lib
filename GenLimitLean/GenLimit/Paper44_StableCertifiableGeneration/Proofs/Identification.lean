import GenLimit.Paper44_StableCertifiableGeneration.Proofs.Certifiable

/-!
# Identification: Theorem 2.5 and the arrow identification → stable

* Identification gives stable generation (output the hypothesis when it is
  infinite).
* Identifiability gives a tell-tale assignment (Angluin), via the locking
  sequences of `exists_assignment_of_stable` applied to the identifier.
* For countable collections, tell-tales give an identifier (Angluin's
  learner) and a non-clashing assignment; non-clashing assignments are
  tell-tale assignments, so `ITD ≤ NCTD⁺`.
-/

namespace GenLimit.StableCertifiableGeneration

universe u

variable {X : Type u}

theorem ofFun_eventually_eq [Infinite X] {H : Set (Set X)} (hH : Generic.UUS H)
    {A : List X → Set X} (hA : IsIdentifier A H) {K : Set X} (hK : K ∈ H) {e : ℕ → X}
    (he : IsEnumeration e K) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → Generator.ofFun A (textPrefix e n) = K := by
  obtain ⟨n₀, hn₀⟩ := hA K hK e he
  refine ⟨n₀, fun n hn => ?_⟩
  have := hn₀ n hn
  rw [Generator.ofFun_apply_of_infinite (by rw [this]; exact hH K hK), this]

theorem isStable_ofFun [Infinite X] {H : Set (Set X)} (hH : Generic.UUS H)
    {A : List X → Set X} (hA : IsIdentifier A H) :
    IsStableGenerator (Generator.ofFun A) H := by
  intro K hK e he
  obtain ⟨n₀, hn₀⟩ := ofFun_eventually_eq hH hA hK he
  exact ⟨n₀, fun n hn => by rw [hn₀ n hn, hn₀ n₀ le_rfl]; exact ⟨rfl, subset_rfl⟩⟩

theorem exists_threshold_lt (Q : ℕ → ℕ → Prop) (m : ℕ)
    (h : ∀ i, i < m → ∃ N, ∀ n, N ≤ n → Q n i) :
    ∃ N, ∀ n, N ≤ n → ∀ i, i < m → Q n i := by
  induction m with
  | zero => exact ⟨0, fun n _ i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨N1, hN1⟩ := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    obtain ⟨N2, hN2⟩ := h m (Nat.lt_succ_self m)
    refine ⟨max N1 N2, fun n hn i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact hN1 n ((le_max_left _ _).trans hn) i hi
    · exact hN2 n ((le_max_right _ _).trans hn)

/-- Identification implies stable generation (Figure 1, identification →
stable). -/
theorem stablyGeneratable_of_identifiable [Infinite X] {H : Set (Set X)}
    (hH : Generic.UUS H) (h : IdentifiableInLimit H) : StablyGeneratable H := by
  obtain ⟨A, hA⟩ := h
  exact ⟨_, isStable_ofFun hH hA⟩

/-- Angluin: an identifiable collection of infinite languages has a tell-tale
assignment (no countability of the collection is needed). -/
theorem tellTaleAssignment_of_identifiable [Countable X] {H : Set (Set X)}
    (hH : Generic.UUS H) (h : IdentifiableInLimit H) :
    ∃ T : Set X → Finset X, IsTellTaleAssignment H T := by
  classical
  obtain ⟨A, hA⟩ := h
  rcases finite_or_infinite X with hX | hX
  · refine ⟨fun _ => ∅, fun L hL => ?_⟩
    exact absurd (Set.toFinite L) (hH L hL)
  · obtain ⟨T, hT, hσ⟩ := exists_assignment_of_stable hH (isStable_ofFun hH hA)
    refine ⟨T, fun L hL => ⟨hT.1 L hL, fun L' hL' hTL' hL'L => ?_⟩⟩
    obtain ⟨σ, hnd, hsupp, hρ⟩ := hσ L hL
    have claim : ∀ K ∈ H, ↑(T L) ⊆ K → K ⊆ L → K = Generator.ofFun A σ := by
      intro K hK hTK hKL
      obtain ⟨e, he, hpre⟩ := exists_enumeration_extending (hH K hK) hnd
        (by rw [hsupp]; exact hTK)
      obtain ⟨n₀, hn₀⟩ := ofFun_eventually_eq hH hA hK he
      obtain ⟨ρ, hρe, hρnd, hρs⟩ := he.textPrefix_eq_append (le_max_left σ.length n₀)
      rw [hpre] at hρs hρe
      have h1 := (hρ ρ hρnd (fun x hx => by
        have := hρs hx
        exact ⟨hKL this.1, this.2⟩)).1
      have h2 := hn₀ (max σ.length n₀) (le_max_right _ _)
      rw [hρe, h1] at h2
      exact h2.symm
    have e1 := claim L hL (hT.1 L hL) subset_rfl
    have e2 := claim L' hL' hTL' hL'L
    exact e2.trans e1.symm

/-- Angluin: a countable collection with a tell-tale assignment is
identifiable in the limit. -/
theorem identifiable_of_tellTaleAssignment {H : Set (Set X)} (hC : H.Countable)
    (h : ∃ T : Set X → Finset X, IsTellTaleAssignment H T) : IdentifiableInLimit H := by
  classical
  obtain ⟨T, hT⟩ := h
  rcases H.eq_empty_or_nonempty with hE | hne
  · exact ⟨fun _ => ∅, fun K hK => by rw [hE] at hK; exact absurd hK (Set.notMem_empty K)⟩
  obtain ⟨f, hf⟩ := hC.exists_eq_range hne
  have hfH : ∀ i, f i ∈ H := fun i => by rw [hf]; exact ⟨i, rfl⟩
  let P : List X → ℕ → Prop := fun σ i => ↑(T (f i)) ⊆ supp σ ∧ supp σ ⊆ f i
  let A : List X → Set X := fun σ => if h : ∃ i, P σ i then f (Nat.find h) else ∅
  refine ⟨A, fun K hK e he => ?_⟩
  have hex : ∃ k, f k = K := by rw [hf] at hK; exact hK
  let k0 := Nat.find hex
  have hk0 : f k0 = K := Nat.find_spec hex
  have ev1 : ∃ N, ∀ n, N ≤ n → P (textPrefix e n) k0 := by
    obtain ⟨N, hN⟩ := he.eventually_subset (T K) (hT K hK).1
    refine ⟨N, fun n hn => ?_⟩
    show ↑(T (f k0)) ⊆ supp (textPrefix e n) ∧ supp (textPrefix e n) ⊆ f k0
    rw [hk0]
    exact ⟨hN n hn, he.supp_textPrefix_subset n⟩
  have ev2 : ∀ i, i < k0 → ∃ N, ∀ n, N ≤ n → ¬ P (textPrefix e n) i := by
    intro i hik
    have hne : f i ≠ K := fun h => Nat.find_min hex hik h
    by_cases hKf : K ⊆ f i
    · have hnT : ¬ (↑(T (f i)) : Set X) ⊆ K := fun hTK =>
        hne ((((hT (f i) (hfH i)).2 K hK hTK hKf)).symm)
      obtain ⟨x, hxT, hxK⟩ := Set.not_subset.1 hnT
      refine ⟨0, fun n _ hP => hxK ?_⟩
      exact he.supp_textPrefix_subset n (hP.1 hxT)
    · obtain ⟨x, hxK, hxf⟩ := Set.not_subset.1 hKf
      obtain ⟨N, hN⟩ := he.eventually_mem hxK
      exact ⟨N, fun n hn hP => hxf (hP.2 (hN n hn))⟩
  obtain ⟨N1, hN1⟩ := ev1
  obtain ⟨N2, hN2⟩ := exists_threshold_lt (fun n i => ¬ P (textPrefix e n) i) k0 ev2
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n ((le_max_left _ _).trans hn)
  have h2 := hN2 n ((le_max_right _ _).trans hn)
  have hh : ∃ i, P (textPrefix e n) i := ⟨k0, h1⟩
  have hfind : Nat.find hh = k0 := by
    rw [Nat.find_eq_iff]
    exact ⟨h1, fun i hi hP => h2 i hi hP⟩
  show (if h : ∃ i, P (textPrefix e n) i then f (Nat.find h) else ∅) = K
  rw [dif_pos hh, hfind, hk0]

/-- A non-clashing assignment is a tell-tale assignment. -/
theorem isTellTaleAssignment_of_nonClashing {H : Set (Set X)}
    {T : Set X → Finset X} (h : IsNonClashingAssignment H T) :
    IsTellTaleAssignment H T := by
  intro L hL
  refine ⟨h.1 L hL, fun L' hL' hTL' hL'L => ?_⟩
  by_contra hne
  rcases h.2 L hL L' hL' (Ne.symm hne) with h1 | h1
  · exact h1 hTL'
  · exact h1 ((h.1 L' hL').trans hL'L)

/-- A countable collection with a tell-tale assignment has a non-clashing
assignment (add, for each earlier language not containing `L`, one point of
`L` outside it). -/
theorem nonClashing_of_tellTaleAssignment {H : Set (Set X)} (hC : H.Countable)
    (h : ∃ T : Set X → Finset X, IsTellTaleAssignment H T) :
    ∃ T : Set X → Finset X, IsNonClashingAssignment H T := by
  classical
  obtain ⟨T, hT⟩ := h
  rcases H.eq_empty_or_nonempty with hE | hne
  · exact ⟨fun _ => ∅, fun L hL => by rw [hE] at hL; exact absurd hL (Set.notMem_empty L),
      fun L hL => by rw [hE] at hL; exact absurd hL (Set.notMem_empty L)⟩
  obtain ⟨f, hf⟩ := hC.exists_eq_range hne
  have hfH : ∀ i, f i ∈ H := fun i => by rw [hf]; exact ⟨i, rfl⟩
  have hex : ∀ L ∈ H, ∃ i, f i = L := fun L hL => by rw [hf] at hL; exact hL
  let idx : Set X → ℕ := fun L => if h : ∃ i, f i = L then Nat.find h else 0
  have hidx : ∀ L ∈ H, f (idx L) = L := fun L hL => by
    have h := hex L hL
    simp only [idx, dif_pos h]
    exact Nat.find_spec h
  let pts : ℕ → Set X → Finset X := fun j L =>
    if h : ¬ L ⊆ f j then {Classical.choose (Set.not_subset.1 h)} else ∅
  have hpts : ∀ j L, ¬ L ⊆ f j → ∃ x, x ∈ pts j L ∧ x ∈ L ∧ x ∉ f j := by
    intro j L h
    refine ⟨Classical.choose (Set.not_subset.1 h), ?_, (Classical.choose_spec (Set.not_subset.1 h)).1,
      (Classical.choose_spec (Set.not_subset.1 h)).2⟩
    simp only [pts, dif_pos h]
    simp
  have hptsL : ∀ j L x, x ∈ pts j L → x ∈ L := by
    intro j L x hx
    by_cases h : ¬ L ⊆ f j
    · simp only [pts, dif_pos h, Finset.mem_singleton] at hx
      rw [hx]
      exact (Classical.choose_spec (Set.not_subset.1 h)).1
    · simp only [pts, dif_neg h] at hx
      simp at hx
  let T' : Set X → Finset X := fun L => T L ∪ (Finset.range (idx L)).biUnion (fun j => pts j L)
  have hT'L : ∀ L ∈ H, (↑(T' L) : Set X) ⊆ L := by
    intro L hL x hx
    simp only [T', Finset.coe_union, Finset.coe_biUnion, Set.mem_union, Finset.mem_coe,
      Set.mem_iUnion] at hx
    rcases hx with hx | ⟨j, -, hx⟩
    · exact (hT L hL).1 hx
    · exact hptsL j L x hx
  have key : ∀ L ∈ H, ∀ L' ∈ H, idx L' < idx L → L ≠ L' →
      ¬ (↑(T' L) : Set X) ⊆ L' ∨ ¬ (↑(T' L') : Set X) ⊆ L := by
    intro L hL L' hL' hlt hne
    by_cases hLL' : L ⊆ L'
    · right
      intro hsub
      have h1 : (↑(T L') : Set X) ⊆ L := fun x hx =>
        hsub (by simp only [T', Finset.coe_union, Set.mem_union, Finset.mem_coe]; exact Or.inl hx)
      exact hne ((((hT L' hL').2 L hL h1 hLL')))
    · left
      intro hsub
      have hn : ¬ L ⊆ f (idx L') := by rw [hidx L' hL']; exact hLL'
      obtain ⟨x, hx, hxL, hxf⟩ := hpts _ L hn
      rw [hidx L' hL'] at hxf
      exact hxf (hsub (by
        simp only [T', Finset.coe_union, Finset.coe_biUnion, Set.mem_union, Finset.mem_coe,
          Set.mem_iUnion]
        exact Or.inr ⟨idx L', Finset.mem_range.2 hlt, hx⟩))
  refine ⟨T', hT'L, fun L hL L' hL' hne => ?_⟩
  have hne' : idx L ≠ idx L' := fun h => hne (by rw [← hidx L hL, ← hidx L' hL', h])
  rcases lt_or_gt_of_ne hne' with hlt | hlt
  · rcases key L' hL' L hL hlt (Ne.symm hne) with h | h
    · exact Or.inr h
    · exact Or.inl h
  · exact key L hL L' hL' hlt hne

theorem itd_le_nctdPlus (H : Set (Set X)) : ITD H ≤ NCTDPlus H := by
  refine le_iInf₂ fun T hT => ?_
  exact iInf₂_le T (isTellTaleAssignment_of_nonClashing hT)

/-- Theorem 2.5. -/
theorem identifiable_iff_tellTale_iff_nonClashing [Countable X] {H : Set (Set X)}
    (hH : Generic.UUS H) (hC : H.Countable) :
    (IdentifiableInLimit H ↔ ∃ T : Set X → Finset X, IsTellTaleAssignment H T) ∧
      ((∃ T : Set X → Finset X, IsTellTaleAssignment H T) ↔
        ∃ T : Set X → Finset X, IsNonClashingAssignment H T) :=
  ⟨⟨tellTaleAssignment_of_identifiable hH, identifiable_of_tellTaleAssignment hC⟩,
    ⟨nonClashing_of_tellTaleAssignment hC,
      fun ⟨T, hT⟩ => ⟨T, isTellTaleAssignment_of_nonClashing hT⟩⟩⟩

end GenLimit.StableCertifiableGeneration
