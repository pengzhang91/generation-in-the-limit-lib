import GenLimit.Paper44_StableCertifiableGeneration.Proofs.LimitBridges
import GenLimit.Paper44_StableCertifiableGeneration.Proofs.Separations

/-!
# Section 5: Theorem 5.2, the chain of Theorem 5.7, and Theorem 5.9

* `GTD ≤ SGTD`: a stable generation teaching set is a generation teaching
  set (take the empty continuation).
* `SGTD ≤ SNC⁺`: `witnessGenerator` of Theorem 3.4.
* `SNC⁺ ≤ CGTD`: assign to every language the first (in a fixed injection
  of `Finset X` into `ℕ`) certifying set of size at most `CGTD` inside it.
* Theorem 5.2 (second part): the direct construction for countable
  collections, `tᵢ` in an infinite Venn region of `Kᵢ` relative to
  `K₀, …, Kᵢ₋₁`, and `G(σ) = ⋂{Kᵢ : tᵢ ∈ σ ⊆ Kᵢ}`.
* Theorem 5.9: for finite collections, one point outside the finite part of
  every finite subintersection containing `L` certifies `L`.
-/

namespace GenLimit.StableCertifiableGeneration

universe u

variable {X : Type u}

/-! ## The chain -/

theorem gtd_le_sgtd (H : Set (Set X)) : GTD H ≤ SGTD H := by
  refine iInf_mono fun G => ?_
  refine iSup₂_mono fun K _ => ?_
  refine iInf₂_mono' fun T hT => ⟨T, ?_, le_rfl⟩
  refine ⟨hT.1, fun σ hσ hTσ => ?_⟩
  have := (hT.2 σ [] hσ hTσ (by simp)).2
  simpa using this

theorem sgtd_le_sncPlus [Infinite X] (H : Set (Set X)) : SGTD H ≤ SNCPlus H := by
  refine le_iInf₂ fun T hT => ?_
  refine (iInf_le _ (witnessGenerator H T)).trans ?_
  refine iSup₂_mono fun K hK => ?_
  exact iInf₂_le (T K) (witnessGenerator_teachingSet hT hK)

theorem sncPlus_le_cgtd [Countable X] (H : Set (Set X)) : SNCPlus H ≤ CGTD H := by
  classical
  by_cases htop : CGTD H = ⊤
  · rw [htop]; exact le_top
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp htop
  have hle : CGTD H ≤ (m : ℕ∞) := hm.symm.le
  have hcert := (CGTD_le_iff H m).1 hle
  obtain ⟨enc, henc⟩ := Countable.exists_injective_nat (Finset X)
  let cand : Set X → Set (Finset X) := fun L =>
    {T | (↑T : Set X) ⊆ L ∧ T.card ≤ m ∧ (Generic.commonCore H T).Infinite}
  have hex : ∀ L : Set X, ∃ T : Finset X, (cand L).Nonempty → T ∈ cand L ∧ ∀ S ∈ cand L, enc T ≤ enc S := by
    intro L
    by_cases hne : (cand L).Nonempty
    · exact ⟨Function.argminOn enc (cand L) hne, fun _ =>
        ⟨Function.argminOn_mem enc (cand L) hne, fun S hS => Function.argminOn_le enc (cand L) hS⟩⟩
    · exact ⟨∅, fun h => absurd h hne⟩
  choose T' hT' using hex
  have hne : ∀ L ∈ H, (cand L).Nonempty := by
    intro L hL
    obtain ⟨T, ⟨h1, h2⟩, h3⟩ := hcert L hL
    exact ⟨T, h1, h3, h2⟩
  rw [← hm]
  have : SNCPlus H ≤ (m : ℕ∞) := by
    rw [SNCPlus_le_iff]
    refine ⟨T', ⟨?_, ?_, ?_⟩, ?_⟩
    · intro L hL
      exact (hT' L (hne L hL)).1.1
    · intro L hL
      refine Set.Infinite.mono ?_ (hT' L (hne L hL)).1.2.2
      intro x hx L' hL'
      obtain ⟨hL'H, hL'eq⟩ := hL'
      apply hx
      refine ⟨hL'H, ?_⟩
      rw [← hL'eq]
      exact (hT' L' (hne L' hL'H)).1.1
    · intro L hL L' hL' h1 h2
      have a := (hT' L (hne L hL)).2 (T' L') ⟨h2, (hT' L' (hne L' hL')).1.2⟩
      have b := (hT' L' (hne L' hL')).2 (T' L) ⟨h1, (hT' L (hne L hL)).1.2⟩
      exact henc (le_antisymm a b)
    · intro L hL
      exact (hT' L (hne L hL)).1.2.1
  exact this

/-! ## Finite dimensions give the generation notions -/

theorem limitGeneratable_of_gtd_ne_top {H : Set (Set X)} (h : GTD H ≠ ⊤) :
    LimitGeneratable H := by
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp h
  obtain ⟨G, hG⟩ := (GTD_le_iff H m).1 hm.symm.le
  refine ⟨G, isLimitGenerator_of_teachingSets fun K hK => ?_⟩
  obtain ⟨T, hT, -⟩ := (GTDWith_le_iff H G m).1 hG K hK
  exact ⟨T, hT⟩

theorem stablyGeneratable_of_sgtd_ne_top {H : Set (Set X)} (h : SGTD H ≠ ⊤) :
    StablyGeneratable H := by
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp h
  obtain ⟨G, hG⟩ := (SGTD_le_iff H m).1 hm.symm.le
  refine ⟨G, isStableGenerator_of_teachingSets fun K hK => ?_⟩
  obtain ⟨T, hT, -⟩ := (SGTDWith_le_iff H G m).1 hG K hK
  exact ⟨T, hT⟩

theorem sgtd_eq_top_of_not_stable {H : Set (Set X)} (h : ¬ StablyGeneratable H) :
    SGTD H = ⊤ := by
  by_contra hne
  exact h (stablyGeneratable_of_sgtd_ne_top hne)

/-- `CGTD = ∞` as soon as one target has no finite set with an infinite
common core. -/
theorem cgtd_eq_top_of_no_witness {H : Set (Set X)} {K : Set X} (hK : K ∈ H)
    (h : ∀ T : Finset X, (↑T : Set X) ⊆ K → (Generic.commonCore H T).Finite) :
    CGTD H = ⊤ := by
  rw [enat_eq_top_iff_forall_not_le]
  intro m hm
  obtain ⟨T, ⟨h1, h2⟩, -⟩ := (CGTD_le_iff H m).1 hm K hK
  exact h2 (h T h1)

/-- A collection whose common intersection is finite has all four dimensions
at least one. -/
theorem one_le_gtd_of_core_finite [Infinite X] {H : Set (Set X)}
    (h : (Generic.subclassCore H).Finite) : 1 ≤ GTD H := by
  rw [ENat.one_le_iff_ne_zero]
  intro h0
  obtain ⟨G, hG⟩ := (GTD_le_iff H 0).1 (by simp [h0])
  have hsub : G [] ⊆ Generic.subclassCore H := by
    intro x hx K hK
    obtain ⟨T, hT, hc⟩ := (GTDWith_le_iff H G 0).1 hG K hK
    have hT0 : T = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hc)
    subst hT0
    exact hT.2 [] (by simp) (by simp) hx
  exact (G.infinite_toFun []) (h.subset hsub)

/-! ## Theorem 5.2 -/

theorem limitGeneratable_iff_teachingSets [Countable X] [Infinite X] {H : Set (Set X)}
    (hH : Generic.UUS H) :
    LimitGeneratable H ↔
      ∃ G : Generator X, ∀ K ∈ H, ∃ T : Finset X, IsGenerationTeachingSet G K T := by
  constructor
  · intro h
    exact teachingSets_of_generatableInLimit hH
      ((limitGeneratable_iff_generatableInLimit_proof hH).1 h)
  · rintro ⟨G, hG⟩
    exact ⟨G, isLimitGenerator_of_teachingSets hG⟩

open Classical in
/-- The Venn region of `K i` relative to `K 0, …, K (j-1)`: at each step keep the
infinite one of the two pieces. -/
noncomputable def vennRegion (K : ℕ → Set X) (i : ℕ) : ℕ → Set X
  | 0 => K i
  | j + 1 =>
    if (vennRegion K i j ∩ K j).Infinite then vennRegion K i j ∩ K j
    else vennRegion K i j \ K j

theorem vennRegion_infinite (K : ℕ → Set X) (hK : ∀ i, (K i).Infinite) (i j : ℕ) :
    (vennRegion K i j).Infinite := by
  induction j with
  | zero => exact hK i
  | succ j ih =>
    classical
    by_cases h : (vennRegion K i j ∩ K j).Infinite
    · simp only [vennRegion, if_pos h]; exact h
    · simp only [vennRegion, if_neg h]
      have : (vennRegion K i j ∩ K j ∪ vennRegion K i j \ K j).Infinite := by
        rw [Set.inter_union_diff]; exact ih
      exact (Set.infinite_union.1 this).resolve_left h

theorem vennRegion_succ_subset (K : ℕ → Set X) (i j : ℕ) :
    vennRegion K i (j + 1) ⊆ vennRegion K i j := by
  classical
  by_cases h : (vennRegion K i j ∩ K j).Infinite
  · simp only [vennRegion, if_pos h]; exact Set.inter_subset_left
  · simp only [vennRegion, if_neg h]; exact Set.diff_subset

theorem vennRegion_subset (K : ℕ → Set X) (i j : ℕ) : vennRegion K i j ⊆ K i := by
  induction j with
  | zero => exact subset_rfl
  | succ j ih => exact (vennRegion_succ_subset K i j).trans ih

theorem vennRegion_cases (K : ℕ → Set X) (i j : ℕ) :
    ∀ j' < j, vennRegion K i j ⊆ K j' ∨ Disjoint (vennRegion K i j) (K j') := by
  induction j with
  | zero => intro j' hj'; omega
  | succ j ih =>
    intro j' hj'
    classical
    by_cases hjj : j' = j
    · subst hjj
      by_cases h : (vennRegion K i j' ∩ K j').Infinite
      · left; simp only [vennRegion, if_pos h]; exact Set.inter_subset_right
      · right; simp only [vennRegion, if_neg h]; exact Set.disjoint_sdiff_left
    · rcases ih j' (by omega) with h | h
      · exact Or.inl ((vennRegion_succ_subset K i j).trans h)
      · exact Or.inr (h.mono_left (vennRegion_succ_subset K i j))

theorem exists_injective_choice {A : ℕ → Set X} (hA : ∀ i, (A i).Infinite) :
    ∃ t : ℕ → X, (∀ i, t i ∈ A i) ∧ Function.Injective t := by
  classical
  have hc : ∀ (n : ℕ) (l : List X), ∃ x, x ∈ A n ∧ x ∉ l := by
    intro n l
    obtain ⟨x, hx, hxl⟩ := ((hA n).diff l.finite_toSet).nonempty
    exact ⟨x, hx, hxl⟩
  choose c hc1 hc2 using hc
  let g : ℕ → List X := fun n => Nat.rec [] (fun n l => c n l :: l) n
  have hg : ∀ n, g (n + 1) = c n (g n) :: g n := fun n => rfl
  have hmono : ∀ n m, n ≤ m → ∀ x ∈ g n, x ∈ g m := by
    intro n m hnm
    induction hnm with
    | refl => exact fun x hx => hx
    | step _ ih => intro x hx; rw [hg]; exact List.mem_cons_of_mem _ (ih x hx)
  refine ⟨fun n => c n (g n), fun n => hc1 _ _, ?_⟩
  have hlt : ∀ i j, i < j → c i (g i) ≠ c j (g j) := by
    intro i j hij heq
    apply hc2 j (g j)
    rw [← heq]
    exact hmono (i + 1) j hij _ (by rw [hg]; exact List.mem_cons_self)
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact hlt i j h hij
  · exact hlt j i h hij.symm

theorem gtd_le_one_of_countable [Infinite X] {H : Set (Set X)} (hH : Generic.UUS H)
    (hC : H.Countable) : GTD H ≤ 1 := by
  classical
  rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, GTD_le_iff]
  rcases H.eq_empty_or_nonempty with rfl | hne
  · refine ⟨Generator.const Set.univ Set.infinite_univ, ?_⟩
    rw [GTDWith_le_iff]
    intro K hK; exact absurd hK (Set.notMem_empty K)
  obtain ⟨K, hKH⟩ := hC.exists_eq_range hne
  have hKmem : ∀ i, K i ∈ H := fun i => by rw [hKH]; exact ⟨i, rfl⟩
  have hKinf : ∀ i, (K i).Infinite := fun i => hH _ (hKmem i)
  let R : ℕ → Set X := fun i => vennRegion K i i
  have hRinf : ∀ i, (R i).Infinite := fun i => vennRegion_infinite K hKinf i i
  have hRsub : ∀ i, R i ⊆ K i := fun i => vennRegion_subset K i i
  have hRcases : ∀ i j, j < i → R i ⊆ K j ∨ Disjoint (R i) (K j) :=
    fun i j hji => vennRegion_cases K i i j hji
  obtain ⟨t, htR, htinj⟩ := exists_injective_choice hRinf
  refine ⟨Generator.ofFun fun σ => Generic.subclassCore
    {L | ∃ i, L = K i ∧ t i ∈ supp σ ∧ supp σ ⊆ K i}, ?_⟩
  rw [GTDWith_le_iff]
  intro L hL
  rw [hKH] at hL
  obtain ⟨i, rfl⟩ := hL
  refine ⟨{t i}, ⟨?_, ?_⟩, by simp⟩
  · simpa using hRsub i (htR i)
  intro σ hσ hTσ
  have hti : t i ∈ supp σ := hTσ (by simp)
  let I : Set ℕ := {i' | t i' ∈ supp σ ∧ supp σ ⊆ K i'}
  have hIfin : I.Finite :=
    ((supp_finite σ).preimage htinj.injOn).subset (fun i' hi' => hi'.1)
  have hiI : i ∈ I := ⟨hti, hσ⟩
  obtain ⟨M, hMI, hMmax⟩ := Set.exists_max_image I id hIfin ⟨i, hiI⟩
  have hcore : R M ⊆ Generic.subclassCore
      {L | ∃ i, L = K i ∧ t i ∈ supp σ ∧ supp σ ⊆ K i} := by
    rintro x hx L ⟨i', rfl, hti', hσi'⟩
    have hle : i' ≤ M := hMmax i' ⟨hti', hσi'⟩
    rcases hle.lt_or_eq with hlt | heq
    · rcases hRcases M i' hlt with h | h
      · exact h hx
      · exact absurd (hσi' hMI.1) (fun hm => Set.disjoint_left.1 h (htR M) hm |>.elim)
    · subst heq; exact hRsub _ hx
  have hinf : (Generic.subclassCore
      {L | ∃ i, L = K i ∧ t i ∈ supp σ ∧ supp σ ⊆ K i}).Infinite :=
    (hRinf M).mono hcore
  rw [Generator.ofFun_apply_of_infinite hinf]
  intro x hx
  exact hx (K i) ⟨i, rfl, hti, hσ⟩

/-! ## Theorem 5.7, first separation -/

theorem coSingletonNatClass_gtd_le_one :
    GTD CharikarPabbaraju.coSingletonNatClass ≤ 1 :=
  (iInf_le _ aboveMaxGenerator).trans coSingletonNatClass_gtdWith_le_one

theorem coSingletonNatClass_sgtd_eq_top :
    SGTD CharikarPabbaraju.coSingletonNatClass = ⊤ :=
  sgtd_eq_top_of_not_stable coSingletonNatClass_not_stable

/-! ## Theorem 5.9 -/

theorem cgtd_eq_zero_of_core_infinite {H : Set (Set X)}
    (h : (Generic.subclassCore H).Infinite) : CGTD H = 0 := by
  have h0 : CGTD H ≤ ((0 : ℕ) : ℕ∞) := by
    rw [CGTD_le_iff]
    intro K _
    refine ⟨∅, ⟨by simp, ?_⟩, by simp⟩
    have : Generic.commonCore H (∅ : Finset X) = Generic.subclassCore H := by
      ext x
      simp [Generic.commonCore, Generic.subclassCore, Generic.versionSpace]
    rw [this]
    exact h
  simpa using h0

theorem cgtd_le_one_of_finite {H : Set (Set X)} (hH : Generic.UUS H) (hfin : H.Finite) :
    CGTD H ≤ 1 := by
  classical
  have h1 : CGTD H ≤ ((1 : ℕ) : ℕ∞) := by
    rw [CGTD_le_iff]
    intro L hL
    let 𝒮 : Set (Set (Set X)) :=
      {S | S ⊆ H ∧ L ∈ S ∧ (Generic.subclassCore S).Finite}
    have h𝒮 : 𝒮.Finite := hfin.finite_subsets.subset (fun S hS => hS.1)
    have hB : (⋃ S ∈ 𝒮, Generic.subclassCore S).Finite :=
      h𝒮.biUnion (fun S hS => hS.2.2)
    have hLinf : L.Infinite := hH L hL
    obtain ⟨t, htL, htB⟩ := (hLinf.diff hB).nonempty
    refine ⟨{t}, ⟨by simpa using htL, ?_⟩, by simp⟩
    intro hfinite
    apply htB
    simp only [Set.mem_iUnion]
    refine ⟨Generic.versionSpace H {t}, ⟨fun L' hL' => hL'.1, ⟨hL, by simpa using htL⟩, hfinite⟩, ?_⟩
    intro L' hL'
    exact hL'.2 (by simp)
  simpa using h1

theorem finite_dimensions [Countable X] [Infinite X] {H : Set (Set X)}
    (hH : Generic.UUS H) (hfin : H.Finite) :
    ((Generic.subclassCore H).Infinite →
      GTD H = 0 ∧ SGTD H = 0 ∧ SNCPlus H = 0 ∧ CGTD H = 0) ∧
    ((Generic.subclassCore H).Finite →
      GTD H = 1 ∧ SGTD H = 1 ∧ SNCPlus H = 1 ∧ CGTD H = 1) := by
  have c1 := gtd_le_sgtd H
  have c2 := sgtd_le_sncPlus H
  have c3 := sncPlus_le_cgtd H
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h0 := cgtd_eq_zero_of_core_infinite h
    rw [h0] at c3
    have a : SNCPlus H = 0 := le_antisymm c3 (zero_le _)
    rw [a] at c2
    have b : SGTD H = 0 := le_antisymm c2 (zero_le _)
    rw [b] at c1
    exact ⟨le_antisymm c1 (zero_le _), b, a, h0⟩
  · have g1 := one_le_gtd_of_core_finite h
    have g2 := cgtd_le_one_of_finite hH hfin
    exact ⟨le_antisymm (c1.trans (c2.trans (c3.trans g2))) g1,
      le_antisymm (c2.trans (c3.trans g2)) (g1.trans c1),
      le_antisymm (c3.trans g2) (g1.trans (c1.trans c2)),
      le_antisymm g2 (g1.trans (c1.trans (c2.trans c3)))⟩

end GenLimit.StableCertifiableGeneration
