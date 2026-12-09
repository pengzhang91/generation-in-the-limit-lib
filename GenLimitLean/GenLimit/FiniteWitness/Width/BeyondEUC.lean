import GenLimit.FiniteWitness.Width.CoverConditions

/-!
# A width-one class without an increasing EUC cover

The universe is `ℕ ⊕ (ℕ × ℕ)`: `inl b` is the point `b` of a shared block `B`, and
`inr (j, i)` is the point `c^j_i` of the block `C_j`. The class consists of the pairwise
disjoint blocks `C_j` and, for every `f : ℕ → ℕ`, the language
`M_f = B ∪ {c^j_i : i < f j}`.

Singleton witnesses separate the two kinds of targets, so the width is one. An increasing
cover by EUC classes, however, can bound the depths `f j` of the layer containing `C_j` only
by countably many functions, and a diagonal `f` escapes all of them.
-/

namespace GenLimit.FiniteWitness.BeyondEUC

open GenLimit.FiniteWitness

/-- `inl b` is a point of the shared block; `inr (j, i)` is the point `c^j_i`. -/
abbrev Point := ℕ ⊕ (ℕ × ℕ)

/-- The block `C_j`. -/
def block (j : ℕ) : Set Point := Sum.elim (fun _ => False) (fun p => p.1 = j)

/-- The language `M_f`, which contains the shared block and the first `f j` points of `C_j`. -/
def upper (f : ℕ → ℕ) : Set Point := Sum.elim (fun _ => True) (fun p => p.2 < f p.1)

/-- The separating class of blocks and upper languages. -/
def family : Set (Set Point) := Set.range block ∪ Set.range upper

theorem inl_notMem_block (b j : ℕ) : (Sum.inl b : Point) ∉ block j := fun h => h

theorem inr_mem_block {p : ℕ × ℕ} {j : ℕ} : (Sum.inr p : Point) ∈ block j ↔ p.1 = j :=
  Iff.rfl

theorem inl_mem_upper (b : ℕ) (f : ℕ → ℕ) : (Sum.inl b : Point) ∈ upper f := trivial

theorem inr_mem_upper {p : ℕ × ℕ} {f : ℕ → ℕ} : (Sum.inr p : Point) ∈ upper f ↔ p.2 < f p.1 :=
  Iff.rfl

theorem block_infinite (j : ℕ) : (block j).Infinite := by
  have hinj : Function.Injective (fun i : ℕ => (Sum.inr (j, i) : Point)) := by
    intro a b h
    simpa using h
  exact Set.infinite_of_injective_forall_mem hinj (fun i => inr_mem_block.mpr rfl)

theorem range_inl_infinite : (Set.range (Sum.inl : ℕ → Point)).Infinite :=
  Set.infinite_range_of_injective Sum.inl_injective

theorem upper_infinite (f : ℕ → ℕ) : (upper f).Infinite :=
  range_inl_infinite.mono (by rintro _ ⟨b, rfl⟩; exact inl_mem_upper b f)

theorem family_uus : Generic.UUS family := by
  rintro L (⟨j, rfl⟩ | ⟨f, rfl⟩)
  · exact block_infinite j
  · exact upper_infinite f

theorem block_injective : Function.Injective block := by
  intro j j' h
  have hmem : (Sum.inr (j, 0) : Point) ∈ block j' := h ▸ inr_mem_block.mpr rfl
  exact inr_mem_block.mp hmem

theorem upper_ne_block (f : ℕ → ℕ) (j : ℕ) : upper f ≠ block j := by
  intro h
  exact inl_notMem_block 0 j (h ▸ inl_mem_upper 0 f)

/-- A block and an upper language meet in finitely many points. -/
theorem block_inter_upper_finite (j : ℕ) (f : ℕ → ℕ) : (block j ∩ upper f).Finite := by
  apply ((Finset.range (f j)).image (fun i => (Sum.inr (j, i) : Point))).finite_toSet.subset
  rintro (b | ⟨a, i⟩) ⟨hb, hu⟩
  · exact absurd hb (inl_notMem_block b j)
  · have ha : a = j := inr_mem_block.mp hb
    subst ha
    have hi : i < f a := inr_mem_upper.mp hu
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    exact ⟨i, hi, rfl⟩

/-- The singleton witness assignment: `c^j_0` for a block and `b_0` for an upper language. -/
noncomputable def assignment (L : Set Point) : Finset Point := by
  classical
  exact if h : ∃ j, L = block j then {Sum.inr (h.choose, 0)} else {Sum.inl 0}

theorem assignment_block (j : ℕ) : assignment (block j) = {Sum.inr (j, 0)} := by
  classical
  have h : ∃ j', block j = block j' := ⟨j, rfl⟩
  have hc : h.choose = j := (block_injective h.choose_spec).symm
  simp only [assignment, dif_pos h, hc]

theorem assignment_upper (f : ℕ → ℕ) : assignment (upper f) = {Sum.inl 0} := by
  classical
  have h : ¬ ∃ j, upper f = block j := fun ⟨j, hj⟩ => upper_ne_block f j hj
  simp only [assignment, dif_neg h]

theorem assignment_positive : Positive family assignment := by
  rintro L (⟨j, rfl⟩ | ⟨f, rfl⟩)
  · rw [assignment_block]
    intro x hx
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at hx
    subst hx
    exact inr_mem_block.mpr rfl
  · rw [assignment_upper]
    intro x hx
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at hx
    subst hx
    exact inl_mem_upper 0 f

/-- An active block is the only active target. -/
theorem active_eq_of_block_active {S : Finset Point} {j : ℕ}
    (hj : block j ∈ active family assignment S) {L : Set Point}
    (hL : L ∈ active family assignment S) : L = block j := by
  rcases hL.1 with ⟨j', rfl⟩ | ⟨f, rfl⟩
  · have hmem : (Sum.inr (j', 0) : Point) ∈ S := by
      have := hL.2.1
      rw [assignment_block] at this
      exact this (Finset.mem_singleton_self _)
    have hj' : j' = j := inr_mem_block.mp (hj.2.2 hmem)
    rw [hj']
  · have hmem : (Sum.inl 0 : Point) ∈ S := by
      have := hL.2.1
      rw [assignment_upper] at this
      exact this (Finset.mem_singleton_self _)
    exact absurd (hj.2.2 hmem) (inl_notMem_block 0 j)

theorem assignment_valid : Valid family assignment := by
  refine ⟨assignment_positive, ?_⟩
  intro S hS
  by_cases hblock : ∃ j, block j ∈ active family assignment S
  · obtain ⟨j, hj⟩ := hblock
    apply (block_infinite j).mono
    intro x hx L hL
    rw [active_eq_of_block_active hj hL]
    exact hx
  · push_neg at hblock
    apply range_inl_infinite.mono
    rintro _ ⟨b, rfl⟩ L hL
    rcases hL.1 with ⟨j, rfl⟩ | ⟨f, rfl⟩
    · exact absurd hL (hblock j)
    · exact inl_mem_upper b f

theorem assignment_card (L : Set Point) : (assignment L).card ≤ 1 := by
  classical
  unfold assignment
  split_ifs <;> simp

theorem hasBoundedWitnesses_one : HasBoundedWitnesses family 1 :=
  ⟨assignment, assignment_valid, fun L _ => assignment_card L⟩

theorem core_empty : ⋂₀ family = ∅ := by
  ext x
  simp only [Set.mem_sInter, Set.mem_empty_iff_false, iff_false]
  intro hx
  have h0 := hx (block 0) (Or.inl ⟨0, rfl⟩)
  have h1 := hx (block 1) (Or.inl ⟨1, rfl⟩)
  rcases x with b | ⟨a, i⟩
  · exact inl_notMem_block b 0 h0
  · have ha0 : a = 0 := inr_mem_block.mp h0
    have ha1 : a = 1 := inr_mem_block.mp h1
    omega

/-- The class has separation width exactly one. -/
theorem width_eq_one : separationWidth family = finiteValue 1 := by
  refine width_eq_finite_of_bounds hasBoundedWitnesses_one ?_
  intro q hq
  by_contra hlt
  have hq0 : q = 0 := by omega
  subst hq0
  have hcore := (bounded_zero_iff_core_infinite family).mp hq
  rw [core_empty] at hcore
  exact hcore Set.finite_empty

theorem generatable : Generic.GeneratableInLimit family :=
  (ordinary_iff_finiteWitnesses family family_uus).mpr assignment_valid.hasFiniteWitnesses

/-- A bound for the indices occurring in a finite subset of a block. -/
def indexBound (x : Point) : ℕ := Sum.elim (fun _ => 0) (fun p => p.2 + 1) x

/-- In an EUC layer containing `C_j`, the upper languages have bounded depth at `j`. -/
theorem depth_bound {K : Set (Set Point)} (hK : EventuallyUnboundedClosure K) {j : ℕ}
    (hj : block j ∈ K) : ∃ N : ℕ, ∀ f, upper f ∈ K → f j < N := by
  obtain ⟨F, hFL, hC⟩ := hK (block j) hj
  refine ⟨F.sup indexBound, fun f hf => ?_⟩
  by_contra hle
  push_neg at hle
  have hFu : (↑F : Set Point) ⊆ upper f := by
    rintro (b | ⟨a, i⟩) hx
    · exact absurd (hFL hx) (inl_notMem_block b j)
    · have ha : a = j := inr_mem_block.mp (hFL hx)
      subst ha
      have hi : indexBound (Sum.inr (a, i)) ≤ F.sup indexBound := Finset.le_sup hx
      simp only [indexBound, Sum.elim_inr] at hi
      exact inr_mem_upper.mpr (show i < f a by omega)
  apply hC
  apply (block_inter_upper_finite j f).subset
  intro y hy
  exact ⟨hy (block j) hj hFL, hy (upper f) hf hFu⟩

/-- No monotone sequence of EUC classes covers the separating class. -/
theorem no_increasing_euc_cover_of_subset (K : ℕ → Set (Set Point)) (hmono : Monotone K)
    (hcover : family ⊆ ⋃ n, K n) (hEUC : ∀ n, EventuallyUnboundedClosure (K n)) : False := by
  have hlayer : ∀ j, ∃ n, block j ∈ K n :=
    fun j => Set.mem_iUnion.mp (hcover (Or.inl ⟨j, rfl⟩))
  choose n₀ hn₀ using hlayer
  have hbound : ∀ j n, n₀ j ≤ n → ∃ N : ℕ, ∀ f, upper f ∈ K n → f j < N :=
    fun j n h => depth_bound (hEUC n) (hmono h (hn₀ j))
  choose ψ hψ using hbound
  let g : ℕ → ℕ := fun j => ψ j (max j (n₀ j)) (le_max_right _ _)
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (hcover (Or.inr ⟨g, rfl⟩))
  have hmem : upper g ∈ K (max m (n₀ m)) := hmono (le_max_left _ _) hm
  exact lt_irrefl _ (hψ m (max m (n₀ m)) (le_max_right _ _) g hmem)

/-- Any class containing the separating class lacks an increasing EUC cover. -/
theorem not_hasIncreasingEUCCover_of_superset {H : Set (Set Point)} (hH : family ⊆ H) :
    ¬ HasIncreasingEUCCover H := by
  rintro ⟨K, hmono, hcover, hEUC⟩
  exact no_increasing_euc_cover_of_subset K hmono (hcover ▸ hH) hEUC

theorem not_hasIncreasingEUCCover : ¬ HasIncreasingEUCCover family :=
  not_hasIncreasingEUCCover_of_superset subset_rfl

/-- The blocks form an EUC class: one point of a block excludes every other block. -/
theorem blocks_euc : EventuallyUnboundedClosure (Set.range block) := by
  rintro L ⟨j, rfl⟩
  refine ⟨{Sum.inr (j, 0)}, ?_, ?_⟩
  · intro x hx
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at hx
    subst hx
    exact inr_mem_block.mpr rfl
  · apply (block_infinite j).mono
    rintro x hx M ⟨j', rfl⟩ hM
    have hj : j = j' := inr_mem_block.mp (hM (Finset.mem_coe.mpr (Finset.mem_singleton_self _)))
    subst hj
    exact hx

/-- The upper languages share the block `B`, so they form an EUC class. -/
theorem uppers_euc : EventuallyUnboundedClosure (Set.range upper) := by
  apply euc_of_core_infinite
  apply range_inl_infinite.mono
  rintro _ ⟨b, rfl⟩ M ⟨f, rfl⟩
  exact inl_mem_upper b f

/-- The separating class is the union of two EUC classes, so Theorem 42 of Li--Raman--Tewari
applies to it although Theorem 44 does not. -/
theorem isFiniteEUCUnion : IsFiniteEUCUnion family := by
  refine ⟨2, ![Set.range block, Set.range upper], ?_, ?_⟩
  · ext L
    simp only [family, Set.mem_union, Set.mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  · intro i
    fin_cases i
    · exact blocks_euc
    · exact uppers_euc

end GenLimit.FiniteWitness.BeyondEUC
