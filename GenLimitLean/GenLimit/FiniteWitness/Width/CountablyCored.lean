import GenLimit.FiniteWitness.Width.CoverConditions

/-!
# Countably cored classes

A class is countably cored when countably many infinite sets suffice to place one of them inside
every member; equivalently, it is a countable union of subclasses with infinite common
intersection. A valid finite witness assignment exhibits such cores (the active core at a
member's own witness), so ordinary generation in the limit implies countable coredness, and so
do both EUC cover conditions of Li--Raman--Tewari. A quadratically sparse transversal shows that
neither all infinite subsets of `ℕ` nor the density-one subsets of `ℕ` are countably cored.
-/

namespace GenLimit.FiniteWitness

variable {α : Type*}

/-- Every member contains one of countably many infinite sets. -/
def CountablyCored (H : Set (Set α)) : Prop :=
  ∃ C : Set (Set α), C.Countable ∧ (∀ K ∈ C, K.Infinite) ∧ ∀ L ∈ H, ∃ K ∈ C, K ⊆ L

/-- Countable coredness is a countable cover by subclasses with infinite common intersection. -/
theorem countablyCored_iff_countable_union (H : Set (Set α)) :
    CountablyCored H ↔
      ∃ 𝒦 : Set (Set (Set α)), 𝒦.Countable ∧ H = ⋃₀ 𝒦 ∧ ∀ K ∈ 𝒦, (⋂₀ K).Infinite := by
  constructor
  · rintro ⟨C, hC, hinf, hcov⟩
    refine ⟨(fun K => {L | L ∈ H ∧ K ⊆ L}) '' C, hC.image _, ?_, ?_⟩
    · ext L
      constructor
      · intro hL
        obtain ⟨K, hK, hKL⟩ := hcov L hL
        exact ⟨_, ⟨K, hK, rfl⟩, hL, hKL⟩
      · rintro ⟨_, ⟨K, _, rfl⟩, hL, _⟩
        exact hL
    · rintro _ ⟨K, hK, rfl⟩
      exact (hinf K hK).mono (fun x hx L hL => hL.2 hx)
  · rintro ⟨𝒦, h𝒦, hcover, hinf⟩
    refine ⟨(fun K => ⋂₀ K) '' 𝒦, h𝒦.image _, ?_, ?_⟩
    · rintro _ ⟨K, hK, rfl⟩
      exact hinf K hK
    · intro L hL
      have hL' : L ∈ ⋃₀ 𝒦 := hcover ▸ hL
      obtain ⟨K, hK, hLK⟩ := hL'
      exact ⟨⋂₀ K, ⟨K, hK, rfl⟩, Set.sInter_subset_of_mem hLK⟩

/-- Members of a countably cored class are infinite, since each contains an infinite core. -/
theorem CountablyCored.uus {H : Set (Set α)} (h : CountablyCored H) : Generic.UUS H := by
  obtain ⟨_, _, hinf, hcov⟩ := h
  intro L hL
  obtain ⟨K, hK, hKL⟩ := hcov L hL
  exact (hinf K hK).mono hKL

/-- A countable class of infinite sets is its own family of cores. -/
theorem countablyCored_of_countable {H : Set (Set α)} (hH : H.Countable)
    (hUUS : Generic.UUS H) : CountablyCored H :=
  ⟨H, hH, hUUS, fun L hL => ⟨L, hL, subset_rfl⟩⟩

theorem CountablyCored.mono {H G : Set (Set α)} (hH : CountablyCored H) (hGH : G ⊆ H) :
    CountablyCored G := by
  obtain ⟨C, hC, hinf, hcov⟩ := hH
  exact ⟨C, hC, hinf, fun L hL => hcov L (hGH hL)⟩

theorem CountablyCored.union {H G : Set (Set α)} (hH : CountablyCored H)
    (hG : CountablyCored G) : CountablyCored (H ∪ G) := by
  obtain ⟨C, hC, hCinf, hCcov⟩ := hH
  obtain ⟨D, hD, hDinf, hDcov⟩ := hG
  refine ⟨C ∪ D, hC.union hD, fun K hK => hK.elim (hCinf K) (hDinf K), ?_⟩
  rintro L (hL | hL)
  · obtain ⟨K, hK, hKL⟩ := hCcov L hL
    exact ⟨K, Or.inl hK, hKL⟩
  · obtain ⟨K, hK, hKL⟩ := hDcov L hL
    exact ⟨K, Or.inr hK, hKL⟩

/-- Countable coredness is closed under countable unions. -/
theorem countablyCored_iUnion {ι : Sort*} [Countable ι] {H : ι → Set (Set α)}
    (h : ∀ i, CountablyCored (H i)) : CountablyCored (⋃ i, H i) := by
  choose C hC hinf hcov using h
  refine ⟨⋃ i, C i, Set.countable_iUnion hC, ?_, ?_⟩
  · intro K hK
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hK
    exact hinf i K hi
  · intro L hL
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hL
    obtain ⟨K, hK, hKL⟩ := hcov i L hi
    exact ⟨K, Set.mem_iUnion.mpr ⟨i, hK⟩, hKL⟩

/-- A valid finite witness assignment exhibits countably many cores: each target contains the
active core at its own witness. -/
theorem HasFiniteWitnesses.countablyCored [Countable α] {H : Set (Set α)}
    (h : HasFiniteWitnesses H) : CountablyCored H := by
  obtain ⟨T, hpos, hcore⟩ := h
  have hact : ∀ L ∈ H, L ∈ active H T (T L) :=
    fun L hL => ⟨hL, Finset.Subset.refl _, hpos L hL⟩
  refine ⟨(fun L => activeCore H T (T L)) '' H, ?_, ?_, ?_⟩
  · apply (Set.countable_range (fun S : Finset α => activeCore H T S)).mono
    rintro _ ⟨L, _, rfl⟩
    exact ⟨T L, rfl⟩
  · rintro _ ⟨L, hL, rfl⟩
    exact hcore (T L) ⟨L, hact L hL⟩
  · intro L hL
    exact ⟨_, ⟨L, hL, rfl⟩, fun x hx => hx L (hact L hL)⟩

/-- Ordinary generation in the limit forces countably many cores. -/
theorem generatable_countablyCored [Countable α] [Infinite α] {H : Set (Set α)}
    (hUUS : Generic.UUS H) (h : Generic.GeneratableInLimit H) : CountablyCored H :=
  ((ordinary_iff_finiteWitnesses H hUUS).mp h).countablyCored

/-- An EUC class is countably cored: each member contains the positive closure of its own EUC
witness. -/
theorem EventuallyUnboundedClosure.countablyCored [Countable α] {H : Set (Set α)}
    (h : EventuallyUnboundedClosure H) : CountablyCored H := by
  refine ⟨{K | K.Infinite} ∩ Set.range (positiveClosure H), ?_, fun K hK => hK.1, ?_⟩
  · exact (Set.countable_range _).mono Set.inter_subset_right
  · intro L hL
    obtain ⟨F, hFL, hC⟩ := h L hL
    exact ⟨positiveClosure H F, ⟨hC, F, rfl⟩, fun x hx => hx L hL hFL⟩

/-- The hypothesis of Theorem 44 of Li--Raman--Tewari forces countably many cores. -/
theorem HasIncreasingEUCCover.countablyCored [Countable α] {H : Set (Set α)}
    (h : HasIncreasingEUCCover H) : CountablyCored H := by
  obtain ⟨K, _, hcover, hEUC⟩ := h
  rw [hcover]
  exact countablyCored_iUnion fun n => (hEUC n).countablyCored

/-- The hypothesis of Theorem 42 of Li--Raman--Tewari forces countably many cores. -/
theorem IsFiniteEUCUnion.countablyCored [Countable α] {H : Set (Set α)}
    (h : IsFiniteEUCUnion H) : CountablyCored H := by
  obtain ⟨k, K, hcover, hEUC⟩ := h
  rw [hcover]
  exact countablyCored_iUnion fun i => (hEUC i).countablyCored

/-! ### Sparse transversals -/

/-- One point from each infinite set of a sequence, the `i`-th point at least `(i + 1)²`. -/
theorem exists_sparse_transversal (c : ℕ → Set ℕ) :
    ∃ y : ℕ → ℕ, (∀ i, (c i).Infinite → y i ∈ c i) ∧ ∀ i, (i + 1) * (i + 1) ≤ y i := by
  have h : ∀ i, ∃ b, ((c i).Infinite → b ∈ c i) ∧ (i + 1) * (i + 1) ≤ b := by
    intro i
    by_cases hi : (c i).Infinite
    · obtain ⟨b, hb, hlt⟩ := hi.exists_gt ((i + 1) * (i + 1))
      exact ⟨b, fun _ => hb, hlt.le⟩
    · exact ⟨(i + 1) * (i + 1), fun h => absurd h hi, le_rfl⟩
  choose y hy hbound using h
  exact ⟨y, hy, hbound⟩

/-- A quadratically sparse sequence has at most `√n` values below `n`. -/
theorem card_filter_le_sqrt_of_sparse {y : ℕ → ℕ} (hy : ∀ i, (i + 1) * (i + 1) ≤ y i)
    (p : ℕ → Prop) [DecidablePred p] (hp : ∀ x, p x → x ∈ Set.range y) (n : ℕ) :
    ((Finset.range n).filter p).card ≤ Nat.sqrt n := by
  calc ((Finset.range n).filter p).card
      ≤ ((Finset.range (Nat.sqrt n)).image y).card := by
        apply Finset.card_le_card
        intro x hx
        obtain ⟨hxn, hpx⟩ := Finset.mem_filter.mp hx
        obtain ⟨i, rfl⟩ := hp _ hpx
        refine Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr ?_, rfl⟩
        exact Nat.le_sqrt.mpr ((hy i).trans (Finset.mem_range.mp hxn).le)
    _ ≤ (Finset.range (Nat.sqrt n)).card := Finset.card_image_le
    _ = Nat.sqrt n := Finset.card_range _

/-- The complement of a quadratically sparse sequence is infinite. -/
theorem infinite_compl_range_of_sparse {y : ℕ → ℕ} (hy : ∀ i, (i + 1) * (i + 1) ≤ y i) :
    (Set.range y)ᶜ.Infinite := by
  classical
  intro hfin
  let k := hfin.toFinset.card
  let n := (k + 2) * (k + 2)
  have hin : ((Finset.range n).filter (· ∈ Set.range y)).card ≤ k + 2 := by
    have := card_filter_le_sqrt_of_sparse hy (· ∈ Set.range y) (fun _ hx => hx) n
    rwa [Nat.sqrt_eq] at this
  have hout : ((Finset.range n).filter (fun x => ¬ x ∈ Set.range y)).card ≤ k :=
    Finset.card_le_card fun x hx => hfin.mem_toFinset.mpr (Finset.mem_filter.mp hx).2
  have hsum := Finset.filter_card_add_filter_neg_card_eq_card
    (s := Finset.range n) (· ∈ Set.range y)
  rw [Finset.card_range] at hsum
  have : (k + 2) * (k + 2) ≤ k + 2 + k := by
    calc (k + 2) * (k + 2) = n := rfl
      _ ≤ k + 2 + k := by omega
  nlinarith

/-- Sparse avoidance: for countably many infinite subsets of `ℕ` there is an infinite set
containing none of them, namely the complement of a quadratically sparse transversal. -/
theorem allInfinite_not_countablyCored : ¬ CountablyCored (allInfinite ℕ) := by
  rintro ⟨C, hC, hinf, hcov⟩
  obtain ⟨c, hc⟩ := Set.countable_iff_exists_subset_range.mp hC
  obtain ⟨y, hyc, hy⟩ := exists_sparse_transversal c
  obtain ⟨K, hK, hKL⟩ := hcov _ (infinite_compl_range_of_sparse hy)
  obtain ⟨i, rfl⟩ := hc hK
  exact hKL (hyc i (hinf _ hK)) ⟨i, rfl⟩

/-- The endpoint `allInfinite_no_finiteWitnesses` on `ℕ`, reproved through countable cores. -/
theorem allInfinite_no_finiteWitnesses' : ¬ HasFiniteWitnesses (allInfinite ℕ) :=
  fun h => allInfinite_not_countablyCored h.countablyCored

/-! ### Density one -/

section Density

open Classical in
/-- `L` has natural density one. -/
def densityOne (L : Set ℕ) : Prop :=
  Filter.Tendsto (fun n : ℕ => (((Finset.range n).filter (· ∈ L)).card : ℝ) / n)
    Filter.atTop (nhds 1)

/-- The density-one subsets of `ℕ`. -/
def densityOneClass : Set (Set ℕ) := {L | densityOne L}

open Classical in
/-- A finite set has density zero, so a density-one set is infinite. -/
theorem infinite_of_densityOne {L : Set ℕ} (h : densityOne L) : L.Infinite := by
  intro hfin
  have hle : ∀ n : ℕ, (((Finset.range n).filter (· ∈ L)).card : ℝ) / n ≤
      (hfin.toFinset.card : ℝ) / n := by
    intro n
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    exact_mod_cast Finset.card_le_card
      fun x hx => hfin.mem_toFinset.mpr (Finset.mem_filter.mp hx).2
  have := le_of_tendsto_of_tendsto' h (tendsto_const_div_atTop_nhds_zero_nat _) hle
  norm_num at this

theorem densityOneClass_uus : Generic.UUS densityOneClass :=
  fun _ hL => infinite_of_densityOne hL

theorem densityOneClass_subset_allInfinite : densityOneClass ⊆ allInfinite ℕ :=
  fun _ hL => infinite_of_densityOne hL

/-- `√n / n → 0`. -/
theorem tendsto_natSqrt_div_atTop :
    Filter.Tendsto (fun n : ℕ => (Nat.sqrt n : ℝ) / n) Filter.atTop (nhds 0) := by
  have hsqrt : Filter.Tendsto (fun n : ℕ => Nat.sqrt n) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b * b, fun n hn => Nat.le_sqrt.mpr hn⟩
  have hinv : Filter.Tendsto (fun n : ℕ => 1 / (Nat.sqrt n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp hsqrt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv ?_ ?_
  · exact Filter.Eventually.of_forall fun n => by positivity
  · filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    have h1 : 0 < Nat.sqrt n := Nat.sqrt_pos.mpr hn
    rw [div_le_div_iff₀ (by exact_mod_cast hn) (by exact_mod_cast h1), one_mul]
    exact_mod_cast Nat.sqrt_le n

open Classical in
/-- A set missing at most `√n` points below each `n` has density one. -/
theorem densityOne_of_card_notMem_le_sqrt {L : Set ℕ}
    (h : ∀ n, ((Finset.range n).filter (· ∉ L)).card ≤ Nat.sqrt n) : densityOne L := by
  have hlow : Filter.Tendsto (fun n : ℕ => 1 - (Nat.sqrt n : ℝ) / n) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_natSqrt_div_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hsum := Finset.filter_card_add_filter_neg_card_eq_card
      (s := Finset.range n) (· ∈ L)
    rw [Finset.card_range] at hsum
    have hsum' : (((Finset.range n).filter (· ∈ L)).card : ℝ) +
        ((Finset.range n).filter (· ∉ L)).card = n := by exact_mod_cast hsum
    have hb : (((Finset.range n).filter (· ∉ L)).card : ℝ) ≤ Nat.sqrt n := by
      exact_mod_cast h n
    rw [le_div_iff₀ hn', sub_mul, div_mul_cancel₀ _ hn'.ne', one_mul]
    linarith
  · refine Filter.Eventually.of_forall fun n => div_le_one_of_le₀ ?_ (Nat.cast_nonneg n)
    exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range n).le

/-- The complement of a quadratically sparse sequence has density one. -/
theorem densityOne_compl_range_of_sparse {y : ℕ → ℕ} (hy : ∀ i, (i + 1) * (i + 1) ≤ y i) :
    densityOne (Set.range y)ᶜ := by
  classical
  apply densityOne_of_card_notMem_le_sqrt
  intro n
  convert card_filter_le_sqrt_of_sparse hy (· ∉ (Set.range y)ᶜ)
    (fun _ hx => Set.notMem_compl_iff.mp hx) n

/-- No countable family of infinite sets supplies a core for every density-one set. -/
theorem densityOne_not_countablyCored : ¬ CountablyCored densityOneClass := by
  rintro ⟨C, hC, hinf, hcov⟩
  obtain ⟨c, hc⟩ := Set.countable_iff_exists_subset_range.mp hC
  obtain ⟨y, hyc, hy⟩ := exists_sparse_transversal c
  obtain ⟨K, hK, hKL⟩ := hcov _ (densityOne_compl_range_of_sparse hy)
  obtain ⟨i, rfl⟩ := hc hK
  exact hKL (hyc i (hinf _ hK)) ⟨i, rfl⟩

theorem densityOne_no_finiteWitnesses : ¬ HasFiniteWitnesses densityOneClass :=
  fun h => densityOne_not_countablyCored h.countablyCored

/-- The density-one subsets of `ℕ` are not generatable in the limit. -/
theorem densityOne_not_generatable : ¬ Generic.GeneratableInLimit densityOneClass :=
  fun h => densityOne_not_countablyCored (generatable_countablyCored densityOneClass_uus h)

end Density

end GenLimit.FiniteWitness
