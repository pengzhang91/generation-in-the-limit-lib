import GenLimit.Paper31_BoundedMemory.CountableTransport
import GenLimit.Support.Asymptotics.RelativeDensity

/-!
# Temporal density aggregates and their memoryless collapse (Definition 8, Remark 4.9)

Source: Jon Kleinberg, Anay Mehrotra, Amin Saberi, and Grigoris Velegkas,
*On Language Generation in the Limit with Bounded Memory*,
arXiv:2605.30324v1, Section 4 (after Definition 8) and Remark 4.9.

Definition 8 lists four ways to aggregate the densities of the outputs
`G_1, G_2, ...` over time.  The paper keeps the weakest, the `limsup` over
time of the output upper density, and states that the other three collapse
to zero in its bounded-memory models even for small collections.  It also
states (Remark 4.9) that no positive upper-density guarantee holds uniformly
on a countable collection.

This file defines the four aggregates for an arbitrary output sequence,
shows that the selected one dominates the other three, and proves the
memoryless statements in the fixed ambient order of `ℕ`:

* the two lower-density aggregates have minimax value `0` for every size
  `k ≥ 3` (from Theorem 4.2);
* the `liminf` of upper density has minimax value `0` for every size `k ≥ 2`,
  witnessed by a target containing an infinite member of density zero;
* Remark 4.9: one countable collection, a disjoint-block union of the hard
  families of all sizes, defeats every positive `limsup` upper-density
  guarantee.
-/

namespace GenLimit.BoundedMemory

open Filter Set Function KleinbergWei

/-! ## The four temporal aggregates -/

/-- `liminf_t μ_low(G_t; K)`. -/
noncomputable def temporalLiminfLowerDensity
    (K : OrderedLanguage) (outputs : ℕ → Set ℕ) : ℝ :=
  liminf (fun t => K.lowerDensity (outputs t)) atTop

/-- `limsup_t μ_low(G_t; K)`. -/
noncomputable def temporalLimsupLowerDensity
    (K : OrderedLanguage) (outputs : ℕ → Set ℕ) : ℝ :=
  limsup (fun t => K.lowerDensity (outputs t)) atTop

/-- `liminf_t μ_up(G_t; K)`. -/
noncomputable def temporalLiminfUpperDensity
    (K : OrderedLanguage) (outputs : ℕ → Set ℕ) : ℝ :=
  liminf (fun t => K.upperDensity (outputs t)) atTop

/-- `limsup_t μ_up(G_t; K)`, the aggregate selected by the paper. -/
noncomputable def temporalLimsupUpperDensity
    (K : OrderedLanguage) (outputs : ℕ → Set ℕ) : ℝ :=
  limsup (fun t => K.upperDensity (outputs t)) atTop

theorem memorylessRunUpperDensity_eq_temporal
    (K : OrderedLanguage) (G : MemorylessSetGenerator ℕ) (s : ℕ → ℕ) :
    memorylessRunUpperDensity K G s =
      temporalLimsupUpperDensity K (fun t => G (s t)) :=
  rfl

theorem windowRunUpperDensity_eq_temporal
    (K : OrderedLanguage) {W : ℕ} (G : WindowSetGenerator ℕ W)
    (s : ℕ → ℕ) (hs : Injective s) :
    windowRunUpperDensity K G s hs =
      temporalLimsupUpperDensity K (fun start => G (windowAt s hs start W)) :=
  rfl

theorem bufferRunUpperDensity_eq_temporal
    (K : OrderedLanguage) {b : ℕ} (G : BufferSetGenerator ℕ b) (s : ℕ → ℕ) :
    bufferRunUpperDensity K G s =
      temporalLimsupUpperDensity K (fun t => bufferOutputAt G s t) :=
  rfl

/-- `μ_low(S; K) ≤ μ_up(S; K)`, as stated after Definition 8. -/
theorem orderedLowerDensity_le_upperDensity (K : OrderedLanguage) (A : Set ℕ) :
    K.lowerDensity A ≤ K.upperDensity A :=
  liminf_le_limsup (isBoundedUnder_of ⟨1, fun n => K.prefixRatio_le_one A n⟩)
    (isBoundedUnder_of ⟨0, fun n => K.prefixRatio_nonneg A n⟩)

/-- The four aggregates are ordered, and the selected `limsup` of upper
density is the weakest requirement: it dominates the other three. -/
theorem temporal_aggregates_le (K : OrderedLanguage) (outputs : ℕ → Set ℕ) :
    temporalLiminfLowerDensity K outputs ≤ temporalLimsupLowerDensity K outputs ∧
    temporalLiminfLowerDensity K outputs ≤ temporalLiminfUpperDensity K outputs ∧
    temporalLimsupLowerDensity K outputs ≤ temporalLimsupUpperDensity K outputs ∧
    temporalLiminfUpperDensity K outputs ≤ temporalLimsupUpperDensity K outputs := by
  have lo1 (t : ℕ) : K.lowerDensity (outputs t) ≤ 1 := K.lowerDensity_le_one _
  have lo0 (t : ℕ) : 0 ≤ K.lowerDensity (outputs t) := K.lowerDensity_nonneg _
  have up1 (t : ℕ) : K.upperDensity (outputs t) ≤ 1 := K.upperDensity_le_one _
  have up0 (t : ℕ) : 0 ≤ K.upperDensity (outputs t) := K.upperDensity_nonneg _
  refine ⟨liminf_le_limsup (isBoundedUnder_of ⟨1, lo1⟩) (isBoundedUnder_of ⟨0, lo0⟩),
    ?_, ?_, liminf_le_limsup (isBoundedUnder_of ⟨1, up1⟩) (isBoundedUnder_of ⟨0, up0⟩)⟩
  · exact liminf_le_liminf
      (Eventually.of_forall fun t => orderedLowerDensity_le_upperDensity K _)
      (isBoundedUnder_of ⟨0, lo0⟩) (isCoboundedUnder_ge_of_le atTop up1)
  · exact limsup_le_limsup
      (Eventually.of_forall fun t => orderedLowerDensity_le_upperDensity K _)
      (isCoboundedUnder_le_of_le atTop lo0) (isBoundedUnder_of ⟨1, up1⟩)

theorem temporalLiminfLowerDensity_nonneg (K : OrderedLanguage) (outputs : ℕ → Set ℕ) :
    0 ≤ temporalLiminfLowerDensity K outputs :=
  le_liminf_of_le (isCoboundedUnder_ge_of_le atTop fun _ => K.lowerDensity_le_one _)
    (Eventually.of_forall fun _ => K.lowerDensity_nonneg _)

theorem temporalLimsupLowerDensity_nonneg (K : OrderedLanguage) (outputs : ℕ → Set ℕ) :
    0 ≤ temporalLimsupLowerDensity K outputs :=
  le_limsup_of_frequently_le (Frequently.of_forall fun _ => K.lowerDensity_nonneg _)
    (isBoundedUnder_of ⟨1, fun _ => K.lowerDensity_le_one _⟩)

theorem temporalLiminfUpperDensity_nonneg (K : OrderedLanguage) (outputs : ℕ → Set ℕ) :
    0 ≤ temporalLiminfUpperDensity K outputs :=
  le_liminf_of_le (isCoboundedUnder_ge_of_le atTop fun _ => K.upperDensity_le_one _)
    (Eventually.of_forall fun _ => K.upperDensity_nonneg _)

/-- If the output lower density is eventually zero, both lower-density
aggregates vanish. -/
theorem temporal_lower_aggregates_eq_zero {K : OrderedLanguage}
    {outputs : ℕ → Set ℕ} (h : ∀ᶠ t in atTop, K.lowerDensity (outputs t) = 0) :
    temporalLiminfLowerDensity K outputs = 0 ∧
      temporalLimsupLowerDensity K outputs = 0 := by
  constructor
  · rw [temporalLiminfLowerDensity, liminf_congr h, liminf_const]
  · rw [temporalLimsupLowerDensity, limsup_congr h, limsup_const]

/-! ## Fixed-order memoryless guarantees for any aggregate -/

/-- Definition 9 in the fixed ambient order of `ℕ`, for an arbitrary temporal
aggregate of the memoryless outputs. -/
def FixedMemorylessAggregateGuarantee
    (aggregate : OrderedLanguage → (ℕ → Set ℕ) → ℝ) (k : ℕ) (σ : ℝ) : Prop :=
  ∀ (langs : Fin k → Set ℕ), Injective langs → ∀ hi : ∀ i, (langs i).Infinite,
    ∃ G : MemorylessSetGenerator ℕ, (∀ x, (G x).Infinite) ∧
      IsFinitelyRepeatingMemorylessGenerator G (Set.range langs) ∧
      ∀ i s, Generic.Presents s (langs i) → FinitelyRepeating s →
        σ ≤ aggregate (OrderedLanguage.canonical (langs i) (hi i)) (fun t => G (s t))

/-- The minimax value of an aggregate: the supremum of the guaranteed values. -/
noncomputable def fixedMemorylessAggregateValue
    (aggregate : OrderedLanguage → (ℕ → Set ℕ) → ℝ) (k : ℕ) : ℝ :=
  sSup {σ : ℝ | σ ∈ Icc 0 1 ∧ FixedMemorylessAggregateGuarantee aggregate k σ}

/-- With the selected aggregate this is the existing fixed-order property. -/
theorem fixedMemorylessAggregateGuarantee_limsupUpper_iff (k : ℕ) (σ : ℝ) :
    FixedMemorylessAggregateGuarantee temporalLimsupUpperDensity k σ ↔
      FixedMemorylessGuarantee k σ :=
  Iff.rfl

/-- The selected aggregate has the value of Theorem 4.1. -/
theorem fixedMemorylessAggregateValue_limsupUpper (k : ℕ) (hk : 1 ≤ k) :
    fixedMemorylessAggregateValue temporalLimsupUpperDensity k =
      1 / (Nat.choose (k - 1) ((k - 1) / 2) : ℝ) :=
  fixedOrder_memoryless k hk

private theorem aggregateValue_eq_zero
    (aggregate : OrderedLanguage → (ℕ → Set ℕ) → ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hnonneg : ∀ K outputs, 0 ≤ aggregate K outputs)
    (hnot : ∀ σ : ℝ, 0 < σ → ¬FixedMemorylessAggregateGuarantee aggregate k σ) :
    fixedMemorylessAggregateValue aggregate k = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  apply IsGreatest.csSup_eq
  refine ⟨⟨⟨le_rfl, zero_le_one⟩, ?_⟩, ?_⟩
  · intro langs _ hi
    exact ⟨canonicalDensityGenerator langs, canonicalDensityGenerator_infinite langs,
      canonicalDensityGenerator_succeeds langs, fun i s _ _ => hnonneg _ _⟩
  · intro σ hσ
    by_contra hpos
    exact hnot σ (lt_of_not_ge hpos) hσ.2

/-- The two lower-density aggregates collapse for every size `k ≥ 3`: their
fixed-order memoryless minimax value is `0`. -/
theorem fixedMemoryless_lower_aggregates_collapse (k : ℕ) (hk : 3 ≤ k) :
    fixedMemorylessAggregateValue temporalLiminfLowerDensity k = 0 ∧
      fixedMemorylessAggregateValue temporalLimsupLowerDensity k = 0 := by
  obtain ⟨langs, i, hinj, hi, hard⟩ := fixedOrder_zero_lowerDensity k hk
  have hzero (G : MemorylessSetGenerator ℕ)
      (hG : IsFinitelyRepeatingMemorylessGenerator G (Set.range langs)) :
      ∃ s : ℕ → ℕ, Generic.Presents s (langs i) ∧ FinitelyRepeating s ∧
        temporalLiminfLowerDensity (OrderedLanguage.canonical (langs i) (hi i))
            (fun t => G (s t)) = 0 ∧
          temporalLimsupLowerDensity (OrderedLanguage.canonical (langs i) (hi i))
            (fun t => G (s t)) = 0 := by
    let s := infiniteEnumeration (langs i) (hi i)
    have hp : Generic.Presents s (langs i) := infiniteEnumeration_presents _ _
    have hr : FinitelyRepeating s :=
      injective_finitelyRepeating (infiniteEnumeration_injective _ _)
    obtain ⟨T, hT⟩ := hard G hG s hp hr
    exact ⟨s, hp, hr, temporal_lower_aggregates_eq_zero
      (eventually_atTop.mpr ⟨T, fun t ht => hT t ht⟩)⟩
  constructor
  · apply aggregateValue_eq_zero _ (by omega) temporalLiminfLowerDensity_nonneg
    intro σ hσ hg
    obtain ⟨G, _, hG, hd⟩ := hg langs hinj hi
    obtain ⟨s, hp, hr, h0, -⟩ := hzero G hG
    have := hd i s hp hr
    rw [h0] at this
    linarith
  · apply aggregateValue_eq_zero _ (by omega) temporalLimsupLowerDensity_nonneg
    intro σ hσ hg
    obtain ⟨G, _, hG, hd⟩ := hg langs hinj hi
    obtain ⟨s, hp, hr, -, h0⟩ := hzero G hG
    have := hd i s hp hr
    rw [h0] at this
    linarith

/-! ## A sparse member forces the `liminf` of upper density to zero -/

/-- The squares `j^2, (j+1)^2, ...`. -/
def squareTail (j : ℕ) : Set ℕ :=
  Set.range fun m => (m + j) ^ 2

theorem squareTail_infinite (j : ℕ) : (squareTail j).Infinite := by
  have hmono : StrictMono fun m : ℕ => (m + j) ^ 2 :=
    fun a b hab => Nat.pow_lt_pow_left (by omega) (by norm_num)
  exact Set.infinite_range_of_injective hmono.injective

theorem squareTail_subset_squares (j : ℕ) :
    squareTail j ⊆ GenLimit.Support.PrescribedDensity.squares := by
  rintro _ ⟨m, rfl⟩
  exact ⟨m + j, by ring⟩

theorem two_not_mem_squareTail (j : ℕ) : 2 ∉ squareTail j := by
  rintro ⟨m, hm⟩
  have hm' : (m + j) ^ 2 = 2 := hm
  rcases Nat.lt_or_ge (m + j) 2 with h | h
  · have : (m + j) ^ 2 ≤ 1 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  · have : 2 ^ 2 ≤ (m + j) ^ 2 := Nat.pow_le_pow_left h 2
    omega

theorem squareTail_injective : Injective squareTail := by
  have hle {a b : ℕ} (h : squareTail a = squareTail b) : b ≤ a := by
    have ha : a ^ 2 ∈ squareTail b := h ▸ ⟨0, by simp⟩
    obtain ⟨m, hm⟩ := ha
    have : m + b = a := Nat.pow_left_injective (by norm_num) hm
    omega
  intro a b h
  exact le_antisymm (hle h.symm) (hle h)

theorem canonical_univ_upperDensity_squares :
    (OrderedLanguage.canonical Set.univ Set.infinite_univ).upperDensity
      GenLimit.Support.PrescribedDensity.squares = 0 := by
  have hratio : Tendsto (GenLimit.Support.PrescribedDensity.ratio
      (GenLimit.Support.PrescribedDensity.squares ∩ Set.univ)) atTop (nhds 0) := by
    rw [Set.inter_univ]
    exact GenLimit.Support.PrescribedDensity.squares_ratio_tendsto
  refine GenLimit.Support.RelativeDensity.upperDensity_zero_of_ambient Set.univ
    Set.infinite_univ _ 1 one_pos (Eventually.of_forall fun n => ?_) hratio
  rw [one_mul, Nat.cast_le, Nat.count_eq_card_filter_range]
  simp

/-- The size-`k` family `ℕ, 1², 2², ...`: the target `ℕ` and members made of
square tails. -/
def sparseMemberFamily (k : ℕ) : Fin k → Set ℕ :=
  fun i => if i.val = 0 then Set.univ else squareTail i.val

theorem sparseMemberFamily_injective (k : ℕ) : Injective (sparseMemberFamily k) := by
  intro i j h
  simp only [sparseMemberFamily] at h
  by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
  · exact Fin.ext (hi.trans hj.symm)
  · rw [if_pos hi, if_neg hj] at h
    exact absurd (h ▸ Set.mem_univ 2) (two_not_mem_squareTail _)
  · rw [if_neg hi, if_pos hj] at h
    exact absurd (h.symm ▸ Set.mem_univ 2) (two_not_mem_squareTail _)
  · rw [if_neg hi, if_neg hj] at h
    exact Fin.ext (squareTail_injective h)

theorem sparseMemberFamily_infinite (k : ℕ) (i : Fin k) :
    (sparseMemberFamily k i).Infinite := by
  unfold sparseMemberFamily
  split_ifs
  · exact Set.infinite_univ
  · exact squareTail_infinite _

/-- On the target `ℕ` of the sparse-member family, every successful
memoryless generator has `liminf_t μ_up(G_t; ℕ) = 0` on every exact
presentation, repeated or not. -/
theorem sparseMemberFamily_liminfUpper_eq_zero {k : ℕ} (hk : 2 ≤ k)
    (G : MemorylessSetGenerator ℕ)
    (hG : IsFinitelyRepeatingMemorylessGenerator G (Set.range (sparseMemberFamily k)))
    (s : ℕ → ℕ) (hp : Generic.Presents s Set.univ) :
    temporalLiminfUpperDensity (OrderedLanguage.canonical Set.univ Set.infinite_univ)
      (fun t => G (s t)) = 0 := by
  set A := squareTail 1
  have hA : A ∈ Set.range (sparseMemberFamily k) :=
    ⟨⟨1, by omega⟩, by simp [sparseMemberFamily, A]⟩
  have hrep : IsRepetitionFreeMemorylessGeneratorOn G A :=
    fun d hd hinj => hG A hA d hd (injective_finitelyRepeating hinj)
  have hbad := densityBadInputs_finite (squareTail_infinite 1) hrep
  have hgood : (A \ densityBadInputs G A).Infinite := (squareTail_infinite 1).diff hbad
  have hfreq := frequently_mem_infinite_subset_of_presents hp hgood (Set.subset_univ _)
  apply le_antisymm _ (temporalLiminfUpperDensity_nonneg _ _)
  apply liminf_le_of_frequently_le _
    (isBoundedUnder_of ⟨0, fun t => OrderedLanguage.upperDensity_nonneg _ _⟩)
  refine hfreq.mono fun t ht => ?_
  have hsub : G (s t) ⊆ A := by
    by_contra hnot
    exact ht.2 ⟨ht.1, hnot⟩
  calc
    _ ≤ (OrderedLanguage.canonical Set.univ Set.infinite_univ).upperDensity
          GenLimit.Support.PrescribedDensity.squares :=
      OrderedLanguage.upperDensity_mono _ (hsub.trans (squareTail_subset_squares 1))
    _ = 0 := canonical_univ_upperDensity_squares

/-- The `liminf` of upper density collapses for every size `k ≥ 2`: its
fixed-order memoryless minimax value is `0`. -/
theorem fixedMemoryless_liminfUpper_collapse (k : ℕ) (hk : 2 ≤ k) :
    fixedMemorylessAggregateValue temporalLiminfUpperDensity k = 0 := by
  apply aggregateValue_eq_zero _ (by omega) temporalLiminfUpperDensity_nonneg
  intro σ hσ hg
  let langs := sparseMemberFamily k
  obtain ⟨G, _, hG, hd⟩ := hg langs (sparseMemberFamily_injective k)
    (sparseMemberFamily_infinite k)
  let i : Fin k := ⟨0, by omega⟩
  have hi0 : langs i = Set.univ := by simp [langs, i, sparseMemberFamily]
  let s := infiniteEnumeration (langs i) (sparseMemberFamily_infinite k i)
  have hp : Generic.Presents s (langs i) := infiniteEnumeration_presents _ _
  have hr : FinitelyRepeating s :=
    injective_finitelyRepeating (infiniteEnumeration_injective _ _)
  have h := hd i s hp hr
  have eqOrder : OrderedLanguage.canonical (langs i) (sparseMemberFamily_infinite k i) =
      OrderedLanguage.canonical Set.univ Set.infinite_univ := by
    congr 1
  rw [eqOrder, sparseMemberFamily_liminfUpper_eq_zero hk G hG s (hi0 ▸ hp)] at h
  linarith

/-! ## Remark 4.9: no positive guarantee on one countable collection -/

private theorem canonical_image_enumeration {f : ℕ → ℕ} (hf : StrictMono f)
    (L : Set ℕ) (hL : L.Infinite) (hfL : (f '' L).Infinite) (n : ℕ) :
    (OrderedLanguage.canonical (f '' L) hfL).enumeration n =
      f ((OrderedLanguage.canonical L hL).enumeration n) := by
  change Nat.nth (· ∈ f '' L) n = f (Nat.nth (· ∈ L) n)
  have hp : (fun i => f i ∈ f '' L) = (· ∈ L) :=
    funext fun i => propext hf.injective.mem_set_image
  rw [← Nat.nth_comp_of_strictMono hf (p := (· ∈ f '' L)), hp]
  · rintro _ ⟨x, -, rfl⟩
    exact ⟨x, rfl⟩
  · intro hfin
    exact absurd hfin hfL

private theorem canonical_image_upperDensity {f : ℕ → ℕ} (hf : StrictMono f)
    (L : Set ℕ) (hL : L.Infinite) (hfL : (f '' L).Infinite) (A : Set ℕ) :
    (OrderedLanguage.canonical (f '' L) hfL).upperDensity A =
      (OrderedLanguage.canonical L hL).upperDensity (f ⁻¹' A) := by
  classical
  unfold OrderedLanguage.upperDensity
  congr 1
  funext n
  simp [OrderedLanguage.prefixRatio, OrderedLanguage.prefixCount,
    canonical_image_enumeration hf L hL hfL]

private theorem finitelyRepeating_comp_injective {f : ℕ → ℕ} (hf : Injective f)
    {s : ℕ → ℕ} (h : FinitelyRepeating s) : FinitelyRepeating (f ∘ s) := by
  intro x
  by_cases hx : ∃ y, f y = x
  · obtain ⟨y, rfl⟩ := hx
    simpa [Function.comp_def, hf.eq_iff] using h y
  · push_neg at hx
    simp [hx]

/-- For every size `m + 3` some family defeats the guarantee `2 / (m + 2)`
in the fixed ambient order. -/
private theorem exists_hard_family (m : ℕ) :
    ∃ langs : Fin (m + 3) → Set ℕ, (∀ j, (langs j).Infinite) ∧
      ∀ G : MemorylessSetGenerator ℕ, (∀ x, (G x).Infinite) →
        IsFinitelyRepeatingMemorylessGenerator G (Set.range langs) →
        ∃ i s, Generic.Presents s (langs i) ∧ FinitelyRepeating s ∧
          ∀ hi : (langs i).Infinite,
            memorylessRunUpperDensity (OrderedLanguage.canonical (langs i) hi) G s <
              2 / ((m : ℝ) + 2) := by
  have hval := fixedOrder_memoryless (m + 3) (by omega)
  have hsub : m + 3 - 1 = m + 2 := by omega
  rw [hsub] at hval
  set v : ℝ := 1 / (Nat.choose (m + 2) ((m + 2) / 2) : ℝ) with hv
  have hchoose : ((m : ℝ) + 2) ≤ (Nat.choose (m + 2) ((m + 2) / 2) : ℝ) := by
    have h := Nat.choose_le_middle 1 (m + 2)
    rw [Nat.choose_one_right] at h
    exact_mod_cast h
  have hpos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hvpos : 0 < v := by rw [hv]; exact one_div_pos.mpr (hpos.trans_le hchoose)
  have hvle : v ≤ 1 / ((m : ℝ) + 2) := by
    rw [hv]; exact one_div_le_one_div_of_le hpos hchoose
  have h2v : 2 * v ≤ 2 / ((m : ℝ) + 2) := by
    calc 2 * v ≤ 2 * (1 / ((m : ℝ) + 2)) := by linarith
      _ = 2 / ((m : ℝ) + 2) := by ring
  have h2v1 : 2 * v ≤ 1 := by
    refine h2v.trans ?_
    rw [div_le_one hpos]
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hnot : ¬FixedMemorylessGuarantee (m + 3) (2 * v) := by
    intro hg
    have hle : 2 * v ≤ sSup {σ : ℝ | σ ∈ Icc 0 1 ∧ FixedMemorylessGuarantee (m + 3) σ} :=
      le_csSup ⟨1, fun _ h => h.1.2⟩ ⟨⟨by linarith, h2v1⟩, hg⟩
    rw [hval] at hle
    linarith
  unfold FixedMemorylessGuarantee at hnot
  push_neg at hnot
  obtain ⟨langs, _, hi, hhard⟩ := hnot
  refine ⟨langs, hi, fun G hinf hG => ?_⟩
  obtain ⟨i, s, hp, hr, hlt⟩ := hhard G hinf hG
  exact ⟨i, s, hp, hr, fun _ => lt_of_lt_of_le hlt h2v⟩

/-- Remark 4.9.  There is one countable collection of infinite languages over
`ℕ` such that, for every memoryless set generator succeeding on it under
finitely repeating presentations and every `σ > 0`, some target and some
finitely repeating presentation give `limsup_t μ_up(G_t; K) < σ` in the order
inherited from `ℕ`. -/
theorem remark_4_9_no_uniform_positive_upper_density :
    ∃ H : Set (Set ℕ), H.Countable ∧ (∀ K ∈ H, K.Infinite) ∧
      ∀ G : MemorylessSetGenerator ℕ, IsFinitelyRepeatingMemorylessGenerator G H →
        ∀ σ : ℝ, 0 < σ →
          ∃ K ∈ H, ∃ hK : K.Infinite, ∃ s : ℕ → ℕ,
            Generic.Presents s K ∧ FinitelyRepeating s ∧
              memorylessRunUpperDensity (OrderedLanguage.canonical K hK) G s < σ := by
  choose langs hinf hhard using exists_hard_family
  let f : ℕ → ℕ → ℕ := fun m n => Nat.pair m n
  have hf (m : ℕ) : StrictMono (f m) := fun _ _ h => Nat.pair_lt_pair_right m h
  let H : Set (Set ℕ) := ⋃ m, Set.range fun j => f m '' langs m j
  refine ⟨H, Set.countable_iUnion fun m => Set.countable_range _, ?_, ?_⟩
  · intro K hK
    obtain ⟨m, j, rfl⟩ := Set.mem_iUnion.mp hK
    exact (hinf m j).image (hf m).injective.injOn
  intro G hG σ hσ
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / σ)
  have hm2 : 2 / ((m : ℝ) + 2) < σ := by
    have hpos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    rw [div_lt_iff₀ hpos]
    rw [div_lt_iff₀ hσ] at hm
    nlinarith
  classical
  let Gm : MemorylessSetGenerator ℕ := fun x =>
    if (f m ⁻¹' G (f m x)).Infinite then f m ⁻¹' G (f m x) else Set.univ
  have hGm_inf (x : ℕ) : (Gm x).Infinite := by
    simp only [Gm]
    split_ifs with h
    · exact h
    · exact Set.infinite_univ
  have hGm_super (x : ℕ) : f m ⁻¹' G (f m x) ⊆ Gm x := by
    simp only [Gm]
    split_ifs
    · exact le_rfl
    · exact Set.subset_univ _
  have hGm : IsFinitelyRepeatingMemorylessGenerator Gm (Set.range (langs m)) := by
    rintro _ ⟨j, rfl⟩ d hd hdr
    have hmem : f m '' langs m j ∈ H := Set.mem_iUnion.mpr ⟨m, j, rfl⟩
    have hpd : Generic.Presents (f m ∘ d) (f m '' langs m j) :=
      (Set.range_comp _ _).trans (congrArg _ hd)
    obtain ⟨T, hT⟩ := hG _ hmem _ hpd
      (finitelyRepeating_comp_injective (hf m).injective hdr)
    refine ⟨T, fun t ht => ?_⟩
    obtain ⟨hTi, hTs⟩ := hT t ht
    have hpre : (f m ⁻¹' G (f m (d t))).Infinite :=
      hTi.preimage (hTs.trans (Set.image_subset_range _ _))
    have heq : Gm (d t) = f m ⁻¹' G (f m (d t)) := by simp [Gm, hpre]
    rw [ValidSetOutput, heq]
    refine ⟨hpre, fun y hy => (hf m).injective.mem_set_image.mp (hTs hy)⟩
  obtain ⟨i, s, hp, hr, hlt⟩ := hhard m Gm hGm_inf hGm
  let L := langs m i
  have hL : L.Infinite := hinf m i
  have hfL : (f m '' L).Infinite := hL.image (hf m).injective.injOn
  refine ⟨f m '' L, Set.mem_iUnion.mpr ⟨m, i, rfl⟩, hfL, f m ∘ s,
    (Set.range_comp _ _).trans (congrArg _ hp),
    finitelyRepeating_comp_injective (hf m).injective hr, ?_⟩
  refine lt_of_le_of_lt ?_ ((hlt hL).trans hm2)
  unfold memorylessRunUpperDensity
  apply limsup_le_limsup _
    (isCoboundedUnder_le_of_le atTop fun t => OrderedLanguage.upperDensity_nonneg _ _)
    (isBoundedUnder_of ⟨1, fun t => OrderedLanguage.upperDensity_le_one _ _⟩)
  refine Eventually.of_forall fun t => ?_
  simp only [Function.comp_apply]
  rw [canonical_image_upperDensity (hf m) L hL hfL]
  exact OrderedLanguage.upperDensity_mono _ (hGm_super (s t))

end GenLimit.BoundedMemory
