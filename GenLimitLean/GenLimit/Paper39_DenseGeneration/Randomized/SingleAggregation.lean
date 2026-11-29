import GenLimit.Paper39_DenseGeneration.Randomized.ExpectedSums
import GenLimit.Paper39_DenseGeneration.Randomized.SingleCredit
import GenLimit.Paper39_DenseGeneration.Blocks.Deadline

/-! # Expected prefix credits for fixed and varying single-order widths -/

namespace GenLimit.DenseGeneration.Randomized

open Blocks MeasureTheory
open scoped Classical BigOperators

variable (O : OracleFamily) (width : Language → Finset ℕ → ℕ)

noncomputable def widthOf (a : ℕ → ℕ) (c : ℕ) (book : Book) :=
  width (O.language (focusOf O a c book)) (banOf a c book)

noncomputable def bodyOf (a : ℕ → ℕ) (c : ℕ) (book : Book) :=
  Finset.univ.map (singlePoint (O.language (focusOf O a c book)) (O.infinite' _) (banOf a c book)
    (widthOf O width a c book))

noncomputable def eligibleGain (rate : ℕ → ℝ) (a : ℕ → ℕ) (cut : Finset ℕ) (γ : ℝ) (c : ℕ) (book : Book) : ℕ := by
  classical
  let P := bodyOf O width a c book
  exact if Creates a c book ∧ P ⊆ cut ∧ γ ≤ rate (widthOf O width a c book)
    then (augmentedBody a c book P ∩ cut).card else 0

variable (hw : ∀ F b, 0 < width F b)

noncomputable def eligibleTotal (rate : ℕ → ℝ) (a : ℕ → ℕ) (cut : Finset ℕ) (γ : ℝ) (ω : SingleSeed) :=
  ∑ c ∈ Finset.range (deadline a cut), eligibleGain O width rate a cut γ c (run (singleSampledRule O width hw ω) a c)

/-- Actual mass formula, including rounds on which no block was created. -/
theorem eligible_realized (rate : ℕ → ℝ) (a : ℕ → ℕ) (cut : Finset ℕ) (γ : ℝ) (ω : SingleSeed) (c : ℕ) :
    let rule := singleSampledRule O width hw ω
    let b := run rule a c
    eligibleGain O width rate a cut γ c b =
      if blockSet rule a c ⊆ cut ∧ γ ≤ rate (widthOf O width a c b)
      then (augmented rule a c ∩ cut).card else 0 := by
  classical
  intro rule b
  by_cases h : Creates a c b
  · obtain ⟨_,_,hs,ha⟩ := single_snapshot O width hw a c b ω rfl h
    change blockSet rule a c = bodyOf O width a c b at hs
    change augmented rule a c = augmentedBody a c b (bodyOf O width a c b) at ha
    simp only [eligibleGain,h,true_and,hs,ha]
  · have he : (play rule a c).newBlock = none := by
      unfold Creates at h
      obtain ⟨y,hy⟩ := Option.ne_none_iff_exists'.mp h
      simp [play,move,b] at hy ⊢
      rw [hy]
    simp [eligibleGain,h,blockSet,augmented,he]

theorem eligibleTotal_le (rate : ℕ → ℝ) (a : ℕ → ℕ) (hi : Function.Injective a) (cut : Finset ℕ)
    (hc : (cut : Set ℕ) ⊆ Set.range a) (γ : ℝ) (ω : SingleSeed) :
    eligibleTotal O width hw rate a cut γ ω ≤ cut.card := by
  rw [← mass_at_deadline (singleSampledRule O width hw ω) a hi cut hc]
  apply Finset.sum_le_sum
  intro t _
  rw [eligible_realized]
  split <;> simp

theorem eligibleTotal_integrable (rate : ℕ → ℝ) (a : ℕ → ℕ) (cut : Finset ℕ) (γ : ℝ) :
    Integrable (fun ω => (eligibleTotal O width hw rate a cut γ ω : ℝ)) (PriorityLaw.law id) := by
  let rules := singleSampledRule O width hw
  let μ := PriorityLaw.law id
  have hfin := single_finite_books O width hw a
  simp only [eligibleTotal,Nat.cast_sum]
  apply integrable_finset_sum
  intro t _
  exact integrable_partition μ (fun ω => run (rules ω) a t) (measurable_run rules (measurable_singleRule O width hw) a t)
    (hfin t).toFinset (fun ω => (hfin t).mem_toFinset.mpr ⟨ω,rfl⟩)
    (fun b _ => (eligibleGain O width rate a cut γ t b : ℝ)) (fun _ => integrable_const _)

noncomputable def singleGain (a : ℕ → ℕ) (cut : Finset ℕ) (γ : ℝ) (c : ℕ) (book : Book) : ℕ :=
  eligibleGain O width fixedBlockRatio a cut γ c book

noncomputable def gainTotal (a : ℕ → ℕ) (cut : Finset ℕ) (γ : ℝ) (ω : SingleSeed) :=
  eligibleTotal O width hw fixedBlockRatio a cut γ ω

theorem realized_gain (a : ℕ → ℕ) (cut : Finset ℕ) (γ : ℝ) (ω : SingleSeed) (c : ℕ) :
    let rule := singleSampledRule O width hw ω
    let b := run rule a c
    singleGain O width a cut γ c b =
      if blockSet rule a c ⊆ cut ∧ γ ≤ fixedBlockRatio (widthOf O width a c b)
      then (augmented rule a c ∩ cut).card else 0 :=
  eligible_realized O width hw fixedBlockRatio a cut γ ω c

theorem gainTotal_le (a : ℕ → ℕ) (hi : Function.Injective a) (cut : Finset ℕ)
    (hc : (cut : Set ℕ) ⊆ Set.range a) (γ : ℝ) (ω : SingleSeed) :
    gainTotal O width hw a cut γ ω ≤ cut.card :=
  eligibleTotal_le O width hw fixedBlockRatio a hi cut hc γ ω

theorem gainTotal_integrable (a : ℕ → ℕ) (cut : Finset ℕ) (γ : ℝ) :
    Integrable (fun ω => (gainTotal O width hw a cut γ ω : ℝ)) (PriorityLaw.law id) :=
  eligibleTotal_integrable O width hw fixedBlockRatio a cut γ

theorem eligibleTotal_expected (rate : ℕ → ℝ) (actual : ℕ → ℕ) (out : ℕ → SingleSeed → ℕ)
    (ho : ∀ t, Measurable (out t)) (a : ℕ → ℕ) (hi : Function.Injective a) (cut : Finset ℕ)
    (γ : ℝ)
    (credit : ∀ t b, Creates a t b → bodyOf O width a t b ⊆ cut →
      (PriorityLaw.law id).real {ω | run (singleSampledRule O width hw ω) a t = b} *
        (rate (widthOf O width a t b) * (augmentedBody a t b (bodyOf O width a t b) ∩ cut).card) ≤
        ∫ ω in {ω | run (singleSampledRule O width hw ω) a t = b}, won actual out (bodyOf O width a t b ∩ cut) ω ∂(PriorityLaw.law id)) :
    let μ := PriorityLaw.law id
    γ * (∫ ω, (eligibleTotal O width hw rate a cut γ ω : ℝ) ∂μ) ≤
      expectedCount actual out μ cut := by
  classical
  intro μ
  let rules := singleSampledRule O width hw
  let piece (t : ℕ) (b : Book) := if Creates a t b then bodyOf O width a t b ∩ cut else ∅
  have hpiece (ω : SingleSeed) (t : ℕ) : piece t (run (rules ω) a t) ⊆ blockSet (rules ω) a t ∩ cut := by
    dsimp only [piece]
    split_ifs with h
    · obtain ⟨_,_,hs,_⟩ := single_snapshot O width hw a t _ ω rfl h
      change blockSet (rules ω) a t = bodyOf O width a t _ at hs
      rw [hs]
    · exact Finset.empty_subset _
  simp only [eligibleTotal,Nat.cast_sum]
  apply credit_sum_for_play μ rules (measurable_singleRule O width hw) a actual out ho hi _ cut (single_finite_books O width hw a)
    piece (fun t b => (eligibleGain O width rate a cut γ t b : ℝ)) γ hpiece
  intro t _ b
  by_cases hg : Creates a t b ∧ bodyOf O width a t b ⊆ cut ∧ γ ≤ rate (widthOf O width a t b)
  · obtain ⟨hcr,hsub,hγ⟩ := hg
    have h := credit t b hcr hsub
    simp only [eligibleGain,if_pos (And.intro hcr (And.intro hsub hγ)),piece,if_pos hcr]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hγ (Nat.cast_nonneg _)) measureReal_nonneg).trans h
  · simp only [eligibleGain,if_neg hg,Nat.cast_zero,mul_zero]
    exact integral_nonneg (fun _ => Nat.cast_nonneg _)

theorem gainTotal_expected (a : ℕ → ℕ) (hi : Function.Injective a) (cut : Finset ℕ)
    (hc : (cut : Set ℕ) ⊆ Set.range a) (γ : ℝ) :
    let rules := singleSampledRule O width hw
    let μ := PriorityLaw.law id
    γ * (∫ ω, (gainTotal O width hw a cut γ ω : ℝ) ∂μ) ≤
      expectedCount a (fun t ω => output (rules ω) a t) μ cut := by
  intro rules μ
  exact eligibleTotal_expected O width hw fixedBlockRatio a _
    (measurable_output rules (measurable_singleRule O width hw) a) a hi cut γ
    (fun t b hcr hsub => single_conditional_credit O width hw a t b cut hc hcr hsub)

end GenLimit.DenseGeneration.Randomized
