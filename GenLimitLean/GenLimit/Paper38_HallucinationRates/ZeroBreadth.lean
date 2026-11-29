import GenLimit.Paper38_HallucinationRates.BreadthAdversary
import GenLimit.Paper38_HallucinationRates.Renaming

/-! # Theorem 1.4: finite-error generation with no positive upper breadth -/

namespace GenLimit.HallucinationRates

open Filter GenLimit.Generic GenLimit.Support GenLimit.KleinbergWei
open scoped Topology Classical

theorem breadthTarget_core_prefixCount_le (G : FreshGenerator ℕ) (n : ℕ) :
    (OrderedLanguage.increasing (breadthTarget G) (breadthTarget_infinite G)).prefixCount
      squareCore n ≤ Nat.sqrt (4 * n + 3) + 1 := by
  let K := OrderedLanguage.increasing (breadthTarget G) (breadthTarget_infinite G)
  have hc : K.prefixCount squareCore n ≤ Nat.count SparseSquares.IsSquare (4 * n + 3) := by
    rw [OrderedLanguage.prefixCount, Nat.count_eq_card_filter_range]
    apply Finset.card_le_card_of_injOn K.enumeration
    · intro i hi
      change i ∈ (Finset.range n).filter (fun i => K.enumeration i ∈ squareCore) at hi
      change K.enumeration i ∈ (Finset.range (4 * n + 3)).filter SparseSquares.IsSquare
      simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
      have hb := breadthTarget_nth_le G i
      exact ⟨by change Nat.nth (· ∈ breadthTarget G) i < _; omega, hi.2⟩
    · exact fun _ _ _ _ h => K.enumeration_injective h
  exact hc.trans (SparseSquares.count_isSquare_le_sqrt_add_one _)

theorem breadthTarget_core_upperDensity_zero (G : FreshGenerator ℕ) :
    (OrderedLanguage.increasing (breadthTarget G) (breadthTarget_infinite G)).upperDensity
      squareCore = 0 := by
  let K := OrderedLanguage.increasing (breadthTarget G) (breadthTarget_infinite G)
  have hbound : ∀ n, K.prefixRatio squareCore n ≤ (2 * (Nat.sqrt n : ℝ) + 3) / n := by
    intro n
    by_cases hn : n = 0
    · simp [hn]
    rw [OrderedLanguage.prefixRatio, if_neg hn]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    have hs : Nat.sqrt (4 * n + 3) ≤ 2 * Nat.sqrt n + 2 := by
      have hs' : Nat.sqrt (4 * n + 3) < 2 * Nat.sqrt n + 3 := by
        rw [Nat.sqrt_lt']
        have := Nat.lt_succ_sqrt n
        nlinarith
      omega
    have hc := (breadthTarget_core_prefixCount_le G n).trans (Nat.add_le_add_right hs 1)
    exact_mod_cast hc
  have ht : Tendsto (fun n : ℕ => (2 * (Nat.sqrt n : ℝ) + 3) / n) atTop (nhds 0) := by
    have h₁ := SparseSquares.natSqrt_div_self_tendsto_zero.const_mul (2 : ℝ)
    have h₂ : Tendsto (fun n : ℕ => (3 : ℝ) / n) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa [add_div, mul_div_assoc] using h₁.add h₂
  exact (squeeze_zero (K.prefixRatio_nonneg squareCore) hbound ht).limsup_eq

theorem breadthTarget_upperBreadth_zero (G : FreshGenerator ℕ) :
    upperBreadth G (breadthTarget G) (breadthTarget_infinite G) (breadthStream G) = 0 := by
  let K := OrderedLanguage.increasing (breadthTarget G) (breadthTarget_infinite G)
  have hratio : ∀ n, K.prefixRatio (outputSet G (breadthStream G)) n =
      K.prefixRatio (outputSet G (breadthStream G) ∩ breadthTarget G) n := by
    intro n
    change K.prefixRatio _ n = K.prefixRatio (_ ∩ K.carrier) n
    simp only [OrderedLanguage.prefixRatio, OrderedLanguage.prefixCount_inter_carrier]
  have hd : K.upperDensity (outputSet G (breadthStream G)) =
      K.upperDensity (outputSet G (breadthStream G) ∩ breadthTarget G) := by
    unfold OrderedLanguage.upperDensity
    rw [funext hratio]
  apply le_antisymm _ (K.upperDensity_nonneg _)
  change K.upperDensity _ ≤ 0
  rw [hd, ← breadthTarget_core_upperDensity_zero G]
  exact K.upperDensity_mono (breadthTarget_correct_subset_core G)

/-- All supersets of one fixed infinite sparse core. -/
def squareSupersetClass : LanguageClass ℕ := {K | squareCore ⊆ K}

theorem squareSupersetClass_infinite {K : Set ℕ} (hK : K ∈ squareSupersetClass) :
    K.Infinite := squareCore_infinite.mono hK

noncomputable def squareGenerator : FreshGenerator ℕ where
  run := fun _ xs => leastFreshFromInfinite squareCore squareCore_infinite (sequenceSample xs)
  fresh := fun _ _ => leastFreshFromInfinite_not_mem _ _ _

theorem squareGenerator_correct (x : Stream ℕ) (n : ℕ) :
    prediction squareGenerator x n ∈ squareCore :=
  leastFreshFromInfinite_mem squareCore squareCore_infinite
    (sequenceSample (fun i : Fin (n + 1) => x i))

theorem squareSupersetClass_finiteError : FiniteErrorGeneratable squareSupersetClass := by
  refine ⟨squareGenerator, ?_⟩
  intro K hK x _
  exact Eventually.of_forall (fun n => hK (squareGenerator_correct x n))

theorem squareSupersetClass_no_positive_breadth (α : ℝ) (hα : 0 < α) :
    ¬∃ G, UpperBreadthGenerates G squareSupersetClass α := by
  rintro ⟨G, hG⟩
  have hb := hG (breadthTarget G) (squareCore_subset_breadthTarget G)
    (breadthTarget_infinite G) (breadthStream G) ⟨breadthStream_injective G, rfl⟩
  rw [breadthTarget_upperBreadth_zero G] at hb
  exact (not_le_of_gt hα) hb

/-- Theorem 1.4. The negative assertion holds with no rate restriction at all. -/
theorem theorem_1_4 :
    ∃ C : LanguageClass ℕ, (∀ K ∈ C, K.Infinite) ∧
      (∃ G, FiniteErrorGenerates G C ∧ UpperBreadthGenerates G C 0) ∧
      ∀ α : ℝ, 0 < α → ¬∃ G, UpperBreadthGenerates G C α := by
  refine ⟨squareSupersetClass, fun _ h => squareSupersetClass_infinite h, ?_,
    squareSupersetClass_no_positive_breadth⟩
  obtain ⟨G, hG⟩ := squareSupersetClass_finiteError
  refine ⟨G, hG, ?_⟩
  intro K _ hK x _
  exact (OrderedLanguage.increasing K hK).upperDensity_nonneg _

/-- Theorem 1.4 for any fixed ordering of a countably infinite universe. -/
theorem theorem_1_4_in_order {α : Type*} (order : α ≃ ℕ) :
    ∃ C : LanguageClass α, (∀ K ∈ C, K.Infinite) ∧
      (∃ G, FiniteErrorGenerates G C ∧ UpperBreadthGeneratesInOrder order G C 0) ∧
      ∀ a : ℝ, 0 < a → ¬∃ G, UpperBreadthGeneratesInOrder order G C a := by
  let C := renameLanguageClass order.symm squareSupersetClass
  refine ⟨C, ?_, ?_, ?_⟩
  · rintro K ⟨L, hL, rfl⟩
    exact (squareSupersetClass_infinite hL).image order.symm.injective.injOn
  · obtain ⟨G, hG⟩ := finiteErrorGeneratable_rename order.symm squareSupersetClass_finiteError
    refine ⟨G, hG, ?_⟩
    intro K _ hK x _
    exact (OrderedLanguage.increasing _ _).upperDensity_nonneg _
  · intro a ha
    rintro ⟨G, hG⟩
    apply squareSupersetClass_no_positive_breadth a ha
    refine ⟨renameFreshGenerator order G, ?_⟩
    intro K hK hInf x hx
    have h := hG (renameLanguage order.symm K) ⟨K, hK, rfl⟩
      (hInf.image order.symm.injective.injOn) (renameStream order.symm x)
      (enumeration_rename order.symm hx)
    simpa only [upperBreadthInOrder, renameLanguage_apply_symm, renameStream_apply_symm] using h

end GenLimit.HallucinationRates
