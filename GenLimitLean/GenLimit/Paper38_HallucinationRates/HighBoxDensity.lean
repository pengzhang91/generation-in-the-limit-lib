import GenLimit.Paper38_HallucinationRates.HighBoxOrder
import GenLimit.Support.Asymptotics.RelativeDensity
import GenLimit.Support.Asymptotics.PairDensity

/-! # The high-word adversary has upper breadth zero in its fixed order -/

namespace GenLimit.HallucinationRates

open Filter GenLimit.Generic GenLimit.Support GenLimit.KleinbergWei
open PrescribedDensity
open scoped Classical Topology

private theorem count_classical (p : ℕ → Prop) (d : DecidablePred p) (n : ℕ) :
    @Nat.count p d n = @Nat.count p (Classical.decPred p) n :=
  congrArg (fun h : DecidablePred p => @Nat.count p h n) (Subsingleton.elim _ _)

private theorem filter_classical {α : Type*} (p : α → Prop) (d : DecidablePred p) (s : Finset α) :
    @Finset.filter α p d s = @Finset.filter α p (Classical.decPred p) s :=
  congrArg (fun h : DecidablePred p => @Finset.filter α p h s) (Subsingleton.elim _ _)

theorem highBoxOrder_nth_mem (Q : BoxBudget)
    (hL : ∀ n, ∃ i, n < FiniteBlocks.offset (fun j => 2 * (Q.halfSize j - Q.errors j)) (i + 1))
    (K : Set (BoxWord Q)) (n : ℕ) :
    Nat.nth GenLimit.SparseSquares.IsNonSquare n ∈ renameLanguage (highBoxOrder Q hL) K ↔
      n ∈ highRanks Q K := by
  have heq := highBoxOrder_highWord Q hL ((highIndexOrder Q).symm n)
  rw [Equiv.apply_symm_apply] at heq
  rw [← heq, mem_renameLanguage_iff]
  rfl

theorem highBoxOrder_count (Q : BoxBudget)
    (hL : ∀ n, ∃ i, n < FiniteBlocks.offset (fun j => 2 * (Q.halfSize j - Q.errors j)) (i + 1))
    (K : Set (BoxWord Q)) (n : ℕ) :
    Nat.count (· ∈ renameLanguage (highBoxOrder Q hL) K ∩ {k | GenLimit.SparseSquares.IsNonSquare k}) n =
      Nat.count (· ∈ highRanks Q K) (Nat.count GenLimit.SparseSquares.IsNonSquare n) := by
  rw [← PairDensity.count_nth _ _ GenLimit.SparseSquares.isNonSquare_infinite]
  simp only [Set.mem_setOf_eq, highBoxOrder_nth_mem]

theorem nonsquare_count_add_square (n : ℕ) :
    Nat.count GenLimit.SparseSquares.IsNonSquare n + Nat.count GenLimit.SparseSquares.IsSquare n = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.count_succ, Nat.count_succ]
    by_cases hs : GenLimit.SparseSquares.IsSquare n <;>
      simp only [GenLimit.SparseSquares.IsNonSquare, hs, not_true_eq_false, not_false_eq_true,
        if_true, if_false] <;> omega

theorem highBoxOrder_count_lower (Q : BoxBudget)
    (hL : ∀ n, ∃ i, n < FiniteBlocks.offset (fun j => 2 * (Q.halfSize j - Q.errors j)) (i + 1))
    (hsmall : ∀ i, Q.errors i ≤ i + 1) (K : Set (BoxWord Q))
    (hK : ∀ i, ((highBox Q i).filter (· ∈ K)).card = Q.errors i) (n : ℕ) :
    n ≤ 4 * Nat.count (· ∈ renameLanguage (highBoxOrder Q hL) K) n +
      Nat.count GenLimit.SparseSquares.IsSquare n + 2 := by
  have hl := FiniteBlockDensity.half_blocks_count_lower Q.errors Q.errors_pos hsmall
    (highRanks Q K) (fun i => (highRanks_blockCount Q K i).trans (hK i))
    (Nat.count GenLimit.SparseSquares.IsNonSquare n)
  rw [← highBoxOrder_count Q hL K] at hl
  have hm := Nat.count_mono_left
    (p := fun n => n ∈ renameLanguage (highBoxOrder Q hL) K ∩ {k | GenLimit.SparseSquares.IsNonSquare k})
    (q := fun n => n ∈ renameLanguage (highBoxOrder Q hL) K)
    (show renameLanguage (highBoxOrder Q hL) K ∩
    {k | GenLimit.SparseSquares.IsNonSquare k} ⊆ renameLanguage (highBoxOrder Q hL) K from
      Set.inter_subset_left) (n := n)
  have hs := nonsquare_count_add_square n
  simp only [count_classical] at hl hm hs ⊢
  omega

theorem highBoxOrder_target_positive (Q : BoxBudget)
    (hL : ∀ n, ∃ i, n < FiniteBlocks.offset (fun j => 2 * (Q.halfSize j - Q.errors j)) (i + 1))
    (hsmall : ∀ i, Q.errors i ≤ i + 1) (K : Set (BoxWord Q))
    (hK : ∀ i, ((highBox Q i).filter (· ∈ K)).card = Q.errors i) :
    ∀ᶠ n : ℕ in atTop, (1 / 8 : ℝ) * n ≤ Nat.count (· ∈ renameLanguage (highBoxOrder Q hL) K) n := by
  have ht : Tendsto (fun n : ℕ => ratio squares n + 2 / n) atTop (nhds 0) := by
    simpa using squares_ratio_tendsto.add
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop (a := (2 : ℝ)))
  filter_upwards [ht.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    eventually_gt_atTop 0] with n hn hnpos
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  change (Nat.count GenLimit.SparseSquares.IsSquare n : ℝ) / n + 2 / n < 1 / 2 at hn
  have he : (Nat.count GenLimit.SparseSquares.IsSquare n : ℝ) + 2 < (1 / 2 : ℝ) * n := by
    rw [← add_div, div_lt_iff₀ hnR] at hn
    exact hn
  have hc : (n : ℝ) ≤ 4 * Nat.count (· ∈ renameLanguage (highBoxOrder Q hL) K) n +
      Nat.count GenLimit.SparseSquares.IsSquare n + 2 := by
    exact_mod_cast highBoxOrder_count_lower Q hL hsmall K hK n
  linarith

theorem highBoxOrder_ambient_zero (Q : BoxBudget)
    (hL : ∀ n, ∃ i, n < FiniteBlocks.offset (fun j => 2 * (Q.halfSize j - Q.errors j)) (i + 1))
    (A : Set (BoxWord Q)) (hA : Tendsto (ratio (highRanks Q A)) atTop (nhds 0)) :
    Tendsto (ratio (renameLanguage (highBoxOrder Q hL) A)) atTop (nhds 0) := by
  let H : Set ℕ := {k | GenLimit.SparseSquares.IsNonSquare k}
  let B := renameLanguage (highBoxOrder Q hL) A
  have hcount : Tendsto (Nat.count GenLimit.SparseSquares.IsNonSquare) atTop atTop := by
    exact (Filter.tendsto_def.mpr (by
      intro s hs
      rw [← OrderedLanguage.map_count_atTop H GenLimit.SparseSquares.isNonSquare_infinite] at hs
      exact hs))
  have ht := (hA.comp hcount).add squares_ratio_tendsto
  have hlim : Tendsto (fun n => ratio (highRanks Q A) (Nat.count GenLimit.SparseSquares.IsNonSquare n) +
      ratio squares n) atTop (nhds 0) := by simpa using ht
  apply squeeze_zero (fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _ hlim
  intro n
  have hc := count_le_add_of_diff_subset B (B ∩ H) squares (by
    intro k hk
    by_contra hs
    exact hk.2 ⟨hk.1, hs⟩) n
  have heq : Nat.count (· ∈ B ∩ H) n =
      Nat.count (· ∈ highRanks Q A) (Nat.count GenLimit.SparseSquares.IsNonSquare n) :=
    highBoxOrder_count Q hL A n
  have hcR : (Nat.count (· ∈ B) n : ℝ) ≤
      Nat.count (· ∈ highRanks Q A) (Nat.count GenLimit.SparseSquares.IsNonSquare n) +
        Nat.count (· ∈ squares) n := by
    simp only [count_classical] at hc heq ⊢
    rw [heq] at hc
    exact_mod_cast hc
  have hratio := div_le_div_of_nonneg_right hcR (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  rw [add_div] at hratio
  change (Nat.count (· ∈ B) n : ℝ) / n ≤ _
  apply hratio.trans
  apply add_le_add_right
  by_cases hz : Nat.count GenLimit.SparseSquares.IsNonSquare n = 0
  · simp [hz, ratio]
  · apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast Nat.pos_of_ne_zero hz)
    exact_mod_cast (Nat.count_le (p := GenLimit.SparseSquares.IsNonSquare) (n := n))

theorem highStream_upperBreadth_zero (Q : BoxBudget)
    (hL : ∀ n, ∃ i, n < FiniteBlocks.offset (fun j => 2 * (Q.halfSize j - Q.errors j)) (i + 1))
    (hsmall : ∀ i, Q.errors i ≤ i + 1) (hp : Tendsto Q.errors atTop atTop)
    (G : FreshGenerator (BoxWord Q)) (hG : NoOutputRepetitions G) :
    upperBreadthInOrder (highBoxOrder Q hL) G (Set.range (highStream Q G))
      (boxClass_infinite Q (highStream_target_class Q G hG)) (highStream Q G) = 0 := by
  let K := Set.range (highStream Q G)
  let A := outputSet G (highStream Q G) ∩ K
  let order := highBoxOrder Q hL
  have hsize : Tendsto (fun i => 2 * Q.errors i) atTop atTop := by
    apply tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left _ (by omega)) hp
  have hAz : Tendsto (ratio (highRanks Q A)) atTop (nhds 0) := by
    apply FiniteBlockDensity.one_per_block_zero _ (fun i => by
      have := Q.errors_pos i
      omega) hsize
    intro i
    rw [highRanks_blockCount]
    have heq : (highBox Q i).filter (· ∈ A) = (highBox Q i).filter
        (fun w => w ∈ K ∧ w ∈ outputSet G (highStream Q G)) := by
      ext w
      simp only [Finset.mem_filter, A, Set.mem_inter_iff, and_comm]
    simp only [filter_classical] at heq ⊢
    rw [heq]
    have hc := highCorrect_card_le_one Q G hG i
    simp only [K, filter_classical] at hc ⊢
    exact hc
  have hambient := highBoxOrder_ambient_zero Q hL A hAz
  have hpos := highBoxOrder_target_positive Q hL hsmall K (highStream_high_target_card Q G hG)
  have heq : outputSet (renameFreshGenerator order G) (renameStream order (highStream Q G)) ∩
      renameLanguage order K = renameLanguage order A := by
    ext w
    obtain ⟨v, rfl⟩ := order.surjective w
    simp only [Set.mem_inter_iff, outputSet_rename_mem, mem_renameLanguage_iff, A]
  unfold upperBreadthInOrder upperBreadth
  apply RelativeDensity.upperDensity_zero_of_ambient _ _ _ (1 / 8) (by norm_num) hpos
  change Tendsto (ratio (outputSet (renameFreshGenerator order G)
    (renameStream order (highStream Q G)) ∩ renameLanguage order K)) atTop (nhds 0)
  rw [heq]
  exact hambient

end GenLimit.HallucinationRates
