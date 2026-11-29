import GenLimit.Paper38_HallucinationRates.MixedBoxes
import GenLimit.Support.Asymptotics.FiniteBlockDensity

/-! # Exact and zero densities in the consecutive finite-box ordering -/

namespace GenLimit.HallucinationRates

open GenLimit.Support Filter
open scoped Classical Topology

theorem boxRanks_blockCount (Q : BoxBudget) (K : Set (BoxWord Q)) (i : ℕ) :
    FiniteBlockDensity.blockCount (fun j => 2 * Q.halfSize j)
      (renameLanguage (boxWordEquivNat Q) K) i = ((box Q i).filter (· ∈ K)).card := by
  rw [FiniteBlockDensity.blockCount, Nat.count_eq_card_filter_range]
  apply Finset.card_bij (fun k hk =>
    (⟨i, ⟨k, Finset.mem_range.mp (Finset.mem_filter.mp hk).1⟩⟩ : BoxWord Q))
  · intro k hk
    obtain ⟨hkn, hkK⟩ := Finset.mem_filter.mp hk
    refine Finset.mem_filter.mpr ⟨(mem_box Q i _).mpr rfl, ?_⟩
    change boxWordEquivNat Q ⟨i, ⟨k, Finset.mem_range.mp hkn⟩⟩ ∈
      renameLanguage (boxWordEquivNat Q) K at hkK
    exact (mem_renameLanguage_iff _ _ _).mp hkK
  · intro k hk l hl hkl
    exact congrArg (fun w : BoxWord Q => w.2.val) hkl
  · intro w hw
    obtain ⟨hwi, hwK⟩ := Finset.mem_filter.mp hw
    have hi := (mem_box Q i w).mp hwi
    rcases w with ⟨j, k⟩
    dsimp at hi
    subst j
    refine ⟨k.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr k.isLt, ?_⟩, rfl⟩
    change boxWordEquivNat Q ⟨i, k⟩ ∈ renameLanguage (boxWordEquivNat Q) K
    exact (mem_renameLanguage_iff _ _ _).mpr hwK

theorem halfBox_rank_density (K : Set (BoxWord halfBoxBudget)) (hK : K ∈ boxClass halfBoxBudget) :
    Tendsto (PrescribedDensity.ratio (renameLanguage (boxWordEquivNat halfBoxBudget) K))
      atTop (nhds (1 / 2)) := by
  have hsub : Tendsto (fun n : ℕ => (slowBoxSize n : ℝ) / n) atTop (nhds 0) := by
    simpa [slowBoxSize, add_div] using GenLimit.SparseSquares.natSqrt_div_self_tendsto_zero.add
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop (a := (1 : ℝ)))
  apply FiniteBlockDensity.half_blocks_ratio_tendsto slowBoxSize
    (fun i => by simp [slowBoxSize]) slowBoxSize_mono hsub
  intro i
  rw [show (fun j => 2 * slowBoxSize j) = (fun j => 2 * halfBoxBudget.halfSize j) from rfl,
    boxRanks_blockCount, hK i]
  change 2 * slowBoxSize i - slowBoxSize i = slowBoxSize i
  omega

theorem boxRanks_one_per_box_zero (Q : BoxBudget)
    (hsize : Tendsto Q.halfSize atTop atTop) (A : Set (BoxWord Q))
    (hA : ∀ i, ((box Q i).filter (· ∈ A)).card ≤ 1) :
    Tendsto (PrescribedDensity.ratio (renameLanguage (boxWordEquivNat Q) A)) atTop (nhds 0) := by
  apply FiniteBlockDensity.one_per_block_zero (fun i => 2 * Q.halfSize i)
    (fun i => Nat.mul_pos (by omega) (Q.positive i))
    (tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left _ (by omega : 0 < 2)) hsize)
  intro i
  rw [boxRanks_blockCount]
  exact hA i

end GenLimit.HallucinationRates
