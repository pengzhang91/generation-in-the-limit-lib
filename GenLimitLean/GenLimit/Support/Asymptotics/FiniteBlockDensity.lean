import GenLimit.Support.FiniteBlocks
import GenLimit.Support.Asymptotics.PrescribedDensity

/-! # Natural density estimates in consecutive finite blocks -/

namespace GenLimit.Support.FiniteBlockDensity

open Filter FiniteBlocks PrescribedDensity
open scoped Classical BigOperators Topology

noncomputable def blockCount (size : ℕ → ℕ) (A : Set ℕ) (i : ℕ) : ℕ :=
  Nat.count (fun k => offset size i + k ∈ A) (size i)

theorem count_boundary (size : ℕ → ℕ) (A : Set ℕ) (n : ℕ) :
    Nat.count (· ∈ A) (offset size n) = ∑ i ∈ Finset.range n, blockCount size A i := by
  induction n with
  | zero => simp
  | succ n ih => rw [offset_succ, Nat.count_add, Finset.sum_range_succ, ih]; rfl

theorem count_le_index_add_one (size : ℕ → ℕ) (A : Set ℕ)
    (hA : ∀ i, blockCount size A i ≤ 1) (i n : ℕ) (hn : n ≤ offset size (i + 1)) :
    Nat.count (· ∈ A) n ≤ i + 1 := by
  have h := Nat.count_monotone (· ∈ A) hn
  rw [count_boundary] at h
  have hs := Finset.sum_le_sum (s := Finset.range (i + 1)) (fun j _ => hA j)
  simpa using h.trans hs

theorem offset_scaled_lower (size : ℕ → ℕ) (M N : ℕ)
    (hsize : ∀ i, N ≤ i → M ≤ size i) (n : ℕ) : M * n ≤ offset size n + M * N := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [offset_succ, Nat.mul_add]
    by_cases hn : N ≤ n
    · have := hsize n hn
      omega
    · have : n + 1 ≤ N := by omega
      have h := (Nat.mul_le_mul_left M this).trans
        (Nat.le_add_left (M * N) (offset size n + size n))
      simpa only [Nat.mul_add] using h

theorem one_per_block_zero (size : ℕ → ℕ) (hpos : ∀ i, 0 < size i)
    (hsize : Tendsto size atTop atTop) (A : Set ℕ)
    (hA : ∀ i, blockCount size A i ≤ 1) : Tendsto (ratio A) atTop (nhds 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall (fun n => ha.trans_le (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  · intro b hb
    obtain ⟨M, hM⟩ := exists_nat_gt ((2 : ℝ) / b)
    have hMpos : (0 : ℝ) < M := (div_pos (by norm_num) hb).trans hM
    have hrecip : (1 : ℝ) / M < b / 2 := by
      apply (div_lt_iff₀ hMpos).mpr
      have := (div_lt_iff₀ hb).mp hM
      nlinarith
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hsize.eventually (eventually_ge_atTop M))
    have hlim : Tendsto (fun n : ℕ => (1 : ℝ) / M + (N + 1 : ℝ) / n) atTop (nhds (1 / M)) := by
      simpa using tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop (a := (N + 1 : ℝ)))
    have hlt := hlim.eventually (eventually_lt_nhds (hrecip.trans (by linarith : b / 2 < b)))
    filter_upwards [hlt, eventually_gt_atTop 0] with n hn hnpos
    apply lt_of_le_of_lt _ hn
    obtain ⟨i, hlo, hhi⟩ := exists_interval size hpos n
    have hc := count_le_index_add_one size A hA i n hhi.le
    have hm := offset_scaled_lower size M N hN i
    have hbound : M * Nat.count (· ∈ A) n ≤ n + M * (N + 1) := by
      have hs := Nat.mul_le_mul_left M hc
      rw [Nat.mul_add, Nat.mul_one] at hs ⊢
      omega
    have hR : (M : ℝ) * Nat.count (· ∈ A) n ≤ n + M * (N + 1 : ℝ) := by exact_mod_cast hbound
    have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
    rw [ratio, div_le_iff₀ hnR]
    apply (mul_le_mul_iff_right₀ hMpos).mp
    field_simp
    nlinarith

/-- A set containing half of each `2p`-block has uniformly positive
ambient density when `1 ≤ pᵢ ≤ i+1`. This coarse bound also controls
prefixes that stop inside a block. -/
theorem half_blocks_count_lower (p : ℕ → ℕ) (hpos : ∀ i, 0 < p i)
    (hsmall : ∀ i, p i ≤ i + 1) (K : Set ℕ)
    (hK : ∀ i, blockCount (fun j => 2 * p j) K i = p i) (n : ℕ) :
    n ≤ 4 * Nat.count (· ∈ K) n + 2 := by
  let size := fun j => 2 * p j
  obtain ⟨i, hlo, hhi⟩ := exists_interval size (fun j => by have := hpos j; dsimp [size]; omega) n
  have hboundary : Nat.count (· ∈ K) (offset size i) = offset p i := by
    rw [count_boundary]
    simp only [size, hK, offset]
  have hdouble : ∀ j, offset size j = 2 * offset p j := by
    intro j
    simp only [offset, size, Finset.mul_sum]
  have hcount := Nat.count_monotone (· ∈ K) hlo
  rw [hboundary] at hcount
  have hprev := offset_ge p hpos i
  have hcur := hsmall i
  rw [offset_succ, hdouble] at hhi
  change n < 2 * offset p i + 2 * p i at hhi
  omega

/-- The discrepancy of a half-filled block prefix is bounded by the size
of its final block, and hence by `p n` when the sizes are monotone. -/
theorem half_blocks_count_error (p : ℕ → ℕ) (hpos : ∀ i, 0 < p i)
    (hmono : Monotone p) (K : Set ℕ)
    (hK : ∀ i, blockCount (fun j => 2 * p j) K i = p i) (n : ℕ) :
    n ≤ 2 * Nat.count (· ∈ K) n + 2 * p n ∧
      2 * Nat.count (· ∈ K) n ≤ n + 2 * p n := by
  let size := fun j => 2 * p j
  have hsize : ∀ i, 0 < size i := fun i => Nat.mul_pos (by omega) (hpos i)
  obtain ⟨i, hlo, hhi⟩ := exists_interval size hsize n
  have hboundary : ∀ j, Nat.count (· ∈ K) (offset size j) = offset p j := by
    intro j
    rw [count_boundary]
    simp only [size, hK, offset]
  have hdouble : ∀ j, offset size j = 2 * offset p j := by
    intro j
    simp only [offset, size, Finset.mul_sum]
  have hlow := Nat.count_monotone (· ∈ K) hlo
  have hupp := Nat.count_monotone (· ∈ K) hhi.le
  rw [hboundary] at hlow hupp
  have hin : i ≤ n := (offset_ge size hsize i).trans hlo
  have hp := hmono hin
  rw [hdouble, offset_succ] at hhi
  rw [hdouble] at hlo
  rw [offset_succ] at hupp
  omega

/-- Sublinear monotone block sizes turn exact half-filling of each block
into natural density one half, including prefixes inside a block. -/
theorem half_blocks_ratio_tendsto (p : ℕ → ℕ) (hpos : ∀ i, 0 < p i)
    (hmono : Monotone p) (hsub : Tendsto (fun n : ℕ => (p n : ℝ) / n) atTop (nhds 0))
    (K : Set ℕ) (hK : ∀ i, blockCount (fun j => 2 * p j) K i = p i) :
    Tendsto (ratio K) atTop (nhds (1 / 2)) := by
  have hlo : Tendsto (fun n : ℕ => (1 / 2 : ℝ) - (p n : ℝ) / n) atTop (nhds (1 / 2)) := by
    simpa using tendsto_const_nhds.sub hsub
  have hhi : Tendsto (fun n : ℕ => (1 / 2 : ℝ) + (p n : ℝ) / n) atTop (nhds (1 / 2)) := by
    simpa using tendsto_const_nhds.add hsub
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hb : (n : ℝ) ≤ 2 * Nat.count (· ∈ K) n + 2 * p n := by
      exact_mod_cast (half_blocks_count_error p hpos hmono K hK n).1
    rw [ratio, le_div_iff₀ hnR]
    have he : ((1 / 2 : ℝ) - (p n : ℝ) / n) * n = (n : ℝ) / 2 - p n := by field_simp
    rw [he]
    linarith
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hb : (2 : ℝ) * Nat.count (· ∈ K) n ≤ n + 2 * p n := by
      exact_mod_cast (half_blocks_count_error p hpos hmono K hK n).2
    rw [ratio, div_le_iff₀ hnR]
    have he : ((1 / 2 : ℝ) + (p n : ℝ) / n) * n = (n : ℝ) / 2 + p n := by field_simp
    rw [he]
    linarith

end GenLimit.Support.FiniteBlockDensity
