import GenLimit.Paper39_DenseGeneration.Matching.BatchPrices
import GenLimit.Paper39_DenseGeneration.Matching.Competitive

/-! # Finite Ranking with several slots per arrival -/

namespace GenLimit.DenseGeneration.Matching.Batch

open scoped BigOperators Topology Classical
open Filter

variable {q n b : ℕ}

/-- Charging up to `q` benchmark slots to each partner spends at most its full credit. -/
theorem charge_partners (hq : 0 < q) (U : Finset ℕ) (mate : ℕ → Fin n)
    (hcap : ∀ v, (U.filter (fun t => mate t = v)).card ≤ q)
    (p : Fin n → ℝ) (hp : ∀ v, 0 ≤ p v) :
    ∑ t ∈ U, p (mate t)/q ≤ ∑ v, p v := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  calc
    _ = ∑ t ∈ U, ∑ v, (if mate t = v then p v/q else 0) := by simp
    _ = ∑ v, ∑ t ∈ U, (if mate t = v then p v/q else 0) := Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro v _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ hqR]
      simpa only [mul_comm (p v)] using mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (hcap v) : (((U.filter (fun t => mate t = v)).card : ℕ) : ℝ) ≤ q) (hp v)

theorem bucket_bound (hq : 0 < q) (hb : 0 < b) (rows : ℕ → Finset (Fin n))
    (m : ℕ) (U : Finset ℕ) (mate : ℕ → Fin n)
    (hU : U ⊆ Finset.range m) (hedge : ∀ t ∈ U, mate t ∈ rows t)
    (hcap : ∀ v, (U.filter (fun t => mate t = v)).card ≤ q) :
    (U.card : ℝ) * (1 - price q b 0) ≤
      𝔼 f : Fin n → Fin b, (matchingSize (bucketScore f) rows m : ℝ) := by
  let p := price q b
  calc
    _ = ∑ _t ∈ U, (1 - p 0) := by simp [p, mul_sub]
    _ ≤ ∑ t ∈ U, 𝔼 f : Fin n → Fin b, (onlineAt p f rows t + offlineAt p f rows m (mate t)/q) :=
      Finset.sum_le_sum fun t ht => expected_edge hq hb rows (Finset.mem_range.mp (hU ht)) (hedge t ht)
    _ = 𝔼 f : Fin n → Fin b, ∑ t ∈ U, (onlineAt p f rows t + offlineAt p f rows m (mate t)/q) :=
      (Finset.expect_sum_comm ..).symm
    _ ≤ _ := by
      apply Finset.expect_le_expect
      intro f _
      rw [← gains_total p, Finset.sum_add_distrib]
      apply add_le_add
      · apply Finset.sum_le_sum_of_subset_of_nonneg hU
        intro t _ _
        unfold onlineAt
        split
        · rfl
        · exact sub_nonneg.mpr (price_bounds _ _ _).2
      · apply charge_partners hq U mate hcap
        intro v
        unfold offlineAt
        split
        · rfl
        · exact (price_bounds _ _ _).1

/-- Under a uniform permutation of the offline vertices, each eligible slot of a
benchmark of offline degree at most `q` earns `1 - exp(-1/q)` in expectation. -/
theorem expected_size (hq : 0 < q) (rows : ℕ → Finset (Fin n)) (m : ℕ)
    (U : Finset ℕ) (mate : ℕ → Fin n) (hU : U ⊆ Finset.range m)
    (hedge : ∀ t ∈ U, mate t ∈ rows t)
    (hcap : ∀ v, (U.filter (fun t => mate t = v)).card ≤ q) :
    (U.card : ℝ) * (1 - Real.exp (-(1/(q : ℝ)))) ≤
      𝔼 π : Equiv.Perm (Fin n), (rankingSize π rows m : ℝ) := by
  apply le_of_tendsto (tendsto_const_nhds.mul (tendsto_const_nhds.sub (price_limit hq)))
  filter_upwards [eventually_gt_atTop 0] with b hb
  letI : Nonempty (Fin b) := ⟨⟨0,hb⟩⟩
  calc
    _ = 𝔼 _e : Equiv.Perm (Fin n), (U.card : ℝ) * (1 - price q b 0) := (Fintype.expect_const _).symm
    _ ≤ 𝔼 e : Equiv.Perm (Fin n), 𝔼 f : Fin n → Fin b,
        (matchingSize (bucketScore f) (mapRows e rows) m : ℝ) := by
      apply Finset.expect_le_expect
      intro e _
      apply bucket_bound hq hb _ m U (e ∘ mate) hU
      · intro t ht
        exact Finset.mem_map.mpr ⟨mate t,hedge t ht,rfl⟩
      · intro v
        simpa [Function.comp_apply, Equiv.apply_eq_iff_eq_symm_apply] using hcap (e.symm v)
    _ = 𝔼 f : Fin n → Fin b, 𝔼 e : Equiv.Perm (Fin n),
        (matchingSize (bucketScore f) (mapRows e rows) m : ℝ) := Finset.expect_comm ..
    _ = _ := by simp_rw [uniform_relabel (injective_bucketScore _)]; exact Fintype.expect_const _

end GenLimit.DenseGeneration.Matching.Batch
