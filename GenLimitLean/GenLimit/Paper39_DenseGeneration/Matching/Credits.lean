import GenLimit.Paper39_DenseGeneration.Matching.Prices

/-!
# From single-edge credits to the matching bound

A benchmark matching is given by its matched row set and its injective
partner map. We average the edge estimate over independent uniform levels.
All probabilities here are uniform finite averages.
-/

namespace GenLimit.DenseGeneration.Matching

open scoped BigOperators

variable {n b : ℕ}

/-- Number of matches in the first `m` arrival rows. -/
noncomputable def matchingSize (score : Fin n → ℕ) (rows : ℕ → Finset (Fin n)) (m : ℕ) : ℕ :=
  ((Finset.range m).filter fun t => (decision score rows Finset.univ t).isSome).card

private theorem conservation {V : Type*} [DecidableEq V] (score : V → ℕ) (rows : ℕ → Finset V)
    (start : Finset V) (p : V → ℝ) (m : ℕ) :
    ∑ t ∈ Finset.range m, (decision score rows start t).elim 0 p +
      ∑ x ∈ free score rows start m, p x = ∑ x ∈ start, p x := by
  induction m with
  | zero => simp [free]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    cases hm : decision score rows start m with
    | none =>
      have heq : free score rows start (m+1) = free score rows start m := by
        ext x
        simp [mem_free_succ,hm]
      simpa [heq] using ih
    | some v =>
      have hv := (Finset.mem_inter.mp (pick_spec hm).1).1
      have heq : free score rows start (m+1) = (free score rows start m).erase v := by
        ext x
        simp [mem_free_succ,hm, and_comm,ne_comm]
      rw [heq]
      simp only [Option.elim_some]
      linarith [Finset.sum_erase_add (free score rows start m) p hv]

theorem gains_total (cost : ℕ → ℝ) (f : Fin n → Fin b) (rows : ℕ → Finset (Fin n)) (m : ℕ) :
    ∑ t ∈ Finset.range m, onlineAt cost f rows t + ∑ v, offlineAt cost f rows m v =
      (matchingSize (bucketScore f) rows m : ℝ) := by
  classical
  let score := bucketScore f
  let p (x : Fin n) := cost (f x)
  let rest := free score rows Finset.univ m
  have hpartition : (∑ v, offlineAt cost f rows m v) + ∑ v ∈ rest, p v = ∑ v, p v := by
    have hrest : ∑ v ∈ rest, p v = ∑ v, (if v ∈ rest then p v else 0) := by
      rw [← Finset.sum_filter]
      simp
    rw [hrest, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    change (if v ∈ rest then 0 else p v) + (if v ∈ rest then p v else 0) = _
    split_ifs <;> simp
  have h := conservation score rows Finset.univ p m
  have hrow : ∑ t ∈ Finset.range m,
      (onlineAt cost f rows t + (decision score rows Finset.univ t).elim 0 p) =
      (matchingSize score rows m : ℝ) := by
    rw [matchingSize, Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro t _
    unfold onlineAt
    cases hd : decision score rows Finset.univ t <;>
      simp [← show bucketScore f = score from rfl, p] at hd ⊢
  rw [Finset.sum_add_distrib] at hrow
  change ∑ t ∈ Finset.range m, (decision score rows Finset.univ t).elim 0 p +
    ∑ x ∈ rest, p x = _ at h
  change _ = (matchingSize score rows m : ℝ)
  linarith

theorem gain_total (f : Fin n → Fin b) (rows : ℕ → Finset (Fin n)) (m : ℕ) :
    ∑ t ∈ Finset.range m, onlineGain f rows t + ∑ v, offlineGain f rows m v =
      (matchingSize (bucketScore f) rows m : ℝ) := gains_total (price b) f rows m

private def swapLevel (v : Fin n) : ((Fin n → Fin b) × Fin b) ≃ ((Fin n → Fin b) × Fin b) where
  toFun z := (Function.update z.1 v z.2, z.1 v)
  invFun z := (Function.update z.1 v z.2, z.1 v)
  left_inv z := by simp
  right_inv z := by simp

theorem expect_update (hb : 0 < b) (v : Fin n) (F : (Fin n → Fin b) → ℝ) :
    (𝔼 f, 𝔼 j, F (Function.update f v j)) = 𝔼 f, F f := by
  letI : Nonempty (Fin b) := ⟨⟨0,hb⟩⟩
  have h := Fintype.expect_equiv (swapLevel (b := b) v)
    (fun z => F (Function.update z.1 v z.2)) (fun z => F z.1) (fun _ => rfl)
  simpa only [← Finset.univ_product_univ, Finset.expect_product, Fintype.expect_const] using h

theorem expected_edge_credit (hb : 0 < b) (rows : ℕ → Finset (Fin n))
    {m t : ℕ} (ht : t < m) {v : Fin n} (hedge : v ∈ rows t) :
    Randomized.rankingRatio b ≤ 𝔼 f : Fin n → Fin b, (onlineGain f rows t + offlineGain f rows m v) := by
  letI : Nonempty (Fin b) := ⟨⟨0,hb⟩⟩
  rw [← expect_update hb v]
  calc
    _ = 𝔼 _f : Fin n → Fin b, Randomized.rankingRatio b := (Fintype.expect_const _).symm
    _ ≤ _ := by
      apply Finset.expect_le_expect
      intro f _
      rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, le_div_iff₀ (by exact_mod_cast hb)]
      simpa [mul_comm (Randomized.rankingRatio b)] using edge_credit_sum f rows ht hedge

/-- The bound for uniform levels with a fixed tie order, against every
feasible offline benchmark matching. -/
theorem bucket_bound (hb : 0 < b) (rows : ℕ → Finset (Fin n))
    (m : ℕ) (U : Finset ℕ) (mate : ℕ → Fin n)
    (hU : U ⊆ Finset.range m) (hedge : ∀ t ∈ U, mate t ∈ rows t) (hinj : Set.InjOn mate U) :
    (U.card : ℝ) * Randomized.rankingRatio b ≤
      𝔼 f : Fin n → Fin b, (matchingSize (bucketScore f) rows m : ℝ) := by
  classical
  calc
    _ = ∑ _t ∈ U, Randomized.rankingRatio b := by simp
    _ ≤ ∑ t ∈ U, 𝔼 f : Fin n → Fin b, (onlineGain f rows t + offlineGain f rows m (mate t)) :=
      Finset.sum_le_sum fun t ht => expected_edge_credit hb rows (Finset.mem_range.mp (hU ht)) (hedge t ht)
    _ = 𝔼 f : Fin n → Fin b, ∑ t ∈ U, (onlineGain f rows t + offlineGain f rows m (mate t)) :=
      (Finset.expect_sum_comm ..).symm
    _ ≤ _ := by
      apply Finset.expect_le_expect
      intro f _
      rw [← gain_total, Finset.sum_add_distrib]
      apply add_le_add
      · apply Finset.sum_le_sum_of_subset_of_nonneg hU
        intro t _ _
        unfold onlineGain onlineAt
        split
        · rfl
        · exact sub_nonneg.mpr (price_mem_Icc _ _).2
      · rw [← Finset.sum_image hinj]
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        intro x _ _
        unfold offlineGain offlineAt
        split
        · rfl
        · exact (price_mem_Icc _ _).1

end GenLimit.DenseGeneration.Matching
