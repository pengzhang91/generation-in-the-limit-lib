import GenLimit.Paper39_DenseGeneration.Matching.Ranking
import GenLimit.Paper39_DenseGeneration.Randomized.Constants
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# A finite priority-level analysis of Ranking

A vertex first compares its level in `Fin b`, then its identifier. A matching
edge at level `j` assigns `price b j` to the offline vertex and its complement
to the online vertex. The price differences telescope exactly to the finite
constant of Theorem 2.3.
-/

namespace GenLimit.DenseGeneration.Matching

variable {b n : ℕ}

/-- Integer priority with a fixed deterministic tie order. -/
def bucketScore (f : Fin n → Fin b) (v : Fin n) : ℕ := (f v).val * n + v.val

theorem injective_bucketScore (f : Fin n → Fin b) : Function.Injective (bucketScore f) := by
  intro x y h
  have heq := congrArg (· % n) h
  exact Fin.ext (by simpa [bucketScore, Nat.add_mod, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] using heq)

theorem bucketScore_lt {f : Fin n → Fin b} {x y : Fin n} (h : f x < f y) :
    bucketScore f x < bucketScore f y := by
  have hle := Nat.mul_le_mul_right n (Nat.succ_le_of_lt (show (f x).val < (f y).val from h))
  rw [Nat.succ_mul] at hle
  dsimp [bucketScore]
  omega

theorem level_le_of_score_le {f : Fin n → Fin b} {x y : Fin n} (h : bucketScore f x ≤ bucketScore f y) :
    f x ≤ f y := le_of_not_gt fun hlt => h.not_gt (bucketScore_lt hlt)

noncomputable def price (b j : ℕ) : ℝ := (1 - 1/((b : ℝ)+1))^(b-j)

theorem price_mem_Icc (b j : ℕ) : price b j ∈ Set.Icc 0 1 :=
  ⟨pow_nonneg (Randomized.base_mem_Icc b).1 _, pow_le_one₀ (Randomized.base_mem_Icc b).1
    (Randomized.base_mem_Icc b).2⟩

theorem price_mono (b : ℕ) : Monotone (price b) := fun _ _ h =>
  pow_le_pow_of_le_one (Randomized.base_mem_Icc b).1 (Randomized.base_mem_Icc b).2 (Nat.sub_le_sub_left h b)

@[simp] theorem price_last (b : ℕ) : price b b = 1 := by simp [price]

theorem price_step {b j : ℕ} (hj : j < b) :
    (b : ℝ) * (price b (j+1) - price b j) = price b j := by
  have h : b-j = b-(j+1)+1 := by omega
  unfold price
  rw [h, pow_succ]
  field_simp
  ring

theorem price_sum (b l : ℕ) (hl : l ≤ b) :
    ∑ j ∈ Finset.range l, price b j = (b : ℝ) * (price b l - price b 0) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    linarith [price_step (b := b) (j := l) (by omega)]

/-- Mean total credit obtained at one benchmark edge with threshold `l`. -/
theorem threshold_sum {b l : ℕ} (hl : l ≤ b) :
    ∑ j : Fin b, ((1 - price b l) + if j.val < l then price b j else 0) =
      (b : ℝ) * Randomized.rankingRatio b := by
  classical
  have hf : ∑ j : Fin b, (if j.val < l then price b j else 0) = ∑ j ∈ Finset.range l, price b j := by
    rw [Finset.sum_fin_eq_sum_range]
    calc
      _ = ∑ j ∈ Finset.range b, (if j < l then price b j else 0) :=
        Finset.sum_congr rfl fun j hj => dif_pos (Finset.mem_range.mp hj)
      _ = _ := by
        rw [← Finset.sum_filter]
        congr
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
  rw [Finset.sum_add_distrib, hf, price_sum b l hl]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hzero : price b 0 = 1 - Randomized.rankingRatio b := by simp [price, Randomized.rankingRatio]
  rw [hzero]
  ring

/-- The last matching horizon is exclusive. -/
noncomputable def offlineAt (p : ℕ → ℝ) (f : Fin n → Fin b) (rows : ℕ → Finset (Fin n)) (m : ℕ) (v : Fin n) : ℝ :=
  if v ∈ free (bucketScore f) rows Finset.univ m then 0 else p (f v)

noncomputable def onlineAt (p : ℕ → ℝ) (f : Fin n → Fin b) (rows : ℕ → Finset (Fin n)) (t : ℕ) : ℝ :=
  match decision (bucketScore f) rows Finset.univ t with
  | none => 0
  | some x => 1 - p (f x)

noncomputable abbrev offlineGain (f : Fin n → Fin b) := offlineAt (price b) f
noncomputable abbrev onlineGain (f : Fin n → Fin b) := onlineAt (price b) f

private theorem deleted_decision_update (f : Fin n → Fin b) (rows : ℕ → Finset (Fin n))
    (v : Fin n) (j : Fin b) (t : ℕ) :
    decision (bucketScore (Function.update f v j)) rows (Finset.univ.erase v) t =
      decision (bucketScore f) rows (Finset.univ.erase v) t := by
  apply decision_congr_order (injective_bucketScore _) (injective_bucketScore _)
  intro x hx y hy
  simp [bucketScore, Function.update_of_ne (Finset.mem_erase.mp hx).1,
    Function.update_of_ne (Finset.mem_erase.mp hy).1]

/-- Removing one offline vertex fixes a single threshold for all of its possible levels.
The online and offline inequalities hold separately for any monotone price schedule. -/
theorem gain_threshold (p : ℕ → ℝ) (hprice : ∀ j, p j ∈ Set.Icc 0 1)
    (hmono : Monotone p) (hlast : p b = 1) (f : Fin n → Fin b)
    (rows : ℕ → Finset (Fin n)) {m t : ℕ} (ht : t < m) {v : Fin n} (hedge : v ∈ rows t) :
    ∃ l ≤ b, ∀ j : Fin b,
      1 - p l ≤ onlineAt p (Function.update f v j) rows t ∧
      (if j.val < l then p j else 0) ≤ offlineAt p (Function.update f v j) rows m v := by
  let deleted := decision (bucketScore f) rows (Finset.univ.erase v) t
  let threshold := deleted.elim b (fun x => (f x).val)
  have hth : threshold ≤ b := by cases hd : deleted <;> simp [threshold,hd, Nat.le_of_lt (Fin.isLt _)]
  refine ⟨threshold,hth,?_⟩
  intro j
  let f' := Function.update f v j
  have hupdate : decision (bucketScore f') rows (Finset.univ.erase v) t = deleted :=
    deleted_decision_update f rows v j t
  have hne {w : Fin n} (hw : deleted = some w) : w ≠ v := by
    have hs := (Finset.mem_inter.mp (pick_spec hw).1).1
    have hsub : free (bucketScore f) rows (Finset.univ.erase v) t ⊆ Finset.univ.erase v :=
      free_antitone _ _ _ (Nat.zero_le t)
    exact (Finset.mem_erase.mp (hsub hs)).1
  have hrow : 1 - p threshold ≤ onlineAt p f' rows t := by
    cases hd : deleted with
    | none =>
      simp only [threshold,hd,Option.elim_none,hlast,sub_self]
      unfold onlineAt
      split
      · rfl
      · exact sub_nonneg.mpr (hprice _).2
    | some w =>
      obtain ⟨x,hx,hbetter⟩ := match_le_deleted (injective_bucketScore f') rows Finset.univ v (hupdate.trans hd)
      have hlevel := level_le_of_score_le hbetter
      have hfw : f' w = f w := Function.update_of_ne (hne hd) _ _
      rw [hfw] at hlevel
      simpa only [threshold,hd,Option.elim_some, onlineAt,hx] using
        (sub_le_sub_left (hmono (show (f' x).val ≤ (f w).val from hlevel)) 1)
  refine ⟨hrow, ?_⟩
  change (if j.val < threshold then p j else 0) ≤ offlineAt p f' rows m v
  split_ifs with hj
  · have hnot := matched_above_threshold (injective_bucketScore f') rows Finset.univ hedge
        (fun w hw => by
          have hd : deleted = some w := hupdate.symm.trans hw
          have hfw : f' w = f w := Function.update_of_ne (hne hd) _ _
          apply bucketScore_lt
          change (f' v).val < (f' w).val
          rw [hfw, show f' v = j from Function.update_self ..]
          simpa only [threshold,hd,Option.elim_some] using hj)
    have hn : v ∉ free (bucketScore f') rows Finset.univ m :=
      fun h => hnot (free_antitone _ _ _ ht h)
    simp [offlineAt,hn,f', Function.update_self]
  · unfold offlineAt
    split
    · rfl
    · exact (hprice _).1

/-- Holding all other levels fixed, summing over the level of `v` gives
the required finite competitive credit at the edge `(t,v)`. -/
theorem edge_credit_sum (f : Fin n → Fin b) (rows : ℕ → Finset (Fin n))
    {m t : ℕ} (ht : t < m) {v : Fin n} (hedge : v ∈ rows t) :
    (b : ℝ) * Randomized.rankingRatio b ≤
      ∑ j : Fin b, (onlineGain (Function.update f v j) rows t +
        offlineGain (Function.update f v j) rows m v) := by
  obtain ⟨l,hl,h⟩ := gain_threshold (price b) (price_mem_Icc b) (price_mono b)
    (price_last b) f rows ht hedge
  rw [← threshold_sum hl]
  exact Finset.sum_le_sum fun j _ => add_le_add (h j).1 (h j).2

end GenLimit.DenseGeneration.Matching
