import Mathlib.Order.Partition.Finpartition
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Balanced partitions with few crossed groups (Theorem 2.5)

We work on any finite set of strings. Each coordinate assigns distinct natural
ranks. A cut at rank `n` separates the ranks strictly below `n` from the rest.
This lets the construction also apply to finite blocks of an infinite order.
-/

namespace GenLimit.DenseGeneration.MultiOrder

open scoped Classical

variable {α : Type*} [DecidableEq α]

/-- A group has a point on each side of an order prefix. -/
def Crossed (rank : α → ℕ) (n : ℕ) (G : Finset α) : Prop :=
  (∃ x ∈ G, rank x < n) ∧ ∃ y ∈ G, n ≤ rank y

omit [DecidableEq α] in
theorem Crossed.mono {rank : α → ℕ} {n : ℕ} {G A : Finset α}
    (h : Crossed rank n G) (hGA : G ⊆ A) : Crossed rank n A := by
  obtain ⟨⟨x,hx,hxn⟩,y,hy,hyn⟩ := h
  exact ⟨⟨x,hGA hx,hxn⟩,y,hGA hy,hyn⟩

noncomputable def crossingNumber {A : Finset α} (P : Finpartition A)
    (rank : α → ℕ) (n : ℕ) : ℕ :=
  (P.parts.filter (Crossed rank n)).card

private theorem crossingNumber_zero {A : Finset α} (P : Finpartition A)
    {rank : α → ℕ} {n : ℕ} (h : ¬ Crossed rank n A) : crossingNumber P rank n = 0 :=
  Finset.card_filter_eq_zero_iff.mpr fun _ hG hc => h (hc.mono (P.subset hG))

/-- Take exactly the first `l` elements in the restricted coordinate order. -/
private theorem exists_initial_segment (A : Finset α) (rank : α ↪ ℕ)
    (l : ℕ) (hl : l ≤ A.card) :
    ∃ L ⊆ A, L.card = l ∧ ∀ x ∈ L, ∀ y ∈ A \ L, rank x < rank y := by
  induction l with
  | zero => exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
  | succ l ih =>
    obtain ⟨L,hLA,hcard,hsep⟩ := ih (by omega)
    have hnon : (A \ L).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hLA, hcard]
      omega
    obtain ⟨v,hv,hmin⟩ := (A \ L).exists_min_image rank hnon
    obtain ⟨hvA,hvL⟩ := Finset.mem_sdiff.mp hv
    refine ⟨insert v L, Finset.insert_subset hvA hLA, by simp [hvL,hcard], ?_⟩
    intro x hx y hy
    obtain ⟨hyA,hyL'⟩ := Finset.mem_sdiff.mp hy
    have hyL : y ∈ A \ L :=
      Finset.mem_sdiff.mpr ⟨hyA, fun h => hyL' (Finset.mem_insert_of_mem h)⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · apply lt_of_le_of_ne (hmin y hyL)
      intro heq
      exact hyL' (rank.injective heq ▸ Finset.mem_insert_self x L)
    · exact hsep x hx y hyL

/-- Unite partitions of disjoint children. -/
private def join {L R A : Finset α} (P : Finpartition L) (Q : Finpartition R)
    (hdr : Disjoint L R) (hu : L ∪ R = A) : Finpartition A where
  parts := P.parts ∪ Q.parts
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro G hG H hH hne
    rcases Finset.mem_union.mp hG with hG | hG <;> rcases Finset.mem_union.mp hH with hH | hH
    · exact P.disjoint hG hH hne
    · exact hdr.mono (P.subset hG) (Q.subset hH)
    · exact hdr.symm.mono (Q.subset hG) (P.subset hH)
    · exact Q.disjoint hG hH hne
  sup_parts := by simpa only [Finset.sup_union, P.sup_parts, Q.sup_parts] using hu
  bot_notMem := fun h => (Finset.mem_union.mp h).elim P.bot_notMem Q.bot_notMem

private theorem crossing_join_le {L R A : Finset α} (P : Finpartition L) (Q : Finpartition R)
    (hdr : Disjoint L R) (hu : L ∪ R = A) (rank : α → ℕ) (n : ℕ) :
    crossingNumber (join P Q hdr hu) rank n ≤ crossingNumber P rank n + crossingNumber Q rank n := by
  unfold crossingNumber
  change ((P.parts ∪ Q.parts).filter _).card ≤ _
  rw [Finset.filter_union]
  exact Finset.card_union_le _ _

/-- Number of levels, out of the last `d`, which split in a different coordinate. -/
private def otherLevels (k i d : ℕ) : ℕ := ((Finset.range d).filter (fun j => j % k ≠ i)).card

private theorem otherLevels_succ (k i d : ℕ) :
    otherLevels k i (d+1) = otherLevels k i d + (if d % k = i then 0 else 1) := by
  by_cases h : d % k = i <;> simp [otherLevels, Finset.range_add_one, Finset.filter_insert, h]

private theorem partition_at_depth {k s : ℕ} (hk : 0 < k) (hs : 0 < s)
    (rank : Fin k → α ↪ ℕ) (d : ℕ) (A : Finset α) (p : ℕ)
    (hp : 0 < p) (hdepth : p ≤ 2 ^ d) (hsize : A.card = p * s) :
    ∃ P : Finpartition A, (∀ G ∈ P.parts, G.card = s) ∧
      ∀ i : Fin k, ∀ n, crossingNumber P (rank i) n ≤ 2 ^ otherLevels k i d := by
  induction d generalizing A p with
  | zero =>
    have hp1 : p = 1 := le_antisymm (by simpa using hdepth) hp
    have hcard : A.card = s := by simpa [hp1] using hsize
    have hA : A ≠ ⊥ := (Finset.card_pos.mp (show 0 < A.card by omega)).ne_empty
    refine ⟨Finpartition.indiscrete hA, ?_, ?_⟩
    · simpa using hcard
    · intro i n
      exact (Finset.card_filter_le ..).trans (by simp [otherLevels])
  | succ d ih =>
    by_cases hp1 : p = 1
    · have ha : A.card = s := by simpa [hp1] using hsize
      have hA : A ≠ ⊥ := (Finset.card_pos.mp (show 0 < A.card by omega)).ne_empty
      refine ⟨Finpartition.indiscrete hA, by simpa using ha, ?_⟩
      intro i n
      calc
        _ ≤ (Finpartition.indiscrete hA).parts.card := Finset.card_filter_le ..
        _ ≤ _ := by simp only [Finpartition.indiscrete_parts, Finset.card_singleton]; exact Nat.succ_le_of_lt (pow_pos (by decide) _)
    · let axis : Fin k := ⟨d % k, Nat.mod_lt _ hk⟩
      let l := p / 2
      have hl : 0 < l := by dsimp [l]; omega
      have hr : 0 < p - l := by dsimp [l]; omega
      have hle : l ≤ p := Nat.div_le_self _ _
      rw [pow_succ] at hdepth
      have hdL : l ≤ 2 ^ d := by dsimp [l]; omega
      have hdR : p - l ≤ 2 ^ d := by dsimp [l]; omega
      obtain ⟨L,hL,hLc,hsep⟩ := exists_initial_segment A (rank axis) (l*s)
        (hsize ▸ Nat.mul_le_mul_right s hle)
      let R := A \ L
      have hRc : R.card = (p-l)*s := by
        rw [Nat.sub_mul]
        simp [R, Finset.card_sdiff_of_subset hL,hLc,hsize]
      obtain ⟨P,hP,hPc⟩ := ih L l hl hdL hLc
      obtain ⟨Q,hQ,hQc⟩ := ih R (p-l) hr hdR hRc
      have hdr : Disjoint L R := Finset.disjoint_sdiff
      have hu : L ∪ R = A := Finset.union_sdiff_of_subset hL
      refine ⟨join P Q hdr hu, ?_, ?_⟩
      · intro G hG
        exact (Finset.mem_union.mp hG).elim (hP G) (hQ G)
      · intro i n
        have hjoin := crossing_join_le P Q hdr hu (rank i) n
        have hpl := hPc i n
        have hqr := hQc i n
        rw [otherLevels_succ]
        by_cases haxis : d % k = i.val
        · rw [if_pos haxis, Nat.add_zero]
          have heq : axis = i := Fin.ext haxis
          by_cases hleft : Crossed (rank i) n L
          · have hright : ¬ Crossed (rank i) n R := by
              rintro ⟨⟨y,hy,hyn⟩,_⟩
              obtain ⟨_,x,hx,hxn⟩ := hleft
              have hlt := hsep x hx y hy
              rw [heq] at hlt
              omega
            rw [crossingNumber_zero Q hright, Nat.add_zero] at hjoin
            exact hjoin.trans hpl
          · rw [crossingNumber_zero P hleft, Nat.zero_add] at hjoin
            exact hjoin.trans hqr
        · rw [if_neg haxis, pow_succ]
          omega


/-- Each complete cycle contributes a level in the specified coordinate. -/
private theorem otherLevels_le {k : ℕ} (hk : 0 < k) (i : Fin k) (d : ℕ) :
    otherLevels k i d ≤ d - d/k := by
  let hits := (Finset.range d).filter (fun j => j % k = i)
  have hin : Set.MapsTo (fun t => t*k+i.val) (Finset.range (d/k)) hits := by
    intro t ht
    have ht' := Finset.mem_range.mp ht
    have hm : (t+1)*k ≤ (d/k)*k := Nat.mul_le_mul_right _ ht'
    have hd := Nat.div_mul_le_self d k
    have hi := i.isLt
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr ?_, ?_⟩
    · change t*k+i.val < d
      rw [Nat.add_mul, Nat.one_mul] at hm
      omega
    · simp [Nat.add_mod, Nat.mod_eq_of_lt hi]
  have hi : Set.InjOn (fun t : ℕ => t*k+i.val) (Finset.range (d/k)) := by
    intro x _ y _ h
    exact Nat.eq_of_mul_eq_mul_right hk (Nat.add_right_cancel h)
  have hcard : d/k ≤ hits.card := by
    simpa only [Finset.card_range] using Finset.card_le_card_of_injOn _ hin hi
  have hsplit := Finset.filter_card_add_filter_neg_card_eq_card
    (s := Finset.range d) (fun j => j % k = i.val)
  change hits.card + otherLevels k i d = _ at hsplit
  rw [Finset.card_range] at hsplit
  omega

private theorem depth_estimate {k p : ℕ} (hk : 0 < k) (hp : 0 < p) :
    (2 : ℝ) ^ (Nat.clog 2 p - Nat.clog 2 p / k) ≤
      4 * (p : ℝ) ^ (1 - 1/(k : ℝ)) := by
  let d := Nat.clog 2 p
  let z : ℝ := 1 - 1/(k : ℝ)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hz : 0 ≤ z := sub_nonneg.mpr ((div_le_one hkR).2 hk1)
  have hz1 : z ≤ 1 := sub_le_self _ (by positivity)
  have hd : 2 ^ d ≤ 2 * p := by
    by_cases hd0 : d = 0
    · rw [hd0, pow_zero]; omega
    have hp' : 1 < p := by
      by_contra! h
      exact hd0 (Nat.clog_of_right_le_one h _)
    have hpred : 2 ^ (d - 1) < p := Nat.pow_pred_clog_lt_self (by decide) hp'
    calc
      2 ^ d = 2 ^ (d-1+1) := by congr 1; omega
      _ ≤ _ := by rw [pow_succ]; omega
  have hf : (d : ℝ) ≤ (k : ℝ) * ((d/k : ℕ) + 1 : ℝ) := by
    exact_mod_cast (Nat.lt_mul_div_succ d hk).le
  have hde : ((d-d/k : ℕ) : ℝ) ≤ (d : ℝ)*z + 1 := by
    rw [Nat.cast_sub (Nat.div_le_self _ _)]
    dsimp [z]
    rw [mul_sub, mul_one, mul_one_div]
    linarith [(div_le_iff₀ hkR).mpr (by linarith : (d : ℝ) ≤ ((d/k : ℕ) + 1 : ℝ) * k)]
  have hdp : (2 : ℝ)^d ≤ 2 * p := by exact_mod_cast hd
  have h2 : (2 : ℝ)^z ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num) hz1
  change (2 : ℝ) ^ (d-d/k) ≤ 4 * (p : ℝ)^z
  calc
    _ = (2 : ℝ) ^ ((d-d/k : ℕ) : ℝ) := (Real.rpow_natCast ..).symm
    _ ≤ (2 : ℝ) ^ ((d : ℝ)*z+1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hde
    _ = ((2 : ℝ)^d)^z * 2 := by rw [Real.rpow_add_one (by norm_num), Real.rpow_mul (by norm_num), Real.rpow_natCast]
    _ ≤ (2 * (p : ℝ))^z * 2 := by gcongr
    _ = (2 : ℝ)^z * (p : ℝ)^z * 2 := by rw [Real.mul_rpow (by norm_num) (by positivity)]
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (Nat.cast_nonneg p) z)]

/-- Theorem 2.5 and Appendix A. The `m/s` disjoint groups all have size `s`
and obey the bound for every coordinate and every prefix simultaneously. -/
theorem theorem_2_5 {k s : ℕ} (hk : 0 < k) (hs : 0 < s)
    (A : Finset α) (hA : A.Nonempty) (hdiv : s ∣ A.card) (rank : Fin k → α ↪ ℕ) :
    ∃ P : Finpartition A, P.parts.card = A.card / s ∧ (∀ G ∈ P.parts, G.card = s) ∧
      ∀ i : Fin k, ∀ n, (crossingNumber P (rank i) n : ℝ) ≤
        4 * ((A.card / s : ℕ) : ℝ) ^ (1 - 1/(k : ℝ)) := by
  let p := A.card / s
  have hsize : A.card = p*s := (Nat.div_mul_cancel hdiv).symm
  have hp : 0 < p := by
    have hpos := Finset.card_pos.mpr hA
    by_contra! he
    have hzero : p = 0 := Nat.eq_zero_of_le_zero he
    rw [hzero, Nat.zero_mul] at hsize
    omega
  obtain ⟨P,hgroup,hcross⟩ := partition_at_depth hk hs rank (Nat.clog 2 p) A p hp
    (Nat.le_pow_clog (by decide) _) hsize
  refine ⟨P, ?_, hgroup, ?_⟩
  · have hc := P.sum_card_parts
    rw [Finset.sum_congr rfl hgroup] at hc
    simp only [Finset.sum_const, smul_eq_mul] at hc
    exact Nat.eq_of_mul_eq_mul_right hs (hc.trans hsize)
  · intro i n
    have hc : crossingNumber P (rank i) n ≤ 2 ^ (Nat.clog 2 p - Nat.clog 2 p / k) :=
      (hcross i n).trans (Nat.pow_le_pow_right (by decide) (otherLevels_le hk i _))
    exact (show (crossingNumber P (rank i) n : ℝ) ≤ (2 : ℝ)^(_ : ℕ) by exact_mod_cast hc).trans
      (depth_estimate hk hp)

end GenLimit.DenseGeneration.MultiOrder
