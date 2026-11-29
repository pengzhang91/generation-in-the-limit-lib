import GenLimit.Paper39_DenseGeneration.Matching.BatchRanking
import GenLimit.Paper39_DenseGeneration.Randomized.BlockMatching

/-! # The within-block batch game -/

namespace GenLimit.DenseGeneration.Randomized.Batch
open Matching
open scoped BigOperators Classical
variable {q m : ℕ}

def rows (q : ℕ) (arrival : Equiv.Perm (Fin m)) (s : ℕ) := blockRow arrival false (s/q)

noncomputable abbrev choice (q : ℕ) (π arr : Equiv.Perm (Fin m)) :=
  decision (fun x => (π x).val) (rows q arr) Finset.univ

noncomputable def localWins (q : ℕ) (π arr : Equiv.Perm (Fin m)) : Finset (Fin m) :=
  Finset.univ.filter fun x => ∃ s < m*q, choice q π arr s = some x

theorem local_card (q : ℕ) (π arr : Equiv.Perm (Fin m)) :
    (localWins q π arr).card = rankingSize π (rows q arr) (m*q) := by
  let move := choice q π arr
  let T := (Finset.range (m*q)).filter fun t => (move t).isSome
  change _ = T.card
  symm
  apply Finset.card_bij (fun s (hs : s ∈ T) => (move s).get (Finset.mem_filter.mp hs).2)
  · intro s hs
    obtain ⟨ht,hm⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,s,Finset.mem_range.mp ht,(Option.some_get hm).symm⟩
  · intro s hs t ht he
    have h₁ := Option.some_get (Finset.mem_filter.mp hs).2
    have h₂ := Option.some_get (Finset.mem_filter.mp ht).2
    exact decision_injective h₁.symm (h₂.symm.trans (congrArg some he.symm))
  · intro x hx
    obtain ⟨s,hs,he⟩ := (Finset.mem_filter.mp hx).2
    have hm : (move s).isSome := by simp [move,he]
    exact ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs,hm⟩,
      Option.some.inj ((Option.some_get hm).trans he)⟩

/-- Even with no opening slots, the `q` slots of each nonfinal row can
all be charged to the next input. -/
theorem local_mean (hq : 0 < q) (hm : 0 < m) (arr : Equiv.Perm (Fin m)) :
    ((m-1 : ℕ) : ℝ) * Matching.Batch.ratio q ≤
      𝔼 π : Equiv.Perm (Fin m), ((localWins q π arr).card : ℝ) := by
  let U := Finset.range ((m-1)*q)
  let mate (s : ℕ) := arr (if h : s/q+1 < m then ⟨s/q+1,h⟩ else ⟨0,hm⟩)
  have hnext (s : ℕ) (hs : s ∈ U) : s/q+1 < m := by
    have := (Nat.div_lt_iff_lt_mul hq).2 (Finset.mem_range.mp hs)
    omega
  have edge (s : ℕ) (hs : s ∈ U) : mate s ∈ rows q arr s := by
    simp [mate,hnext s hs,rows,blockRow]
  have cap (v : Fin m) : (U.filter (fun s => mate s = v)).card ≤ q := by
    let k := (arr.symm v).val - 1
    have sub : U.filter (fun s => mate s = v) ⊆ Finset.Ico (k*q) ((k+1)*q) := by
      intro s hs
      obtain ⟨hs,he⟩ := Finset.mem_filter.mp hs
      have hk : k = s/q := by
        dsimp only [k]
        rw [← he]
        simp [mate,hnext s hs]
      rw [hk]
      exact Finset.mem_Ico.mpr ⟨Nat.div_mul_le_self s q,(Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self _)⟩
    exact (Finset.card_le_card sub).trans_eq (by simp [Nat.add_mul])
  have hU : U ⊆ Finset.range (m*q) := Finset.range_mono (Nat.mul_le_mul_right _ (Nat.sub_le ..))
  have h := Matching.Batch.expected_size hq _ _ U mate hU edge cap
  simpa only [local_card,Matching.Batch.ratio,U,Finset.card_range,Nat.cast_mul,mul_assoc] using h

noncomputable def blockRate (q m : ℕ) : ℝ :=
  ((m-1 : ℕ) : ℝ) / ((m : ℝ)+1) * Matching.Batch.ratio q

theorem block_rate_limit (q : ℕ) :
    Filter.Tendsto (blockRate q) Filter.atTop (nhds (Matching.Batch.ratio q)) := by
  have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 2
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub h
  convert (hlim.mul_const (Matching.Batch.ratio q)).congr' _ using 1
  · simp
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  simp only [blockRate,Nat.cast_sub hm,Nat.cast_one]
  congr 1
  field_simp
  ring

end GenLimit.DenseGeneration.Randomized.Batch
