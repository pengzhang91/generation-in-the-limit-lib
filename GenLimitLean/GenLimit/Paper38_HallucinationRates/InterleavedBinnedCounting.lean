import GenLimit.Paper38_HallucinationRates.InterleavedLayerStarts

/-! # Correct binned predictions have vanishing frequency

Before time `n`, a correct binned prediction belongs to one of at most
`sqrt(n)+1` started layers and has token 1 or 2. Nonrepetition turns this
finite set bound into a bound on prediction rounds.
-/

namespace GenLimit.HallucinationRates.JointAdversary

open GenLimit.Generic GenLimit.Support Filter
open scoped Classical Topology

def BinnedCorrectAt (Q : BoxBudget) (G : FreshGenerator (Word Q)) (R : BaseRule Q G) (t : ℕ) : Prop :=
  ∃ w, prediction G (stream Q G R) t = Sum.inr w ∧ w ∈ binnedTarget Q G R

noncomputable def binnedCorrectCount (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (R : BaseRule Q G) (n : ℕ) : ℕ := Nat.count (BinnedCorrectAt Q G R) n

theorem binnedCorrectCount_bound (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (hG : NoOutputRepetitions G) (R : BaseRule Q G) (H : BinnedUnbounded Q G R) (n : ℕ) :
    binnedCorrectCount Q G R n ≤ 2 * (Nat.sqrt n + 1) := by
  let D := finalData Q G R H
  let positions := (Finset.range (Nat.sqrt n + 1)).product ({1, 2} : Finset ℕ)
  let word := fun p : ℕ × ℕ => (Sum.inr (activeLayer p.1, D.label (activeLayer p.1), p.2) : Word Q)
  let pool := positions.image word
  have hc : binnedCorrectCount Q G R n ≤ pool.card := by
    rw [binnedCorrectCount, Nat.count_eq_card_filter_range]
    apply Finset.card_le_card_of_injOn (prediction G (stream Q G R))
    · intro t ht
      obtain ⟨htn, w, hp, hw⟩ := Finset.mem_filter.mp ht
      have hwD : w ∈ activeBinnedLanguage D := by rw [← binnedTarget_eq Q G R H]; exact hw
      obtain ⟨i, hi⟩ := hwD.2
      have hbound := (binned_prediction_layer_le_sqrt Q G R H t i w hw hi.symm hp).trans
        (Nat.sqrt_le_sqrt (Finset.mem_range.mp htn).le)
      have htoks := binned_correct_token Q G R w hw ⟨t, hp⟩
      have hl : D.label (activeLayer i) = w.2.1 := by
        have hh := hwD.1.1
        change w.2.1 = D.label w.1 at hh
        simpa only [hi] using hh.symm
      apply Finset.mem_image.mpr
      refine ⟨(i, w.2.2), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, ?_⟩
      · simpa only [Finset.mem_insert, Finset.mem_singleton] using htoks
      · change Sum.inr (activeLayer i, D.label (activeLayer i), w.2.2) = prediction G (stream Q G R) t
        rw [hp]
        exact congrArg Sum.inr (Prod.ext hi (Prod.ext hl rfl))
    · intro a _ b _ hab
      exact hG (stream Q G R) (stream_injective Q G R) hab
  have hp : pool.card ≤ positions.card := Finset.card_image_le
  have hpos : positions.card = (Nat.sqrt n + 1) * 2 := by simp [positions]
  rw [hpos] at hp
  omega

theorem binnedCorrectCount_div_tendsto_zero (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (hG : NoOutputRepetitions G) (R : BaseRule Q G) (H : BinnedUnbounded Q G R) :
    Tendsto (fun n : ℕ => (binnedCorrectCount Q G R n : ℝ) / n) atTop (nhds 0) := by
  have hlim : Tendsto (fun n : ℕ => 2 * ((Nat.sqrt n : ℝ) / n) + 2 / n) atTop (nhds 0) := by
    simpa using (GenLimit.SparseSquares.natSqrt_div_self_tendsto_zero.const_mul 2).add
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop (a := (2 : ℝ)))
  apply squeeze_zero (fun _ => by positivity) (fun n => ?_) hlim
  have hb : (binnedCorrectCount Q G R n : ℝ) ≤ 2 * ((Nat.sqrt n : ℝ) + 1) := by
    exact_mod_cast binnedCorrectCount_bound Q G hG R H n
  calc
    _ ≤ (2 * ((Nat.sqrt n : ℝ) + 1)) / n := div_le_div_of_nonneg_right hb (Nat.cast_nonneg n)
    _ = _ := by ring

end GenLimit.HallucinationRates.JointAdversary
