import GenLimit.Paper46_PACLearningToSample.Proofs.Samples

/-!
# P46 proofs: Lemma 6.18 (blueprint NF1–NF5)

Both data sets are the multiset of the non-`⊥` outcomes of `N₀` i.i.d. draws
of a one-draw law (`simulatedOne`, `filteredOne`); the one-draw laws are
within `(1 − w)(α_g + p δ_gen)` (NF3), and subadditivity (SA1) and data
processing (TV13) finish.
-/

namespace GenLimit.PACLearningToSample.Proofs

open GenLimit.DiscreteIID GenLimit.PACLearningToSample
open scoped ENNReal NNReal

noncomputable section

universe u

variable {α : Type u}

/-- One draw of the simulated data (the same law as `Results.simulatedOne`). -/
def simOne [Inhabited α] (Lstar : Finset α) (Dgen : PMF α) (w p : ℝ≥0)
    (hw : w ≤ 1) (hp : p ≤ 1) : PMF (Option (α × Bool)) :=
  (PMF.bernoulli w hw).bind fun b =>
    if b then (uniformOn Lstar).map fun x => some (x, true)
    else (PMF.bernoulli p hp).bind fun keep =>
      if keep then Dgen.map fun x => some (x, false) else PMF.pure none

/-- One draw of the ideal filtered data: `x ∼ w U⁺_{L*} + (1 − w) U⁺_g`,
labeled by `L*`, a negative kept with probability `p`. -/
def filteredOne [Inhabited α] [DecidableEq α] (Lstar g : Finset α) (w p : ℝ≥0) (hw : w ≤ 1)
    (hp : p ≤ 1) : PMF (Option (α × Bool)) :=
  (mixture w hw (uniformOn Lstar) (uniformOn g)).bind fun x =>
    if x ∈ Lstar then PMF.pure (some (x, true))
    else (PMF.bernoulli p hp).map fun keep => if keep then some (x, false) else none

/-- The multiset of non-`⊥` outcomes. -/
def keptMultiset (l : List (Option (α × Bool))) : Multiset (α × Bool) :=
  ((l.filterMap id : List (α × Bool)) : Multiset (α × Bool))

/-- NF1 (`simulatedData_eq`). -/
theorem simulatedData_eq' [Inhabited α] (Lstar : Finset α) (Dgen : PMF α) (w p : ℝ≥0)
    (hw : w ≤ 1) (hp : p ≤ 1) (N₀ : ℕ) :
    simulatedData Lstar Dgen w p hw hp N₀ =
      (samples (simOne Lstar Dgen w p hw hp) N₀).map keptMultiset := by
  sorry

/-- NF2: the filtered data is the kept multiset of `N₀` i.i.d. ideal draws. -/
theorem filteredData_eq [Inhabited α] [DecidableEq α] (Lstar g : Finset α) (w p : ℝ≥0)
    (hw : w ≤ 1) (hp : p ≤ 1) (N₀ : ℕ) :
    filteredData Lstar g w p hw hp N₀ =
      (samples (filteredOne Lstar g w p hw hp) N₀).map keptMultiset := by
  sorry

/-- NF3: the one-draw laws are within `(1 − w)(α_g + p δ_gen)`. -/
theorem tvDist_simOne_filteredOne [Fintype α] [DecidableEq α] [Inhabited α]
    (Lstar g : Finset α) (hL : Lstar.Nonempty) (hg : g.Nonempty) (w p : ℝ≥0) (hw : w ≤ 1)
    (hp : p ≤ 1) (Dgen : PMF α) (δgen : ℝ) (hgen : tvDist (uniformOn g) Dgen ≤ δgen) :
    tvDist (simOne Lstar Dgen w p hw hp) (filteredOne Lstar g w p hw hp) ≤
      (1 - (w : ℝ)) * (probability (uniformOn g) ↑Lstar + p * δgen) := by
  sorry

/-- NF4 (`lemma_6_18`). -/
theorem lemma_6_18' [Fintype α] [DecidableEq α] [Inhabited α] (Lstar g : Finset α)
    (hL : Lstar.Nonempty) (hg : g.Nonempty) (w p : ℝ≥0) (hw0 : 0 < w) (hw : w < 1)
    (hp0 : 0 < p) (hp : p < 1) (N₀ : ℕ) (hN : 1 ≤ N₀) (Dgen : PMF α) (δgen : ℝ)
    (hgen : tvDist (uniformOn g) Dgen ≤ δgen) :
    tvDist (simulatedData Lstar Dgen w p hw.le hp.le N₀)
        (filteredData Lstar g w p hw.le hp.le N₀) ≤
      N₀ * (1 - (w : ℝ)) * (probability (uniformOn g) ↑Lstar + p * δgen) := by
  sorry

end

end GenLimit.PACLearningToSample.Proofs
