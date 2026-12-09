import GenLimit.Paper45_PrivateUniformGeneration.Definitions
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.MeasureTheory.Measure.Real

/-!
# The private interior-point problem

Lemmas 6.4 and 6.9 of Wang and Ye (arXiv:2611.00797v1), pp. 21 and 24,
quoting Bun–Nissim–Stemmer–Vadhan (BNSV15).

A mechanism `M : [N]^m → [N]` is a randomized map from `Fin m → Fin N` to
probability laws on `Fin N` (discrete sigma-algebra). The paper's ordered
domain `[N] = {1, …, N}` is `Fin N = {0, …, N - 1}` with its order; the shift
does not matter. Privacy is again the library's replacement privacy.
-/

namespace GenLimit.PrivateUniformGeneration

open MeasureTheory

/-- A randomized mechanism `[N]^m → [N]`. -/
structure FinMechanism (m N : ℕ) where
  /-- The output law on each input. -/
  law : (Fin m → Fin N) → Measure (Fin N)
  /-- Each output law is a probability measure. -/
  prob : ∀ y, IsProbabilityMeasure (law y)

/-- `(ε, δ)`-differential privacy of a mechanism on `[N]^m`. -/
def FinMechanism.IsPrivate {m N : ℕ} (ε δ : ℝ) (M : FinMechanism m N) : Prop :=
  Privacy.DifferentiallyPrivate ε (ENNReal.ofReal δ) M.law

/-- `r` lies between the least and the largest entry of `y`
(`min_i y_i ≤ r ≤ max_i y_i` when `m ≥ 1`). -/
def InteriorAt {m N : ℕ} (y : Fin m → Fin N) (r : Fin N) : Prop :=
  (∃ i, y i ≤ r) ∧ ∃ i, r ≤ y i

/-- The probability that `M` returns an interior point of `y`. -/
noncomputable def interiorProb {m N : ℕ} (M : FinMechanism m N) (y : Fin m → Fin N) : ℝ :=
  (M.law y).real {r | InteriorAt y r}

end GenLimit.PrivateUniformGeneration
