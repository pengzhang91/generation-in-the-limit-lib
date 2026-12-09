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

/-! ## The two cited interior-point lower bounds, as hypotheses

The paper proves Lemmas 6.4 and 6.9 in Appendix B from the interior-point
fingerprinting codes of Bun, Nissim, Stemmer and Vadhan, *Differentially
private release and learning of threshold functions* (FOCS 2015; full
version arXiv:1504.07553v2, Appendix B, Lemmas B.3 and B.4, pp. 42–43).
Neither the codes nor any private-learning lower bound exist in Mathlib or
in the library. Following the standing rule for cited results that would
take real work, both are stated below as named propositions, exactly as
printed, and are explicit hypotheses of the results that use them. They are
assumed, not proved. -/

/-- **Cited result taken as a hypothesis** (not proved here). Lemma 6.4 of
Wang and Ye (p. 21), for sample sizes `n ≥ 2`: for `0 ≤ ε` and
`0 ≤ δ < 1/n` there are a finite domain `[N]`, `N ≥ 2`, and a margin
`η > 0` such that every `(ε, δ)`-private mechanism `M : [N]^n → [N]` fails
to return an interior point with probability more than `η` on some input.

Source: a paper lemma derived from BNSV15 Lemma B.4 (arXiv:1504.07553v2,
p. 43), proved in Appendix B of Wang and Ye; assumed. The case `n = 1` is
proved in `Proofs/InteriorPointOne.lean`, and `Results.lemma_6_4` combines the
two cases. -/
def Lemma64InteriorPoint : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ ε δ : ℝ, 0 ≤ ε → 0 ≤ δ → δ < 1 / n →
    ∃ N : ℕ, 2 ≤ N ∧ ∃ η : ℝ, 0 < η ∧ ∀ M : FinMechanism n N, M.IsPrivate ε δ →
      ∃ y : Fin n → Fin N, interiorProb M y < 1 - η

/-- **Cited result taken as a hypothesis** (not proved here). Lemma 6.9 of
Wang and Ye (p. 24), the interior-point lower bound: there is an absolute
`c > 0` such that every `(ε, δ)`-private mechanism `M : [N]^m → [N]` with
`m ≥ 1`, `N ≥ 2`, `0 ≤ ε ≤ 1`, `0 ≤ δ ≤ 1/(12(m+1))` that returns an
interior point with probability at least `2/3` on every input has
`m ≥ c · log* N`.

Source: Bun, Nissim, Stemmer and Vadhan (BNSV15), arXiv:1504.07553v2,
Lemma B.3 (the fingerprinting lower bound for `n` users, `ε ≤ 1`,
`δ ≤ 1/(12n)`, success `2/3`, databases of size `n - 1`) combined with
Lemma B.4 (the tower-size domain), pp. 42–43; assumed. -/
def BNSV15Lemma69 : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (m N : ℕ), 1 ≤ m → 2 ≤ N → ∀ ε δ : ℝ, 0 ≤ ε → ε ≤ 1 → 0 ≤ δ →
      δ ≤ 1 / (12 * ((m : ℝ) + 1)) → ∀ M : FinMechanism m N, M.IsPrivate ε δ →
      (∀ y, 2 / 3 ≤ interiorProb M y) → c * logStar N ≤ m

end GenLimit.PrivateUniformGeneration
