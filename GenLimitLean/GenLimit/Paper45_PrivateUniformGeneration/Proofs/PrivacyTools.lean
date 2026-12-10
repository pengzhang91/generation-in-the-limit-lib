import GenLimit.Paper45_PrivateUniformGeneration.InteriorPoint
import GenLimit.Support.ApproximatePrivacy
import Mathlib.Probability.Kernel.Defs
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Tools for approximate differential privacy

The general facts about the library's `Privacy.DifferentiallyPrivate` used in
Sections 5 and 6 of Wang and Ye (arXiv:2611.00797v1) are proved in
`GenLimit.Support.ApproximatePrivacy` and exported here: post-processing
(`dp_map`), re-encoding of inputs (`dp_comp`), monotonicity in the parameters
(`dp_mono`), the bound on expectations of `[0, 1]`-valued functions (the
"level sets" step in the proof of Theorem 5.17, p. 20, `dp_lintegral`),
composition with a Markov kernel that is nearly insensitive to the input
(`dp_bind`), mixtures over a public seed (Lemma 6.10, `dp_mixture`), and two
facts about neighbouring datasets (`neighbors_sdiff_card`, `ofFn_eq_split`).
This file adds monotonicity of the paper's `IsPrivate`.
-/

namespace GenLimit.PrivateUniformGeneration

open MeasureTheory ProbabilityTheory
open scoped ENNReal

export GenLimit.Support.ApproximatePrivacy (dp_map dp_comp dp_mono dp_lintegral dp_bind
  dp_mixture neighbors_sdiff_card ofFn_eq_split)

/-- PT4. `IsPrivate` is monotone in both (real) parameters. -/
theorem IsPrivate.mono {X : Type*} {n : ℕ} {A : SetMechanism X n} {ε ε' δ δ' : ℝ}
    (h : IsPrivate ε δ A) (hε : ε ≤ ε') (hδ : δ ≤ δ') : IsPrivate ε' δ' A :=
  dp_mono hε (ENNReal.ofReal_le_ofReal hδ) h

end GenLimit.PrivateUniformGeneration
