import GenLimit.Paper45_PrivateUniformGeneration.Results.Supporting
import GenLimit.Paper45_PrivateUniformGeneration.Proofs.UpperBound
import GenLimit.Paper45_PrivateUniformGeneration.Proofs.LowerBound
import Mathlib.Probability.Kernel.Defs
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Private uniform generation: main results

Di Wang and Peng Ye, *Private Uniform Language Generation*,
arXiv:2611.00797v1 (31 Oct 2026).

* Theorem 1.1: private uniform generatability ⇔ `CDim(C) < ∞` and
  `NBDim(C) < ∞`, split into `theorem_1_1_mp` and `theorem_1_1_mpr`.
* Theorem 1.2 and Theorem 5.16: the upper bound (private selection of a
  profile block).
* Theorem 5.17: excluding the input examples at an additive privacy cost.
* Theorem 1.3 and Theorem 6.1: the lower bound
  `n ≥ max(CDim(C) + 1, h_fin(C), Ω(log* NBDim(C)))`.
* Lemma 4.5: the two finiteness conditions are incomparable.
* Corollary 6.8: `NBDim(C) ≤ 2^{NBDim₂(C)} - 1`.
* Lemma C.3: finite Littlestone dimension of `C∞∩` bounds `NBDim(C)`.

Cited results taken as hypotheses: the BNSV15 interior-point lower bounds
`Lemma64InteriorPoint` (Lemma 6.4, `n ≥ 2`) and `BNSV15Lemma69` (Lemma 6.9)
are explicit hypotheses of `theorem_1_1_mp`, `theorem_1_1`, `theorem_1_3` and
`theorem_6_1` only. Theorems 1.2, 5.16, 5.17, Corollary 6.8 and the direction
(⇐) of Theorem 1.1 carry no such hypothesis.

Conventions: see `Definitions`. Asymptotic statements (`O`, `Ω`) are stated
with an explicit absolute constant quantified before the universe `X`, the
class and all parameters.
-/

namespace GenLimit.PrivateUniformGeneration.Results

open MeasureTheory GenLimit.Generic GenLimit.PrivateUniformGeneration
open scoped ENNReal

universe u

variable {X : Type u}

/-- Theorem 1.1, direction (⇒). A privately uniformly generatable class
(Section 3.2: `(1, δₙ)`-privacy with `δₙ = o(1/n)`) over a countable space has
finite closure dimension and finite nested branching dimension.

The proof goes through Theorem 6.1, which uses the cited interior-point
lower bounds of BNSV15. They are **cited results taken as hypotheses**:
`Lemma64InteriorPoint` (Lemma 6.4 for `n ≥ 2`, a paper lemma from BNSV15
Lemma B.4) and `BNSV15Lemma69` (Lemma 6.9, BNSV15 Lemmas B.3 and B.4,
arXiv:1504.07553v2, pp. 42–43); see `InteriorPoint.lean`. -/
theorem theorem_1_1_mp (h64 : Lemma64InteriorPoint) (h69 : BNSV15Lemma69) [Countable X]
    {C : LanguageClass X} (hne : C.Nonempty) (hU : UUS C) :
    PrivatelyUniformlyGeneratable C → HasFiniteClosureDimension C ∧ NBDim C ≠ ⊤ :=
  finite_dims_of_privatelyUniformlyGeneratable h64 h69 hne hU

/-- Theorem 1.1, direction (⇐). A class over a countable space with finite
closure dimension and finite nested branching dimension is privately
uniformly generatable. This direction uses no cited result. -/
theorem theorem_1_1_mpr [Countable X] {C : LanguageClass X} (hne : C.Nonempty) (hU : UUS C) :
    HasFiniteClosureDimension C ∧ NBDim C ≠ ⊤ → PrivatelyUniformlyGeneratable C :=
  fun h => privatelyUniformlyGeneratable_of_finite_dims hne hU h.1 h.2

/-- Theorem 1.1. A language class over a countable space is privately
uniformly generatable (Section 3.2: `(1, δₙ)`-privacy with `δₙ = o(1/n)`) if
and only if both its closure dimension and its nested branching dimension
are finite. Assembled from `theorem_1_1_mp` and `theorem_1_1_mpr`; only
(⇒) uses the cited hypotheses `Lemma64InteriorPoint` and `BNSV15Lemma69`. -/
theorem theorem_1_1 (h64 : Lemma64InteriorPoint) (h69 : BNSV15Lemma69) [Countable X]
    {C : LanguageClass X} (hne : C.Nonempty) (hU : UUS C) :
    PrivatelyUniformlyGeneratable C ↔ HasFiniteClosureDimension C ∧ NBDim C ≠ ⊤ :=
  ⟨theorem_1_1_mp h64 h69 hne hU, theorem_1_1_mpr hne hU⟩

/-- Theorem 1.2. There is an absolute constant `K` such that for every class
with `CDim(C) < c` (so `c = CDim(C) + 1` is allowed, including
`CDim(C) = -1`) and `NBDim(C) = D`, and all `ε, δ ∈ (0, 1)`, every sample size
`n ≥ c + K · D 2^D / ε · (D + log₂(1/(εδ)))` has an `(ε, δ)`-private
uniform generator. -/
theorem theorem_1_2 : ∃ K : ℝ, 0 < K ∧
    ∀ {X : Type u} [Countable X] (C : LanguageClass X), C.Nonempty → UUS C →
    ∀ (c D : ℕ), CDimLT C c → NBDim C = D →
    ∀ ε δ : ℝ, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
    ∀ n : ℕ, (c : ℝ) + K * ((D : ℝ) * 2 ^ D / ε) * ((D : ℝ) + Real.logb 2 (1 / (ε * δ))) ≤ n →
      ∃ A : SetMechanism X n, IsPrivate ε δ A ∧ IsUniformGenerator C n A :=
  private_generator_exists

/-- Theorem 1.3. There is an absolute constant `c > 0` such that if
`n ≥ 1`, `0 < ε ≤ 1`, `0 ≤ δ ≤ 1/(12n)` and `A` is an `(ε, δ)`-private uniform
generator for `C` with sample size `n`, then `n > CDim(C)`, `NBDim(C)` is
finite and `n ≥ c · log* NBDim(C)`.

The proof goes through Lemmas 6.5 and 6.10, which use the cited BNSV15
interior-point bounds; they are **cited results taken as hypotheses**
(`Lemma64InteriorPoint`, `BNSV15Lemma69`, see `InteriorPoint.lean`). -/
theorem theorem_1_3 (h64 : Lemma64InteriorPoint) (h69 : BNSV15Lemma69) :
    ∃ c : ℝ, 0 < c ∧
    ∀ {X : Type u} [Countable X] (C : LanguageClass X), C.Nonempty → UUS C →
    ∀ (n : ℕ) (ε δ : ℝ), 1 ≤ n → 0 < ε → ε ≤ 1 → 0 ≤ δ → δ ≤ 1 / (12 * (n : ℝ)) →
    ∀ A : SetMechanism X n, IsPrivate ε δ A → IsUniformGenerator C n A →
      CDimLT C n ∧ NBDim C ≠ ⊤ ∧ c * logStar (NBDim C).toNat ≤ n :=
  lower_bound_intro h64 h69

/-- Lemma 4.5. Closure dimension and nested branching dimension are
incomparable, already for countable classes: one class has `CDim = 1` and
`NBDim = ∞`, another has `CDim = ∞` and `NBDim = 1`. -/
theorem lemma_4_5 :
    (∃ (Y : Type) (_ : Countable Y) (C : LanguageClass Y), C.Countable ∧ C.Nonempty ∧
        UUS C ∧ HasClosureDimension C 1 ∧ NBDim C = ⊤) ∧
    (∃ (Y : Type) (_ : Countable Y) (C : LanguageClass Y), C.Countable ∧ C.Nonempty ∧
        UUS C ∧ HasInfiniteClosureDimension C ∧ NBDim C = 1) := by
  obtain ⟨a1, a2, a3, a4⟩ := lemma_A_1
  obtain ⟨b1, b2, b3, b4⟩ := lemma_A_2
  exact ⟨⟨ℚ, inferInstance, _, a1, ⟨Set.Ioo 0 1, 0, 1, zero_lt_one, rfl⟩, a2, a3, a4⟩,
    ⟨ℕ × ℕ, inferInstance, _, b1, ⟨_, 1, le_rfl, rfl⟩, b2, b3, b4⟩⟩

/-- Theorem 5.16. Let `0 ≤ CDim(C) = c < ∞`, `NBDim(C) = D < ∞`,
`h_fin(C) = h`, `0 < ε, δ < 1`, and let the public threshold `m` satisfy
`m ≥ c + 8h(2^D + 1)/ε · max{ln(2(2^D+1)/ε), ln((2^D+1)/δ) + ε/4}`. Then for
every input length `n` there is an `(ε, δ)`-private algorithm whose output is
almost surely infinite on every input, and almost surely an infinite subset
of the closure `⟨Ŝ⟩_C` when `Ŝ` lies in a language of `C` and `|Ŝ| ≥ m`. -/
theorem theorem_5_16 [Countable X] {C : LanguageClass X} (hne : C.Nonempty) (hU : UUS C)
    {c h D : ℕ} (hc : HasClosureDimension C c) (hfin0 : (⋂₀ C).Finite)
    (hh : hfin C = h) (hD : NBDim C = D)
    {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) (hδ1 : δ < 1) (m : ℕ)
    (hm : (c : ℝ) + 8 * h * (2 ^ D + 1) / ε *
        max (Real.log (2 * (2 ^ D + 1) / ε)) (Real.log ((2 ^ D + 1) / δ) + ε / 4) ≤ m)
    (n : ℕ) :
    ∃ A : SetMechanism X n, IsPrivate ε δ A ∧
      (∀ S, A.law S {Z | Z.Infinite} = 1) ∧
      ∀ S : Fin n → X, (∃ L ∈ C, Set.range S ⊆ L) → m ≤ (sequenceSample S).card →
        A.law S {Z | Z.Infinite ∧ Z ⊆ commonCore C (sequenceSample S)} = 1 :=
  selection_exists hne hU hc hfin0 hh hD hε hε1 hδ hδ1 m hm n

/-- Theorem 5.16, "in particular": the threshold
`m = c + O(h 2^D / ε · (D + log(1/ε) + log(1/δ)))` satisfies the displayed
condition (with `D = NBDim(C) ≥ 1`, which holds for every nonempty class). -/
theorem theorem_5_16_threshold : ∃ K : ℝ, 0 < K ∧
    ∀ (c h D : ℕ), 1 ≤ D → ∀ ε δ : ℝ, 0 < ε → ε < 1 → 0 < δ → δ < 1 → ∀ m : ℕ,
      (c : ℝ) + K * ((h : ℝ) * 2 ^ D / ε) *
          ((D : ℝ) + Real.logb 2 (1 / ε) + Real.logb 2 (1 / δ)) ≤ m →
      (c : ℝ) + 8 * h * (2 ^ D + 1) / ε *
          max (Real.log (2 * (2 ^ D + 1) / ε)) (Real.log ((2 ^ D + 1) / δ) + ε / 4) ≤ m :=
  threshold_sufficient

/-- Theorem 5.17. From an `(ε, δ)`-private algorithm whose output is almost
surely infinite on every input, and any `η > 0`, there is an
`(ε, δ + η)`-private algorithm that first samples `K = A(S)` and then
outputs, almost surely, an infinite subset of `K ∖ Ŝ`. The second stage is a
Markov kernel `κ S` applied to the first stage's output. The paper's
`δ ≥ 0` is explicit here: without it the statement fails when `δ + η ≤ 0`. -/
theorem theorem_5_17 [Countable X] {n : ℕ} {ε δ : ℝ} (A : SetMechanism X n)
    (hδ : 0 ≤ δ) (hp : IsPrivate ε δ A) (hinf : ∀ S, A.law S {Z | Z.Infinite} = 1) {η : ℝ} (hη : 0 < η) :
    ∃ (κ : (Fin n → X) → ProbabilityTheory.Kernel (Set X) (Set X)) (B : SetMechanism X n),
      (∀ S, ProbabilityTheory.IsMarkovKernel (κ S)) ∧
      (∀ S, B.law S = (A.law S).bind (κ S)) ∧
      (∀ S (K : Set X), K.Infinite → κ S K {Z | Z.Infinite ∧ Z ⊆ K \ Set.range S} = 1) ∧
      IsPrivate ε (δ + η) B :=
  exclusion_exists A hδ hp hinf hη

/-- Corollary 6.8 (rank comparison). If `h_fin(C) < ∞` and
`NBDim₂(C) < ∞` then `NBDim(C) ≤ 2^{NBDim₂(C)} - 1`. -/
theorem corollary_6_8 {C : LanguageClass X} (hne : C.Nonempty) (hU : UUS C)
    (hh : hfin C ≠ ⊤) (h2 : NBDimK C 2 ≠ ⊤) :
    NBDim C ≤ ((2 ^ (NBDimK C 2).toNat - 1 : ℕ) : ℕ∞) :=
  nbdim_le_two_pow hne hU hh h2

/-- Theorem 6.1. There is an absolute constant `c > 0` such that if `n ≥ 1`,
`0 ≤ ε ≤ 1`, `0 < δ ≤ 1/(12n)` and `A` is an `(ε, δ)`-private uniform
generator for `C` with sample size `n`, then `n > CDim(C)`, `n ≥ h_fin(C)`,
`NBDim(C)` is finite and `n ≥ c · log* NBDim(C)`.

`n ≥ h_fin(C)` comes from Lemma 6.5 (which applies Lemma 6.4) and the
`log*` bound from Lemma 6.10 (which applies Lemma 6.9). These cited BNSV15
results are **taken as hypotheses** (`Lemma64InteriorPoint`,
`BNSV15Lemma69`, see `InteriorPoint.lean`). -/
theorem theorem_6_1 (h64 : Lemma64InteriorPoint) (h69 : BNSV15Lemma69) :
    ∃ c : ℝ, 0 < c ∧
    ∀ {X : Type u} [Countable X] (C : LanguageClass X), C.Nonempty → UUS C →
    ∀ (n : ℕ) (ε δ : ℝ), 1 ≤ n → 0 ≤ ε → ε ≤ 1 → 0 < δ → δ ≤ 1 / (12 * (n : ℝ)) →
    ∀ A : SetMechanism X n, IsPrivate ε δ A → IsUniformGenerator C n A →
      CDimLT C n ∧ hfin C ≤ n ∧ NBDim C ≠ ⊤ ∧ c * logStar (NBDim C).toNat ≤ n :=
  lower_bound_main h64 h69

/-- Lemma C.3. If the Littlestone dimension of `C∞∩` is `ℓ < ∞`, then
`NBDim(C) ≤ 2^{ℓ+1} - 1`. Littlestone trees and shattering are P02's. -/
theorem lemma_C_3 {C : LanguageClass X} {ℓ : ℕ}
    (hℓ : LiRamanTewari.HasShatteredLittlestoneTree (infClosure C) ℓ)
    (hℓ1 : ¬ LiRamanTewari.HasShatteredLittlestoneTree (infClosure C) (ℓ + 1)) :
    NBDim C ≤ ((2 ^ (ℓ + 1) - 1 : ℕ) : ℕ∞) := by
  rw [NBDim, NBDimK_le_iff]
  intro d T hT
  by_contra hlt
  have hd : 2 ^ (ℓ + 1) ≤ d := by
    have : ¬ d ≤ 2 ^ (ℓ + 1) - 1 := fun h => hlt (by exact_mod_cast h)
    have : 1 ≤ 2 ^ (ℓ + 1) := Nat.one_le_two_pow
    omega
  obtain ⟨c, -, hcm, hcs⟩ := exists_strictChain_of_isNBTree d T hT
  exact hℓ1 (littlestone_of_strictChain hcs (ℓ + 1) 0 _ (by omega)
    fun j _ hj => hcm j (by omega))

end GenLimit.PrivateUniformGeneration.Results
