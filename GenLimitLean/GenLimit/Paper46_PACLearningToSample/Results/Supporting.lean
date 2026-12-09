import GenLimit.Paper46_PACLearningToSample.Constructions
import GenLimit.Paper46_PACLearningToSample.Algorithm2
import GenLimit.Paper46_PACLearningToSample.Proofs.Statistical
import GenLimit.Paper46_PACLearningToSample.Proofs.Densifier
import GenLimit.Paper46_PACLearningToSample.Proofs.PrintedCounterexample
import GenLimit.Paper46_PACLearningToSample.Proofs.NegFilter
import GenLimit.Paper46_PACLearningToSample.Proofs.Blum
import GenLimit.Paper46_PACLearningToSample.Proofs.Signature

/-!
# Paper 46: supporting statements

Total-variation facts used throughout, the remark after Definition 11,
Remark 1, the cited ε-net theorem (as an explicit hypothesis), the lemmas of
Sections 6.3–6.5 (6.13, 6.14, 6.18, 6.21), the combinatorial content of
Lemma 6.4, the per-round step of Theorem 6.12 (Claim 3.3) and the failure of
Algorithm 2 as printed.
-/

namespace GenLimit.PACLearningToSample.Results

open GenLimit.DiscreteIID GenLimit.PACLearningToSample
open scoped ENNReal NNReal

universe u

variable {α : Type u}

/-! ## Total variation -/

theorem tvDist_nonneg (p q : PMF α) : 0 ≤ tvDist p q :=
  mul_nonneg (by norm_num) (tsum_nonneg fun _ => abs_nonneg _)

theorem tvDist_comm (p q : PMF α) : tvDist p q = tvDist q p := by
  unfold tvDist
  congr 1
  exact tsum_congr fun x => abs_sub_comm _ _

theorem tvDist_le_one (p q : PMF α) : tvDist p q ≤ 1 :=
  Proofs.tvDist_le_one' p q

theorem tvDist_triangle (p q r : PMF α) : tvDist p r ≤ tvDist p q + tvDist q r :=
  Proofs.tvDist_triangle' p q r

/-- The event form `|p(E) − q(E)| ≤ TV(p, q)`, used in the proofs of
Lemma 6.14, Theorem 6.12, Lemma 6.18 and Theorem 6.20. -/
theorem abs_probability_sub_le_tvDist (p q : PMF α) (E : Set α) :
    |probability p E - probability q E| ≤ tvDist p q :=
  Proofs.abs_probability_sub_le_tvDist' p q E

/-- Data processing: a deterministic map does not increase total variation. -/
theorem tvDist_map_le {β : Type*} (p q : PMF α) (f : α → β) :
    tvDist (p.map f) (q.map f) ≤ tvDist p q :=
  Proofs.tvDist_map_le' p q f

/-- Subadditivity over i.i.d. samples (proof of Lemma 6.14):
`TV(p^{⊗N}, q^{⊗N}) ≤ N · TV(p, q)`. -/
theorem tvDist_samples_le (p q : PMF α) (N : ℕ) :
    tvDist (samples p N) (samples q N) ≤ N * tvDist p q :=
  Proofs.tvDist_samples_le' p q N

/-- The total variation between two uniform distributions (proof of
Proposition A.1, p. 48): `TV(U_S, U_L) = max(1 − |S∩L|/|S|, 1 − |S∩L|/|L|)`. -/
theorem tvDist_uniformOn [DecidableEq α] [Inhabited α] (S L : Finset α) (hS : S.Nonempty)
    (hL : L.Nonempty) :
    tvDist (uniformOn S) (uniformOn L) =
      max (1 - ((S ∩ L).card : ℝ) / S.card) (1 - ((S ∩ L).card : ℝ) / L.card) :=
  Proofs.tvDist_uniformOn' S L hS hL

/-- The paper's `Pr_{x∼Unif}[x ∈ s]` is the probability of `s` under Mathlib's
uniform distribution on the domain. -/
theorem mass_eq_probability [Fintype α] [Nonempty α] (s : Finset α) :
    mass s = probability (PMF.uniformOfFintype α) ↑s :=
  Proofs.mass_eq_probability' s

/-! ## The remark after Definition 11 (p. 24) -/

/-- Replacing a failure by a fixed point `x₀` gives a law within `δ` of
`U⁺_s`: the distribution `D` of the specification is within `δ/2` of uniform
and failures have probability at most `δ/2`. -/
theorem genSpec_failure_replaced [Inhabited α] (s : Finset α) (hs : s.Nonempty)
    (out : PMF (Option α)) (δ : ℝ) (hδ : 0 < δ) (h : GenSpec s out δ) (x₀ : α) :
    tvDist (out.map fun o => o.getD x₀) (uniformOn s) ≤ δ :=
  Proofs.genSpec_failure_replaced' s hs out δ hδ h x₀

/-! ## Remark 1 (p. 4) -/

/-- The memorizing sampler `G₁` (and the "creative" `G₂`, with `S ∪ T` in place
of `S`): for a nonempty `S ⊆ L*`, `TV(U_S, U⁺_{L*}) = 1 − |S|/|L*|`. -/
theorem remark_1_memorizer [DecidableEq α] [Inhabited α] (S L : Finset α) (hS : S.Nonempty)
    (hSL : S ⊆ L) :
    tvDist (uniformOn S) (uniformOn L) = 1 - (S.card : ℝ) / L.card :=
  Proofs.remark_1_memorizer' S L hS hSL

/-- The empirical distribution `(1/|S|) ∑_{i∈S} δ_{xᵢ}` of a nonempty sample. -/
noncomputable def empirical [Inhabited α] : List α → PMF α
  | [] => PMF.pure default
  | x :: xs => PMF.ofMultiset ((x :: xs : List α) : Multiset α) (by simp)

/-- Remark 1, without conditioning on the sample: averaged over `N ≥ 1` i.i.d.
draws, the memorizing sampler's law is exactly the target law, so the
unconditional distance is `0`. -/
theorem remark_1_unconditional [Inhabited α] (p : PMF α) (N : ℕ) :
    (samples p (N + 1)).bind empirical = p := by
  have h : (empirical : List α → PMF α) = Proofs.empiricalLaw := by
    funext l
    cases l <;> rfl
  rw [h]
  exact Proofs.remark_1_unconditional' p N

/-! ## Statistical complexity (Section 5, Appendix B) -/

/-- **Cited (assumed).** The ε-net theorem [Haussler–Welzl 1987;
Blumer–Ehrenfeucht–Haussler–Warmuth 1989] in the `O`-form used in Appendix B
(p. 49): for a set family `R` of VC dimension `d`, `N ≥ c(d(log(1/ε) + 1) +
log(1/δ))/ε` i.i.d. draws from any `D` hit every set of `D`-mass at least `ε`,
except with probability at most `δ`. -/
def EpsNetTheorem : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (β : Type) [Fintype β] [DecidableEq β] (D : PMF β)
    (R : Finset (Finset β)) (ε δ : ℝ), 0 < ε → ε < 1 → 0 < δ → δ < 1 → ∀ N : ℕ,
      c * ((R.vcDim : ℝ) * (Real.log (1 / ε) + 1) + Real.log (1 / δ)) / ε ≤ N →
        probability (samples D N) {S | ∃ t ∈ R, ε ≤ probability D ↑t ∧ ∀ x ∈ S, x ∉ t} ≤ δ

/-- Appendix B: the class `R = {P \ Q_h : h ∈ C}` of missed true positives has VC
dimension at most `VC(C)` (the paper: `O(VC(C))`). -/
theorem vcDim_missed_le [Fintype α] [DecidableEq α] (C : Set (Concept α)) (P : Finset α) :
    (((Set.toFinite C).toFinset.image lang).image fun Q => P \ Q).vcDim ≤ vcDimC C :=
  Proofs.vcDim_missed_le' C P

/-- Rejection sampling with finitely many seeds (end of Appendix B): every
nonempty finite set has a sampler within any `η > 0` of uniform. -/
theorem exists_sampler_tvDist_le [Inhabited α] (s : Finset α) (hs : s.Nonempty) (η : ℝ)
    (hη : 0 < η) : ∃ G : Sampler α, tvDist G.law (uniformOn s) ≤ η :=
  Proofs.exists_sampler_tvDist_le' s hs η hη

/-- Theorem 5.1 with a general confidence, as the proof of Appendix B gives it:
`N ≥ c (VC(C)(log(1/ε) + 1) + log(1/δ))/ε` samples suffice for the minimal
consistent hypothesis, sampled with finitely many seeds. -/
theorem theorem_5_1_general (hnet : EpsNetTheorem) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (C : Set (Concept (Word n))),
      ∃ A : ℝ → List (Word n) → Sampler (Word n),
        ∀ ε δ : ℝ, 0 < ε → ε < 1 → 0 < δ → δ < 1 → ∀ N : ℕ,
          c * ((vcDimC C : ℝ) * (Real.log (1 / ε) + 1) + Real.log (1 / δ)) / ε ≤ N →
            ∀ f ∈ C, (lang f).Nonempty →
              1 - δ ≤ probability (samples (uniformOn (lang f)) N)
                {S | tvDist (A ε S).law (uniformOn (lang f)) ≤ ε} :=
  Proofs.theorem_5_1_general' hnet

/-- Theorem 5.1 for a finite class without the ε-net theorem:
`N ≥ (2/ε) log(100|C|)` samples suffice (Lemma 6.13 in place of the ε-net
argument, `log|C|` in place of `VC(C)`). -/
theorem theorem_5_1_finite {n : ℕ} (C : Set (Concept (Word n))) :
    ∃ A : ℝ → List (Word n) → Sampler (Word n),
      ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ N : ℕ, (2 / ε) * Real.log (100 * C.ncard) ≤ N →
        ∀ f ∈ C, (lang f).Nonempty →
          (99 / 100 : ℝ) ≤ probability (samples (uniformOn (lang f)) N)
            {S | tvDist (A ε S).law (uniformOn (lang f)) ≤ ε} :=
  Proofs.theorem_5_1_finite' C

/-! ## Lemmas 6.13 and 6.14 (Claims 3.1 and 3.2) -/

/-- Lemma 6.13 (p. 26; Claim 3.1): if `N ≥ (1/ε) log(|C|/δ)`, then with
probability at least `1 − δ` over `N` i.i.d. draws from `U⁺_{L*}`, every concept
of `C` that is positive on all draws has breadth `Pr_{U⁺_{L*}}[f = 1] ≥ 1 − ε`. -/
theorem lemma_6_13 [Fintype α] [Inhabited α] (C : Set (Concept α)) (L : Finset α)
    (hL : L.Nonempty) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (N : ℕ)
    (hN : (1 / ε) * Real.log (C.ncard / δ) ≤ N) :
    probability (samples (uniformOn L) N)
      {S | ∃ f ∈ C, (∀ x ∈ S, f x = true) ∧
        probability (uniformOn L) {x | f x = true} < 1 - ε} ≤ δ :=
  Proofs.lemma_6_13' C L hL ε δ hε hδ N hN

/-- Lemma 6.14 (p. 27; Claim 3.2), for any nonempty `g` in place of
`⋂_{j<i} hʲ`: if `N ≥ (1/c) log(2|C|/δ)` and each draw has law `D` within
`δ/(2N)` of `U⁺_g`, then with probability at least `1 − δ` every concept of `C`
that is negative on all `N` draws satisfies
`Pr_{Unif}[g ∧ f] ≤ c · Pr_{Unif}[g]`. -/
theorem lemma_6_14 [Fintype α] [Inhabited α] (C : Set (Concept α)) (g : Finset α)
    (hg : g.Nonempty) (D : PMF α) (c δ : ℝ) (hc : 0 < c) (hδ : 0 < δ) (N : ℕ)
    (hN : (1 / c) * Real.log (2 * C.ncard / δ) ≤ N) (hD : tvDist D (uniformOn g) ≤ δ / (2 * N)) :
    probability (samples D N)
      {S | ∃ f ∈ C, (∀ x ∈ S, f x = false) ∧
        c * mass g < mass (g.filter fun x => f x = true)} ≤ δ :=
  Proofs.lemma_6_14' C g hg D c δ hc hδ N hN hD

/-- Claim 3.3 (p. 11) for one round, the first step of the proof of
Theorem 6.12: if `D` is within `η` of `U⁺_g` and `|L* ∩ g| ≤ β|g|`, then all `N`
draws from `D` lie outside `L*` with probability at least `1 − Nβ − Nη`. -/
theorem claim_3_3 [DecidableEq α] [Inhabited α] (L g : Finset α) (hg : g.Nonempty) (D : PMF α)
    (η β : ℝ) (hD : tvDist D (uniformOn g) ≤ η) (hβ : ((L ∩ g).card : ℝ) ≤ β * g.card)
    (N : ℕ) :
    1 - N * β - N * η ≤ probability (samples D N) {S | ∀ x ∈ S, x ∉ L} :=
  Proofs.claim_3_3' L g hg D η β hD hβ N

/-! ## Algorithm 2 as printed fails -/

/-- **Proof gap in Theorem 6.12.** Algorithm 2 as printed draws artificial
negatives from `h⁰` in round 1 without checking that `h⁰` is much larger than
`L*` (Claim 3.3 needs `α₀ ≥ α/(8γ)`, which nothing guarantees for `i = 1`). On
the cube `{−1,1}¹` with `C = {x ↦ x₁, x ↦ −1}`, target `L* = {1}`, exact oracles,
`ε = 99/100`, `δ = 1/2` and `α̂ = 1/2`: `N⁺ = 6`, `N⁻ = 7`, round 1 draws seven
copies of the target point as negatives, ERM prefers the all-negative concept
(6 errors against 7), the count of the empty intersection is `0`, and the
algorithm returns a hypothesis of breadth `0`. The corrected order is
`algorithm2`. -/
theorem algorithm2_printed_counterexample :
    ∃ (C : Set (Concept (Word 1))) (O : DensifierOracles (Word 1)) (f : Concept (Word 1))
      (ε δ αhat : ℝ),
      IsERMOracle C O.erm ∧ IsApproxGeneratorForIntersections C 2 O.gen ∧
      IsApproxCounterForIntersections C 2 O.count ∧ f ∈ C ∧ (lang f).Nonempty ∧
      0 < ε ∧ ε < 1 ∧ 0 < δ ∧ δ < 1 ∧
      mass (lang f) ≤ αhat ∧ αhat ≤ (1 + ε) * mass (lang f) ∧
      probability (algorithm2Printed O default (uniformOn (lang f)) 1 C.ncard ε δ αhat)
        {hs | 1 - ε ≤ probability (uniformOn (lang f)) ↑(interLang hs)} < 1 - δ :=
  Proofs.algorithm2_printed_counterexample'

/-! ## Lemma 6.18 (p. 33) -/

/-- Lemma 6.18 (p. 33): the simulated data of Algorithm 3 is within
`N₀(1 − w)(α_g + p δ_gen)` of the filtered ideal data in total variation, where
`α_g = Pr_{U⁺_g}[L*(x) = 1]` and `TV(U⁺_g, D_gen) ≤ δ_gen`. Training sets are
multisets (the printed `{…} ∪ {…}`). -/
theorem lemma_6_18 [Fintype α] [DecidableEq α] [Inhabited α] (Lstar g : Finset α)
    (hL : Lstar.Nonempty) (hg : g.Nonempty) (w p : ℝ≥0) (hw0 : 0 < w) (hw : w < 1)
    (hp0 : 0 < p) (hp : p < 1) (N₀ : ℕ) (hN : 1 ≤ N₀) (Dgen : PMF α) (δgen : ℝ)
    (hgen : tvDist (uniformOn g) Dgen ≤ δgen) :
    tvDist (simulatedData Lstar Dgen w p hw.le hp.le N₀) (filteredData Lstar g w p hw.le hp.le N₀) ≤
      N₀ * (1 - (w : ℝ)) * (probability (uniformOn g) ↑Lstar + p * δgen) :=
  Proofs.lemma_6_18' Lstar g hL hg w p hw0 hw hp0 hp N₀ hN Dgen δgen hgen

/-- One draw of the simulated data in the proof of Lemma 6.18:
`w (U⁺_{L*}, +) + (1 − w) p (D_gen, −) + (1 − w)(1 − p) ⊥`. -/
noncomputable def simulatedOne [Inhabited α] (Lstar : Finset α) (Dgen : PMF α) (w p : ℝ≥0)
    (hw : w ≤ 1) (hp : p ≤ 1) : PMF (Option (α × Bool)) :=
  (PMF.bernoulli w hw).bind fun b =>
    if b then (uniformOn Lstar).map fun x => some (x, true)
    else (PMF.bernoulli p hp).bind fun keep =>
      if keep then Dgen.map fun x => some (x, false) else PMF.pure none

/-- The identity used in the proof of Lemma 6.18: the simulated data is the
multiset of non-`⊥` outcomes of `N₀` i.i.d. draws of `simulatedOne`. -/
theorem simulatedData_eq [Inhabited α] (Lstar : Finset α) (Dgen : PMF α) (w p : ℝ≥0)
    (hw : w ≤ 1) (hp : p ≤ 1) (N₀ : ℕ) :
    simulatedData Lstar Dgen w p hw hp N₀ =
      (samples (simulatedOne Lstar Dgen w p hw hp) N₀).map
        fun l => ((l.filterMap id : List (α × Bool)) : Multiset (α × Bool)) :=
  Proofs.simulatedData_eq' Lstar Dgen w p hw hp N₀

/-! ## Section 6.2: Lemma 6.4 -/

section Blum

variable {k : ℕ}

/-- The first `k` bits of `x_s^i` are `i`. -/
theorem wordIndex_blumPoint (G : Bits k → Bits (2 * k)) (s i : Bits k) :
    wordIndex (blumPoint G s i) = i :=
  Proofs.wordIndex_blumPoint' G s i

/-- Lemma 6.4 (p. 19, [Blu94]), without running time: a single map, built from
the public `G` only, computes `x_s^j` and `c_s(x_s^j)` from `x_s^i` and `j > i`. -/
theorem lemma_6_4_core (G : Bits k → Bits (2 * k)) :
    ∃ forward : Word (k * (k + 1)) → Bits k → Word (k * (k + 1)) × Bool,
      ∀ s i j : Bits k, bitsVal i < bitsVal j →
        forward (blumPoint G s i) j = (blumPoint G s j, blumLabel G s j) :=
  Proofs.lemma_6_4_core' G

/-- Consequence of Lemma 6.4: the hypothesis `h_{s, x_s^i, b}` depends on `x_s^i`
and `b` only, not on the seed. -/
theorem blumHyp_seed_free (G : Bits k → Bits (2 * k)) (s s' i : Bits k)
    (h : blumPoint G s i = blumPoint G s' i) (b : Bool) :
    blumHyp G s (blumPoint G s i) b = blumHyp G s' (blumPoint G s' i) b :=
  Proofs.blumHyp_seed_free' G s s' i h b

end Blum

/-! ## Section 6.5: Lemma 6.21 and intersections -/

section Signature

variable {k ℓ d r : ℕ}

/-- Lemma 6.21, item 1 (p. 38): if `pk(s) = p`, then `L_{p,s} = V_p` and
`m ↦ (p, m, Sign(m, sk(s)), 0^{r+1})` is a bijection from `{0,1}^ℓ` onto
`L_{p,s}`; in particular `|L_{p,s}| = 2^ℓ`. -/
theorem lemma_6_21_valid (S : UniqueSignatureScheme k ℓ d r) (p : Bits k) (s : Bits r)
    (h : S.pk s = p) :
    sigLang S p s = sigV S p ∧
      Set.BijOn (fun m => (p, m, S.sign m s, zeroTag r)) Set.univ ↑(sigLang S p s) ∧
      (sigLang S p s).card = 2 ^ ℓ :=
  Proofs.lemma_6_21_valid' S p s h

/-- Lemma 6.21, item 2 (p. 39): if `pk(s) ≠ p`, the tagging map is a bijection
from `{0,1}^ℓ × {0,1}^d` onto `L_{p,s}`; in particular `|L_{p,s}| = 2^{ℓ+d}`. -/
theorem lemma_6_21_invalid (S : UniqueSignatureScheme k ℓ d r) (p : Bits k) (s : Bits r)
    (h : S.pk s ≠ p) :
    Set.BijOn
        (fun md : Bits ℓ × Bits d =>
          if S.vrfy md.1 p md.2 then (p, md.1, md.2, zeroTag r) else (p, md.1, md.2, oneTag s))
        Set.univ ↑(sigLang S p s) ∧
      (sigLang S p s).card = 2 ^ (ℓ + d) :=
  Proofs.lemma_6_21_invalid' S p s h

/-- p. 38: for `s ≠ s'`, `L_{p,s} ∩ L_{p,s'} = V_p` (the sets `W_{p,s}` and
`W_{p,s'}` are disjoint), so an intersection oracle for two concepts of `C`
samples valid signatures. -/
theorem sigLang_inter (S : UniqueSignatureScheme k ℓ d r) (p : Bits k) (s s' : Bits r)
    (h : s ≠ s') : sigLang S p s ∩ sigLang S p s' = sigV S p :=
  Proofs.sigLang_inter' S p s s' h

end Signature

end GenLimit.PACLearningToSample.Results
