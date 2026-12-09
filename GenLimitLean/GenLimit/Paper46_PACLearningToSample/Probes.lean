import GenLimit.Paper46_PACLearningToSample.Results.Overview
import GenLimit.Paper46_PACLearningToSample.Bridges

/-!
# Paper 46: non-vacuity probes

Every statement here is proved. The probes check that the definitions mean
what the paper says on small instances and that the hypotheses of the main
statements can be met:

* the table of Example 1 (Blum's construction for `k = 2`), by evaluation;
* `tvDist` vanishes on equal laws and equals `1` on distinct point masses;
* exact counting, exact generation and an ERM oracle meet Definitions 9–11
  simultaneously, together with every other hypothesis of Theorem 6.12;
* Definition 1 holds for a class with a one-point language;
* a toy unique signature scheme exists, so Section 6.5 is not vacuous;
* uniform laws are balanced (Definition 19).
-/

namespace GenLimit.PACLearningToSample.Probes

open GenLimit.DiscreteIID GenLimit.PACLearningToSample GenLimit.PACLearningToSample.Results
open scoped ENNReal NNReal

universe u

variable {α : Type u}

/-! ## Example 1 (p. 19) -/

/-- The toy PRG of Example 1: `00 ↦ 1000`, `01 ↦ 0110`, `10 ↦ 0111`,
`11 ↦ 1101`. -/
def example1PRG : Bits 2 → Bits (2 * 2) := fun u =>
  match u 0, u 1 with
  | false, false => padWord 4 [true, false, false, false]
  | false, true => padWord 4 [false, true, true, false]
  | true, false => padWord 4 [false, true, true, true]
  | true, true => padWord 4 [true, true, false, true]

/-- A two-bit string from its bits. -/
def b2 (x y : Bool) : Bits 2 := padWord 2 [x, y]

/-- The table of Example 1 with `s = 10`: the special strings `x_s^i` and the
labels `c_s(x_s^i) = LSB(f_s(i))`. -/
theorem example_1_table :
    blumPoint example1PRG (b2 true false) (b2 false false) =
        padWord 6 [false, false, true, true, true, false] ∧
      blumPoint example1PRG (b2 true false) (b2 false true) =
        padWord 6 [false, true, true, true, false, false] ∧
      blumPoint example1PRG (b2 true false) (b2 true false) =
        padWord 6 [true, false, false, true, false, false] ∧
      blumPoint example1PRG (b2 true false) (b2 true true) =
        padWord 6 [true, true, false, false, false, false] ∧
      ggmValue example1PRG (b2 true false) (b2 false false) = b2 false true ∧
      ggmValue example1PRG (b2 true false) (b2 false true) = b2 true false ∧
      ggmValue example1PRG (b2 true false) (b2 true false) = b2 true true ∧
      ggmValue example1PRG (b2 true false) (b2 true true) = b2 false true ∧
      blumLabel example1PRG (b2 true false) (b2 false false) = true ∧
      blumLabel example1PRG (b2 true false) (b2 false true) = false ∧
      blumLabel example1PRG (b2 true false) (b2 true false) = true ∧
      blumLabel example1PRG (b2 true false) (b2 true true) = true := by
  decide

/-- The learner of Theorem 6.8 in Example 1, trained on `{x_s^{11}, x_s^{10}}`. -/
def example1Hyp : Concept (Word (2 * (2 + 1))) :=
  blumLearner example1PRG (b2 true false)
    [padWord 6 [true, true, false, false, false, false],
      padWord 6 [true, false, false, true, false, false]]

/-- In Example 1, `c_s` is positive on `x_s^{00}` and `x_s^{10}` and negative on
`x_s^{01}`; trained on `{x_s^{11}, x_s^{10}}`, the learner of Theorem 6.8 picks
index `10` and outputs a hypothesis positive on `x_s^{10}`, `x_s^{11}` and
negative on `x_s^{00}`, `x_s^{01}`. -/
theorem example_1_learner :
    blumConcept example1PRG (b2 true false) (padWord 6 [false, false, true, true, true, false]) =
        true ∧
      blumConcept example1PRG (b2 true false) (padWord 6 [true, false, false, true, false, false]) =
        true ∧
      blumConcept example1PRG (b2 true false) (padWord 6 [false, true, true, true, false, false]) =
        false ∧
      wordIndex (blumPoint example1PRG (b2 true false) (b2 true false)) = b2 true false ∧
      example1Hyp (padWord 6 [true, false, false, true, false, false]) = true ∧
      example1Hyp (padWord 6 [true, true, false, false, false, false]) = true ∧
      example1Hyp (padWord 6 [false, false, true, true, true, false]) = false ∧
      example1Hyp (padWord 6 [false, true, true, true, false, false]) = false := by
  decide

/-! ## Total variation -/

theorem tvDist_self (p : PMF α) : tvDist p p = 0 := by
  simp [tvDist]

/-- Distinct point masses are at distance `1` (so `tvDist` carries the
factor `½`). -/
theorem tvDist_pure_of_ne [DecidableEq α] (a b : α) (hab : a ≠ b) :
    tvDist (PMF.pure a) (PMF.pure b) = 1 := by
  unfold tvDist
  rw [tsum_eq_sum (s := {a, b})]
  · rw [Finset.sum_pair hab]
    simp [PMF.pure_apply, hab, Ne.symm hab]
    norm_num
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    simp [PMF.pure_apply, hx.1, hx.2]

/-! ## Oracles for Theorem 6.12 -/

/-- The exact counter meets Definition 10 for every class and every `K`. -/
theorem exact_counter (C : Set (Concept α)) [Fintype α] (K : ℕ) :
    IsApproxCounterForIntersections C K (fun fs _ _ => PMF.pure (mass (interLang fs))) := by
  intro fs _ _ _ ε δ hε hδ
  unfold CountSpec probability
  have hm : 0 ≤ mass (interLang fs) := by unfold mass; positivity
  have hmem : mass (interLang fs) ∈
      {a | mass (interLang fs) / (1 + ε) ≤ a ∧ a ≤ (1 + ε) * mass (interLang fs)} := by
    refine ⟨div_le_self hm (by linarith), ?_⟩
    nlinarith
  rw [PMF.toOuterMeasure_pure_apply, if_pos hmem]
  simp
  linarith

/-- `U⁺_s` pushed to `Option` never fails. -/
theorem map_some_apply_some (p : PMF α) (x : α) : (p.map some) (some x) = p x := by
  rw [PMF.map_apply]
  rw [tsum_eq_single x]
  · simp
  · intro b hb
    simp [Ne.symm hb]

theorem map_some_apply_none (p : PMF α) : (p.map some) none = 0 := by
  rw [PMF.map_apply]
  simp

/-- The exact generator meets the specification of Definitions 4 and 11. -/
theorem genSpec_exact [Inhabited α] (s : Finset α) (hs : s.Nonempty) (δ : ℝ) (hδ : 0 ≤ δ) :
    GenSpec s ((uniformOn s).map some) δ := by
  refine ⟨uniformOn s, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp [uniformOn, hs, PMF.uniformOfFinset_apply_of_notMem hs hx]
  · intro x hx
    have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
    simp only [uniformOn, hs, dif_pos, PMF.uniformOfFinset_apply_of_mem hs hx]
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
    constructor
    · rw [div_div, one_div]
      apply inv_anti₀ hc
      nlinarith
    · rw [div_eq_mul_inv]
      nlinarith [inv_pos.mpr hc]
  · rw [map_some_apply_none]
    simp
    linarith
  · intro x
    rw [map_some_apply_some, map_some_apply_none]
    simp

/-- The exact generator meets Definition 11 for every class and every `K`. -/
theorem exact_generator [Fintype α] [Inhabited α] (C : Set (Concept α)) (K : ℕ) :
    IsApproxGeneratorForIntersections C K (fun fs _ => (uniformOn (interLang fs)).map some) := by
  intro fs _ _ _ hne δ hδ
  exact genSpec_exact _ hne δ hδ.le

/-- A constant oracle is an ERM oracle for a one-concept class. -/
theorem erm_singleton (f : Concept α) : IsERMOracle {f} (fun _ => f) := by
  intro S
  refine ⟨rfl, ?_⟩
  intro c hc
  rw [Set.mem_singleton_iff.mp hc]

/-- All hypotheses of Theorem 6.12 can be met at once: on `{−1,1}¹` with the
class `{x ↦ x₁}`, exact oracles, `ε = δ = 1/2` and `α̂ = α`. -/
theorem theorem_6_12_hypotheses_satisfiable :
    ∃ (C : Set (Concept (Word 1))) (O : DensifierOracles (Word 1)) (f : Concept (Word 1))
      (ε δ αhat : ℝ),
      IsERMOracle C O.erm ∧ IsApproxGeneratorForIntersections C 1 O.gen ∧
      IsApproxCounterForIntersections C 1 O.count ∧ f ∈ C ∧ (lang f).Nonempty ∧
      0 < ε ∧ ε < 1 ∧ 0 < δ ∧ δ < 1 ∧
      mass (lang f) ≤ αhat ∧ αhat ≤ (1 + ε) * mass (lang f) := by
  let f : Concept (Word 1) := fun x => x 0
  refine ⟨{f}, ⟨fun _ => f, fun fs _ => (uniformOn (interLang fs)).map some,
    fun fs _ _ => PMF.pure (mass (interLang fs))⟩, f, 1 / 2, 1 / 2, mass (lang f),
    erm_singleton f, exact_generator _ 1, exact_counter _ 1, rfl, ⟨fun _ => true, by simp [lang, f]⟩,
    by norm_num, by norm_num, by norm_num, by norm_num, le_rfl, ?_⟩
  have hm : 0 ≤ mass (lang f) := by unfold mass; positivity
  nlinarith

/-! ## Definition 1 on a one-point language -/

/-- The constant sampler. -/
def constSampler (x : α) : Sampler α := ⟨0, fun _ => x⟩

theorem constSampler_law (x : α) : (constSampler x).law = PMF.pure x := by
  unfold Sampler.law constSampler
  exact PMF.map_const _ _

theorem uniformOn_singleton [Inhabited α] (x : α) : uniformOn {x} = PMF.pure x := by
  ext y
  by_cases h : y = x
  · subst h; simp [uniformOn]
  · simp [uniformOn, h]

/-- Definition 1 is met by a class whose only language is a single point,
with the constant sampler and no samples. -/
theorem pacLearnsToSample_singleton [Fintype α] [Inhabited α] [DecidableEq α] (x : α) :
    PACLearnsToSample {fun y => decide (y = x)} (fun _ _ _ => PMF.pure (constSampler x))
      (fun _ _ => 0) := by
  intro ε δ hε _ hδ _ f hf _
  rw [Set.mem_singleton_iff.mp hf]
  have hl : lang (fun y : α => decide (y = x)) = {x} := by
    ext y; simp [lang]
  unfold successProb
  rw [hl, PMF.bind_const, uniformOn_singleton]
  have hmem : constSampler x ∈ {G : Sampler α | tvDist G.law (PMF.pure x) ≤ ε} := by
    show tvDist (constSampler x).law (PMF.pure x) ≤ ε
    rw [constSampler_law, tvDist_self]
    exact hε.le
  unfold probability
  rw [PMF.toOuterMeasure_pure_apply, if_pos hmem]
  simp
  linarith

/-! ## Appendix A, Section 6.5 and Definition 6 -/

theorem uniformOn_isBalanced [Inhabited α] (s : Finset α) (hs : s.Nonempty) :
    IsBalanced (uniformOn s) := ⟨s, hs, rfl⟩

/-- A toy unique signature scheme with one-bit keys, messages and signatures:
`pk(s) = s`, `Sign(m, s) = m ⊕ s`, `Vrfy(m, p, σ) = [σ = m ⊕ p]`. -/
def toyScheme : UniqueSignatureScheme 1 1 1 1 where
  pk s := s
  sign m s := fun i => xor (m i) (s i)
  vrfy m p σ := decide (σ = fun i => xor (m i) (p i))
  correct s m := by simp
  unique s m σ h := by simpa using h

/-- The SQ program's leaves use no queries. -/
theorem output_uses (h : Concept α) (τ : ℝ) : (SQProgram.output h).Uses 0 τ := trivial

/-- The empty sample has no mistakes, so `HasMistakeBound` holds with `M = 0`
for the predictor that always copies a fixed concept, on the class of that
concept. -/
theorem hasMistakeBound_copy (f : Concept α) :
    HasMistakeBound (fun _ x => f x) {f} 0 := by
  intro g hg xs hxs
  rw [Set.mem_singleton_iff.mp hg] at hxs
  suffices ∀ hist, LiRamanTewari.mistakesFrom (fun _ x => f x) hist xs = 0 by
    rw [this]
  induction xs with
  | nil => intro _; rfl
  | cons e t ih =>
    intro hist
    obtain ⟨x, b⟩ := e
    have he : f x = b := by
      have := hxs (x, b) (by simp)
      cases b <;> simp_all [posSet]
    simp only [LiRamanTewari.mistakesFrom, he, if_true, zero_add]
    exact ih (fun p hp => hxs p (by simp [hp])) _

end GenLimit.PACLearningToSample.Probes
