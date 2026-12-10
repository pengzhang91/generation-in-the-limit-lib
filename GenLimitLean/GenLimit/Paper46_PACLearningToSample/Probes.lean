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


/-! # Step-5 audit probes adopted into the library

The oracle hypotheses of Theorem 6.12 hold for every class, the count-first order succeeds where the printed order fails, Lean's `γ` against the printed one, Theorem 6.8 with a seed-free learner, and Theorem 6.20 item 2 as a true ERM statement. -/

section AuditProbes

/-! ## Audit probe 1: the oracle hypotheses of Theorem 6.12 can be met for every class -/

/-- Audit probe: every nonempty class over a finite domain has an ERM oracle. -/
theorem exists_erm {α : Type*} [Fintype α] [DecidableEq α] (C : Set (Concept α))
    (hC : C.Nonempty) : ∃ erm : List (α × Bool) → Concept α, IsERMOracle C erm := by
  classical
  have h : ∀ S : List (α × Bool), ∃ c ∈ C, ∀ c' ∈ C, empiricalError c S ≤ empiricalError c' S :=
    fun S => Set.exists_min_image C (fun c => empiricalError c S) (Set.toFinite C) hC
  choose erm hmem hmin using h
  exact ⟨erm, fun S => ⟨hmem S, hmin S⟩⟩

/-- Audit probe: for every class, target, `ε`, `δ` and `α̂` there is an oracle triple (an ERM oracle, exact
generation and exact counting) meeting Definitions 9–11, and `theorem_6_12` applies to it. -/
theorem theorem_6_12_every_class {n : ℕ} (hn : 1 ≤ n) (C : Set (Concept (Word n)))
    (f : Concept (Word n)) (hf : f ∈ C) (hne : (lang f).Nonempty)
    (ε δ αhat : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hα : mass (lang f) ≤ αhat) (hα' : αhat ≤ (1 + ε) * mass (lang f)) :
    ∃ O : DensifierOracles (Word n), IsERMOracle C O.erm ∧
      IsApproxGeneratorForIntersections C n O.gen ∧ IsApproxCounterForIntersections C n O.count ∧
      1 - δ ≤ probability (algorithm2 O default (uniformOn (lang f)) n C.ncard ε δ αhat)
        {hs | hs.length ≤ n + 1 ∧ 1 - ε ≤ probability (uniformOn (lang f)) ↑(interLang hs) ∧
          mass (interLang hs) ≤ mass (lang f) / alg2Gamma n C.ncard δ} := by
  obtain ⟨erm, herm⟩ := exists_erm C ⟨f, hf⟩
  let O : DensifierOracles (Word n) := ⟨erm, fun fs _ => (uniformOn (interLang fs)).map some,
    fun fs _ _ => PMF.pure (mass (interLang fs))⟩
  have hgen : IsApproxGeneratorForIntersections C n O.gen := exact_generator C n
  have hcount : IsApproxCounterForIntersections C n O.count := exact_counter C n
  exact ⟨O, herm, hgen, hcount,
    theorem_6_12 hn C O herm hgen hcount default f hf hne ε δ αhat hε hε1 hδ hδ1 hα hα'⟩

/-! ## Probe 2: the count-first order succeeds where the printed order fails -/

/-- Audit probe: on the instance where the printed order of Algorithm 2 fails with probability one, the
count-first `algorithm2` has breadth at least `1 - ε` with probability at least `1/2 = 1 - δ`. -/
theorem repaired_on_printed_counterexample :
    (1 / 2 : ℝ) ≤ probability (algorithm2 Proofs.pcOracles default
        (uniformOn (lang Proofs.pcTarget)) 1 Proofs.pcClass.ncard (99 / 100) (1 / 2) (1 / 2))
      {hs | 1 - 99 / 100 ≤ probability (uniformOn (lang Proofs.pcTarget)) ↑(interLang hs)} := by
  have hspec := Proofs.pc_oracles_spec
  have hgen : IsApproxGeneratorForIntersections Proofs.pcClass 1 Proofs.pcOracles.gen :=
    exact_generator _ 1
  have hcount : IsApproxCounterForIntersections Proofs.pcClass 1 Proofs.pcOracles.count :=
    exact_counter _ 1
  have hmain := theorem_6_12 le_rfl Proofs.pcClass Proofs.pcOracles hspec.1 hgen hcount default
    Proofs.pcTarget (Set.mem_insert _ _) Proofs.pc_target_ne (99 / 100) (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [Proofs.pc_mass])
    (by rw [Proofs.pc_mass]; norm_num)
  have hmono := probability_mono (algorithm2 Proofs.pcOracles default
      (uniformOn (lang Proofs.pcTarget)) 1 Proofs.pcClass.ncard (99 / 100) (1 / 2) (1 / 2))
    (E := {hs | hs.length ≤ 1 + 1 ∧
      1 - 99 / 100 ≤ probability (uniformOn (lang Proofs.pcTarget)) ↑(interLang hs) ∧
        mass (interLang hs) ≤ mass (lang Proofs.pcTarget) / alg2Gamma 1 Proofs.pcClass.ncard (1 / 2)})
    (F := {hs | 1 - 99 / 100 ≤ probability (uniformOn (lang Proofs.pcTarget)) ↑(interLang hs)})
    (fun hs h => h.2.1)
  linarith

/-- Audit probe: on the same instance the printed order fails with probability one. -/
theorem printed_on_counterexample_zero :
    probability (algorithm2Printed Proofs.pcOracles default
        (uniformOn (lang Proofs.pcTarget)) 1 Proofs.pcClass.ncard (99 / 100) (1 / 2) (1 / 2))
      {hs | 1 - 99 / 100 ≤ probability (uniformOn (lang Proofs.pcTarget)) ↑(interLang hs)} = 0 := by
  rw [← probability_inter_support]
  have he : {hs | 1 - 99 / 100 ≤ probability (uniformOn (lang Proofs.pcTarget)) ↑(interLang hs)} ∩
      (algorithm2Printed Proofs.pcOracles default (uniformOn (lang Proofs.pcTarget)) 1
        Proofs.pcClass.ncard (99 / 100) (1 / 2) (1 / 2)).support = ∅ := by
    ext hs
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hp hs'
    rw [Proofs.pc_output_empty hs hs'] at hp
    simp [probability] at hp
    norm_num at hp
  rw [he]
  simp [probability]

/-! ## Probe 3: the threshold γ against the printed value -/

/-- `2 < log 8`, used for the `γ` comparison. -/
theorem log_eight_gt_two : (2 : ℝ) < Real.log 8 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h := Real.exp_one_lt_d9
  have h0 := Real.exp_pos 1
  have he : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [he]
  nlinarith

/-- Audit probe: Lean's `γ` (with `⌈N⁻⌉`) lies between `4/5` times and `1` times the printed
`δ / (128 n log (8 n |C| / δ))` of Theorem 6.12. -/
theorem gamma_vs_printed (n c : ℕ) (hn : 1 ≤ n) (hc : 1 ≤ c) (δ : ℝ) (hδ : 0 < δ)
    (hδ1 : δ < 1) :
    alg2Gamma n c δ ≤ δ / (128 * n * Real.log (8 * n * c / δ)) ∧
      (4 / 5) * (δ / (128 * n * Real.log (8 * n * c / δ))) ≤ alg2Gamma n c δ := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have h8 : (8 : ℝ) ≤ 8 * n * c / δ := by
    rw [le_div_iff₀ hδ]; nlinarith
  have hL : 2 < Real.log (8 * n * c / δ) :=
    lt_of_lt_of_le log_eight_gt_two (Real.log_le_log (by norm_num) h8)
  have hN1 : 2 * Real.log (8 * n * c / δ) ≤ (alg2NMinus n c δ : ℝ) := by
    unfold alg2NMinus; exact Nat.le_ceil _
  have hN2 : (alg2NMinus n c δ : ℝ) < 2 * Real.log (8 * n * c / δ) + 1 := by
    unfold alg2NMinus; exact Nat.ceil_lt_add_one (by linarith)
  have hNpos : (0 : ℝ) < alg2NMinus n c δ := by linarith
  unfold alg2Gamma
  constructor
  · apply div_le_div_of_nonneg_left hδ.le (by positivity)
    nlinarith
  · have hr : (4 / 5 : ℝ) * (δ / (128 * n * Real.log (8 * n * c / δ))) =
        δ / (160 * n * Real.log (8 * n * c / δ)) := by
      field_simp; ring
    rw [hr]
    apply div_le_div_of_nonneg_left hδ.le (by positivity)
    nlinarith

/-! ## Probe 4: Theorem 6.8 with a learner that does not know the seed -/

section Blum

variable {k : ℕ}

/-- Audit probe: the learner of Theorem 6.8 written with the forward map of Lemma 6.4,
which depends on `G` only. -/
noncomputable def seedFreeLearner (fwd : Word (k * (k + 1)) → Bits k → Word (k * (k + 1)) × Bool)
    (S : List (Word (k * (k + 1)))) : Concept (Word (k * (k + 1))) :=
  match S.argmin (fun x => bitsVal (wordIndex x)) with
  | none => fun _ => false
  | some x => fun y =>
      if bitsVal (wordIndex y) < bitsVal (wordIndex x) then false
      else if bitsVal (wordIndex y) = bitsVal (wordIndex x) then decide (y = x) && true
      else (fwd x (wordIndex y)).2 && decide ((fwd x (wordIndex y)).1 = y)

/-- Audit probe: a single learner, built from `G` alone, agrees with `blumLearner G s` on every sample
from `lang (blumConcept G s)`, for every seed `s`. -/
theorem seed_free_learner (G : Bits k → Bits (2 * k)) :
    ∃ A : List (Word (k * (k + 1))) → Concept (Word (k * (k + 1))),
      ∀ (s : Bits k) (S : List (Word (k * (k + 1)))),
        (∀ x ∈ S, x ∈ lang (blumConcept G s)) → A S = blumLearner G s S := by
  obtain ⟨fwd, hfwd⟩ := lemma_6_4_core G
  refine ⟨seedFreeLearner fwd, ?_⟩
  intro s S hS
  unfold seedFreeLearner blumLearner
  cases h : S.argmin (fun x => bitsVal (wordIndex x)) with
  | none => rfl
  | some x =>
    have hx : x ∈ S := List.argmin_mem h
    have hxc := (Proofs.mem_lang_blumConcept G s x).mp (hS x hx)
    funext y
    dsimp only
    unfold blumHyp
    split_ifs with h1 h2
    · rfl
    · rfl
    · have hlt : bitsVal (wordIndex x) < bitsVal (wordIndex y) := by omega
      have hf := hfwd s (wordIndex x) (wordIndex y) hlt
      rw [hxc.1] at hf
      rw [hf]

/-- Audit probe: Theorem 6.8 in the form `∃ A ∀ s`: one learner that does not know the seed. -/
theorem theorem_6_8_seed_free (G : Bits k → Bits (2 * k)) :
    ∃ A : List (Word (k * (k + 1))) → Concept (Word (k * (k + 1))),
      ∀ s : Bits k, (lang (blumConcept G s)).Nonempty → ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∀ N : ℕ,
        (1 / ε) * Real.log (1 / δ) ≤ N →
        1 - δ ≤ probability (samples (uniformOn (lang (blumConcept G s))) N)
          {S | tvDist (uniformOn (lang (A S))) (uniformOn (lang (blumConcept G s))) ≤ ε} := by
  obtain ⟨A, hA⟩ := seed_free_learner G
  refine ⟨A, fun s hne ε δ hε hδ N hN => ?_⟩
  have h := theorem_6_8_core G s hne ε δ hε hδ N hN
  refine h.trans ?_
  rw [← probability_inter_support]
  apply probability_mono
  rintro S ⟨hS, hsupp⟩
  have hall : ∀ x ∈ S, x ∈ lang (blumConcept G s) := by
    intro x hx
    have := ((samples_support _ _ S).mp hsupp).2 x hx
    rwa [Proofs.support_uniformOn _ hne] at this
  show tvDist (uniformOn (lang (A S))) _ ≤ ε
  rw [hA s S hall]
  exact hS

end Blum

/-! ## Probe 6: Theorem 6.20 item 2 in ERM form -/

section Signature

variable {k ℓ d r : ℕ}

/-- Empirical error only depends on a concept's values at the sample points. -/
theorem empiricalError_congr {α : Type*} (c c' : Concept α) (S : List (α × Bool))
    (h : ∀ e ∈ S, c e.1 = c' e.1) : empiricalError c S = empiricalError c' S := by
  unfold empiricalError
  exact List.countP_congr fun e he => by rw [h e he]

/-- Audit probe: Theorem 6.20 item 2 in ERM form: a minimizer over the at most `2N + 1` candidates
minimizes the empirical error over all of `sigClass S`. -/
theorem erm_over_candidates (S : UniqueSignatureScheme k ℓ d r)
    (data : List (SigPoint k ℓ d r × Bool)) :
    ∃ cands : Finset (Bits k × Bits r), cands.card ≤ 2 * data.length + 1 ∧
      ∀ q ∈ cands, (∀ q' ∈ cands, empiricalError (sigConcept S q.1 q.2) data ≤
          empiricalError (sigConcept S q'.1 q'.2) data) →
        ∀ c ∈ sigClass S, empiricalError (sigConcept S q.1 q.2) data ≤ empiricalError c data := by
  obtain ⟨cands, hcard, hcov⟩ := theorem_6_20_erm_core S data
  refine ⟨cands, hcard, fun q hq hmin c hc => ?_⟩
  obtain ⟨⟨p, s⟩, rfl⟩ := hc
  obtain ⟨q', hq', hagree⟩ := hcov p s
  rw [empiricalError_congr _ _ data hagree]
  exact hmin q' hq'

end Signature

end AuditProbes

end GenLimit.PACLearningToSample.Probes
