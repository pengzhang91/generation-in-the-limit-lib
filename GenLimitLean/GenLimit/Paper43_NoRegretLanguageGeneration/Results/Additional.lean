import GenLimit.Paper43_NoRegretLanguageGeneration.Basic
import GenLimit.Paper43_NoRegretLanguageGeneration.CaroWei
import GenLimit.Paper43_NoRegretLanguageGeneration.Capacity
import GenLimit.Paper43_NoRegretLanguageGeneration.CapacityAgnostic
import GenLimit.Paper43_NoRegretLanguageGeneration.CapacityBounds
import GenLimit.Paper43_NoRegretLanguageGeneration.ClassicalDimensions
import GenLimit.Paper43_NoRegretLanguageGeneration.Cofinite
import GenLimit.Paper43_NoRegretLanguageGeneration.CommonAgnosticProfiles
import GenLimit.Paper43_NoRegretLanguageGeneration.ComparisonDiagram
import GenLimit.Paper43_NoRegretLanguageGeneration.Comparisons
import GenLimit.Paper43_NoRegretLanguageGeneration.Contamination
import GenLimit.Paper43_NoRegretLanguageGeneration.CountableGeneration
import GenLimit.Paper43_NoRegretLanguageGeneration.FiniteMinimax
import GenLimit.Paper43_NoRegretLanguageGeneration.Forcing
import GenLimit.Paper43_NoRegretLanguageGeneration.Littlestone
import GenLimit.Paper43_NoRegretLanguageGeneration.NamedProfiles
import GenLimit.Paper43_NoRegretLanguageGeneration.NearLinearProfile
import GenLimit.Paper43_NoRegretLanguageGeneration.NoRegretImplication
import GenLimit.Paper43_NoRegretLanguageGeneration.Representation
import GenLimit.Paper43_NoRegretLanguageGeneration.Rows
import GenLimit.Paper43_NoRegretLanguageGeneration.SharpnessComponent
import GenLimit.Paper43_NoRegretLanguageGeneration.SharpnessProduct
import GenLimit.Paper43_NoRegretLanguageGeneration.SharpnessProductForcing
import GenLimit.Paper43_NoRegretLanguageGeneration.Support
import GenLimit.Paper43_NoRegretLanguageGeneration.Transversal
import GenLimit.Paper43_NoRegretLanguageGeneration.Uniform
import GenLimit.Paper43_NoRegretLanguageGeneration.VCCounterexample

/-!
# No-Regret Language Generation: definitions, lemmas and other results

Jiaxun Li, Vinod Raman, and Ambuj Tewari (arXiv:2610.23641v1).

`Results/Overview.lean` states the fifteen main-text theorems. This module gives
GenLimit names to the rest of the paper's numbered items and to two prose claims.

* Each definition alias unfolds to the authors' definition in `PredictionToGeneration`.
* Each result restates one or more of the authors' theorems with the same hypotheses
  and conclusion, and its proof is those theorems. Where the paper joins several
  statements, we join the authors' statements with `∧`.
* Three conclusions are short derivations from the authors' theorems: the
  horizon-`T` generators of Lemma C.2 and the no-regret conclusions of
  Propositions 5.4 and F.1. Their docstrings name the theorems used.
* `theorem_5_1_countable` repeats the authors' proof of Theorem 5.1 and also records
  that each separating example type is countable.

Hypotheses are Bool-valued, histories are lists with the newest round first, and the
example type is arbitrary unless a construction fixes it.
-/

namespace GenLimit.NoRegretLanguageGeneration.Results

open PredictionToGeneration
open scoped ENNReal

universe u

variable {X : Type}

/-! ## Section 2: the generation game -/

/-- Assumption 1 (uniformly unbounded support). The authors' `UUS` uses finite
avoidance: every hypothesis has a positive example outside every finite list. -/
abbrev UniformlyUnboundedSupport (H : HypothesisClass X) : Prop := UUS H

/-- Assumption 1. Finite avoidance is equivalent to infinite support. -/
theorem uniformlyUnboundedSupport_iff_infinite_support (H : HypothesisClass X) :
    UUS H ↔ ∀ h, H h → Set.Infinite {x | h x = true} :=
  uus_iff_infinite_support H

/-- Definition 2.1. A trajectory is a list of (generated example, demonstration)
pairs, newest round first. -/
abbrev GameTrajectory (X : Type) : Type := Trajectory X

/-- Definition 2.1. The revealed demonstrations `D(τ)`. -/
abbrev revealedDemonstrations (τ : Trajectory X) : List X := demonstrations τ

/-- Definition 2.1. Legality: each generated example and each demonstration avoids
all earlier demonstrations. -/
abbrev LegalTrajectory (τ : Trajectory X) : Prop := Legal τ

/-- Definition 2.2. A deterministic anytime generator: its output avoids the given
history. -/
abbrev AnytimeGenerator (X : Type) : Type := Generator X

/-- Definition 2.2. A horizon-`T` generator, as a finite strategy tree whose moves
depend only on the revealed demonstrations. -/
abbrev HorizonGenerator (X : Type) (T : Nat) : Type := Strategy X T []

/-- Definition 2.2. The trajectory produced by a generator on a demonstration list. -/
abbrev generatedTrajectory (G : Generator X) (xs : List X) : Trajectory X := G.play xs

/-- Definition 2.3. Every demonstration of the trajectory is positive for `h`. -/
abbrev RealizableBy (h : Hypothesis X) (τ : Trajectory X) : Prop := Realizes h τ

/-- Definition 2.3. The realizable mistake count `M_T`. -/
abbrev realizableMistakeCount (h : Hypothesis X) (τ : Trajectory X) : Nat := mistakes h τ

/-- Definition 2.3. An infinite sequence of distinct demonstrations, all positive
for `h`. -/
abbrev InfiniteRealizablePlay (h : Hypothesis X) : Type := PositiveContinuation h []

/-- Definition 2.4. The number of demonstrations outside `supp(h)`. -/
abbrev invalidDemonstrationCount (h : Hypothesis X) (τ : Trajectory X) : Nat :=
  demonstrationLoss h τ

/-- Definition 2.4. The integer-valued regret `Reg_T`. -/
abbrev agnosticRegret (h : Hypothesis X) (τ : Trajectory X) : Int := regret h τ

/-- Definition 2.4. Regret equals the realizable mistake count when `h` realizes the
demonstrations. -/
theorem agnosticRegret_eq_realizableMistakeCount (h : Hypothesis X) (τ : Trajectory X)
    (hr : Realizes h τ) : regret h τ = (mistakes h τ : Int) :=
  regret_eq_mistakes h τ hr

/-- Definition 2.5. One generator makes at most `B` mistakes on every finite
realizable play. -/
abbrev MistakeBoundOnFinitePlays (G : Generator X) (H : HypothesisClass X) (B : Nat) :
    Prop :=
  UniformMistakeBound G H B

/-- Definition 2.5. One generator makes at most `B` mistakes on every prefix of every
infinite realizable play. -/
abbrev MistakeBoundOnInfinitePlays (G : Generator X) (H : HypothesisClass X) (B : Nat) :
    Prop :=
  InfiniteMistakeBound G H B

/-- Definition 2.5. Uniform mistake-bounded generation. -/
abbrev UniformlyMistakeBoundedGeneratable (H : HypothesisClass X) : Prop :=
  UniformMistakeBounded H

/-- Definition 2.6. Realizable no-regret generation, in arithmetic form. -/
abbrev RealizablyNoRegretGeneratable (H : HypothesisClass X) : Prop :=
  RealizableNoRegret H

/-- Definition 2.7. Agnostic no-regret generation, with a natural-valued sublinear
envelope. -/
abbrev AgnosticallyNoRegretGeneratable (H : HypothesisClass X) : Prop :=
  AgnosticNoRegret H

/-! ## Section 3: mistake-forcing trees -/

/-- Definition 3.1. A generator-complete trajectory tree of horizon `T` rooted at `τ`
whose leaves satisfy `bad`. -/
abbrev HorizonTreeForces (bad : Trajectory X → Prop) (T : Nat) (τ : Trajectory X) :
    Prop :=
  Forces bad T τ

/-- Definition 3.1. A well-founded generator-complete trajectory tree rooted at `τ`
whose leaves satisfy `bad`. -/
abbrev WellFoundedTreeForces (bad : Trajectory X → Prop) (τ : Trajectory X) : Prop :=
  WellFoundedForces bad τ

/-- Definition 3.2. The mistake pattern of `h` on `τ`: zero-based indices of the
invalid generated examples, newest round first. -/
noncomputable abbrev mistakePattern (h : Hypothesis X) (τ : Trajectory X) : Finset Nat :=
  mistakeIndices h τ

/-- Definition 3.3. An `m`-bad trajectory. -/
abbrev MBadTrajectory (H : HypothesisClass X) (m : Nat) (τ : Trajectory X) : Prop :=
  RealizableBad H m τ

/-- Definitions 3.2 and 3.3. A trajectory is `m`-bad iff some feasible mistake
pattern has at least `m` mistakes. -/
theorem mBadTrajectory_iff_feasible_pattern (H : HypothesisClass X) (m : Nat)
    (τ : Trajectory X) :
    RealizableBad H m τ ↔ ∃ h, ∃ I : Finset Nat,
      H h ∧ Realizes h τ ∧ I ⊆ mistakeIndices h τ ∧ I.card = m :=
  realizableBad_iff_index_pattern H m τ

/-- Definition 3.4. An `m`-mistake-forcing tree of horizon `T` rooted at `τ`. -/
abbrev MistakeForcingTree (H : HypothesisClass X) (m T : Nat) (τ : Trajectory X) : Prop :=
  Forces (RealizableBad H m) T τ

/-- Definition 3.4. A well-founded `m`-mistake-forcing tree rooted at `τ`. -/
abbrev WellFoundedMistakeForcingTree (H : HypothesisClass X) (m : Nat)
    (τ : Trajectory X) : Prop :=
  WellFoundedForces (RealizableBad H m) τ

/-- Definition 3.5. The horizon-`T` mistake-forcing dimension `MF_T(H)`. -/
noncomputable abbrev mistakeForcingDimension (H : HypothesisClass X) (T : Nat) : Nat :=
  MF H T

/-- Lemma A.1. Regularity of the realizable profile. -/
theorem lemma_A_1 (H : HypothesisClass X) (hu : UUS H) (hne : ∃ h, H h) (T : Nat) :
    MF H T ≤ MF H (T + 1) ∧ MF H (T + 1) ≤ MF H T + 1 :=
  ⟨mf_mono_succ H hu hne T, mf_succ_le H hu hne T⟩

/-- Corollary 3.7. Logarithmic, polynomial and near-linear realizable profiles. The
natural logarithm replaces the base-two logarithm. -/
theorem corollary_3_7 :
    (∀ b : ℝ, 0 < b → CommonProfiles.HasRealizableProfile (CommonProfiles.logPower b)) ∧
    (∀ a : ℝ, 0 < a → a < 1 →
      CommonProfiles.HasRealizableProfile (fun t : Nat => (t : ℝ) ^ a)) ∧
    (∀ a b : ℝ, 0 < a → a < 1 → 0 < b →
      CommonProfiles.HasRealizableProfile (CommonProfiles.powerLog a b)) ∧
    (∀ b : ℝ, 0 < b → CommonProfiles.HasRealizableProfile (CommonProfiles.nearLinear b)) :=
  ⟨CommonProfiles.logarithmic_profile,
   CommonProfiles.power_profile,
   CommonProfiles.powerLog_profile,
   CommonProfiles.nearLinear_profile⟩

/-! ## Section 4: signed forcing -/

/-- Definition 4.1. The signed mistake pattern of `h` on `τ`: the invalid generated
examples and the invalid demonstrations, as zero-based indices. -/
noncomputable abbrev signedMistakePattern (h : Hypothesis X) (τ : Trajectory X) :
    Finset Nat × Finset Nat :=
  (mistakeIndices h τ, demonstrationIndices h τ)

/-- Definition 4.1. The regret is the signed score `|I| - |J|` of the signed pattern. -/
theorem agnosticRegret_eq_signed_score (h : Hypothesis X) (τ : Trajectory X) :
    regret h τ = ((mistakeIndices h τ).card : Int) - ((demonstrationIndices h τ).card : Int) :=
  regret_eq_index_score h τ

/-- Definition 4.2. An `m`-signed-bad trajectory, with an integer threshold `m`. -/
abbrev SignedBadTrajectory (H : HypothesisClass X) (m : Int) (τ : Trajectory X) : Prop :=
  SignedBad H m τ

/-- Definition 4.2. A trajectory is `m`-signed-bad iff some feasible signed pattern
has signed score at least `m`. -/
theorem signedBadTrajectory_iff_signed_pattern (H : HypothesisClass X) (m : Int)
    (τ : Trajectory X) :
    SignedBad H m τ ↔ ∃ h, ∃ I J : Finset Nat,
      H h ∧ I = mistakeIndices h τ ∧ J = demonstrationIndices h τ ∧
        m ≤ (I.card : Int) - (J.card : Int) :=
  signedBad_iff_index_pattern H m τ

/-- Definition 4.3. An `m`-signed-mistake-forcing tree of horizon `T` rooted at the
empty trajectory. -/
abbrev SignedMistakeForcingTree (H : HypothesisClass X) (T : Nat) (m : Int) : Prop :=
  SMFForces H T m

/-- Definition 4.3. The signed mistake-forcing dimension `SMF_T(H)`. -/
noncomputable abbrev signedMistakeForcingDimension (H : HypothesisClass X) (T : Nat) :
    Nat :=
  SMF H T

/-- Lemma B.1. Regularity of the agnostic profile. Nonnegativity holds because `SMF`
is natural-valued. -/
theorem lemma_B_1 (H : HypothesisClass X) (hu : UUS H) (hne : ∃ h, H h) (T : Nat) :
    SMF H T ≤ SMF H (T + 1) ∧ SMF H (T + 1) ≤ SMF H T + 1 :=
  ⟨smf_mono_succ H hu hne T, smf_succ_le H hu hne T⟩

/-- Proposition 4.3. Realizable forcing is dominated by signed forcing. -/
theorem proposition_4_3 (H : HypothesisClass X) (hu : UUS H) (hne : ∃ h, H h) (T : Nat) :
    MF H T ≤ SMF H T :=
  mf_le_smf H hu hne T

/-- Prose claim after Definition 2.7. Agnostic no-regret generation implies realizable
no-regret generation, with the same generator. -/
theorem agnostic_no_regret_implies_realizable_no_regret (H : HypothesisClass X)
    (ha : AgnosticNoRegret H) : RealizableNoRegret H :=
  agnostic_no_regret_implies_realizable H ha

open Classical in
/-- Lemma B.2. The Caro-Wei bound and sparse vertex covers. -/
theorem lemma_B_2 {α : Type u} [Fintype α] (G : SimpleGraph α) :
    (∃ I : Finset α, G.IsIndepSet (I : Set α) ∧
      (Fintype.card α : ℚ)^2 /
        (2 * (G.edgeFinset.card : ℚ) + Fintype.card α) ≤ (I.card : ℚ)) ∧
    (G.edgeFinset.card ≤ Fintype.card α →
      ∃ C : Finset α, (∀ a b, G.Adj a b → a ∈ C ∨ b ∈ C) ∧
        3 * C.card ≤ 2 * Fintype.card α) :=
  ⟨CaroWei.caro_wei G, CaroWei.sparse_vertex_cover G⟩

/-- Corollary 4.6. Logarithmic, polynomial and near-linear agnostic profiles. The
natural logarithm replaces the base-two logarithm. -/
theorem corollary_4_6 :
    (∀ b : ℝ, 0 < b → CommonProfiles.HasAgnosticProfile (CommonProfiles.logPower b)) ∧
    (∀ a : ℝ, 0 < a → a < 1 →
      CommonProfiles.HasAgnosticProfile (fun t : Nat => (t : ℝ) ^ a)) ∧
    (∀ a b : ℝ, 0 < a → a < 1 → 0 < b →
      CommonProfiles.HasAgnosticProfile (CommonProfiles.powerLog a b)) ∧
    (∀ b : ℝ, 0 < b → CommonProfiles.HasAgnosticProfile (CommonProfiles.nearLinear b)) :=
  ⟨CommonProfiles.agnostic_logarithmic_profile,
   CommonProfiles.agnostic_power_profile,
   CommonProfiles.agnostic_powerLog_profile,
   CommonProfiles.agnostic_nearLinear_profile⟩

/-! ## Section 5 and Appendix C: comparisons -/

/-- Definition C.1. Uniform generation, with the cutoff checked on finite realizable
prefixes. -/
abbrev UniformlyGeneratable (H : HypothesisClass X) : Prop := UniformGeneration H

/-- Definition C.2. Non-uniform generation. -/
abbrev NonuniformlyGeneratable (H : HypothesisClass X) : Prop := NonuniformGeneration H

/-- Definitions C.1 and C.2. Under UUS, a cutoff on finite realizable prefixes is a
cutoff on every infinite realizable play. -/
theorem lastMistakeBound_iff_infinite_plays (H : HypothesisClass X) (hu : UUS H)
    (G : Generator X) (h : Hypothesis X) (hh : H h) (B : Nat) :
    LastMistakeBound G h B ↔
      ∀ C : PositiveContinuation h [], ∀ n, B ≤ n → h (G.output (C.history n)) = true :=
  lastMistakeBound_iff_infinite H hu G h hh B

/-- Definition C.3. Generation in the limit, along enumerations of the support. -/
abbrev GeneratableInTheLimit (H : HypothesisClass X) : Prop := GenerationInLimit H

/-- Definition C.4. Zero-rate generation in the limit. -/
abbrev ZeroRateGeneratable (H : HypothesisClass X) : Prop := ZeroRateGeneration H

private theorem countable_counterexample_of_no_path (a b : GenerationCriterion)
    (hn : ¬ a.Reaches b) :
    ∃ X : Type, Countable X ∧ ∃ H : HypothesisClass X,
      UUS H ∧ (∃ h, H h) ∧ a.Holds H ∧ ¬ b.Holds H := by
  have hc := cofinite_comparison_witness
  have hcof : ∃ h, Cofinite.H h := ⟨Cofinite.hypothesis [], [], rfl⟩
  have hr := Rows.row_comparison_witness
  have hrn : ∃ h, Rows.H h := ⟨Rows.hypothesis Set.univ (fun _ => 0),
    Set.univ, ⟨0, Set.mem_univ 0⟩, (fun _ => 0), rfl⟩
  have hru : ¬ UniformGeneration Rows.H := fun hu => hr.2.1 (uniform_implies_nonuniform Rows.H hu)
  have hrz := no_regret_implies_zero_rate Rows.H hr.2.2.1
  have ht := Transversal.transversal_comparison_witness
  have htu : ¬ UniformGeneration Transversal.H := fun hu => ht.2.2
    (mistake_bounded_implies_limit Transversal.H (uniform_implies_mistake_bounded Transversal.H hu))
  have htm : ¬ UniformMistakeBounded Transversal.H := fun hm => ht.2.2
    (mistake_bounded_implies_limit Transversal.H hm)
  have htn : ¬ NonuniformGeneration Transversal.H := fun hnu => ht.2.2
    (nonuniform_implies_limit Transversal.H hnu)
  cases a <;> cases b <;> simp only [GenerationCriterion.Reaches] at hn
  all_goals first
    | solve | exact False.elim (hn trivial)
    | solve
      | refine ⟨Nat, inferInstance, Cofinite.H, Cofinite.uus, hcof, ?_, ?_⟩ <;>
          simp only [GenerationCriterion.Holds] <;> tauto
    | solve
      | refine ⟨Nat × Nat, inferInstance, Rows.H, Rows.uus, hrn, ?_, ?_⟩ <;>
          simp only [GenerationCriterion.Holds] <;> tauto
    | solve
      | refine ⟨Transversal.X, inferInstance, Transversal.H, Transversal.uus,
          Transversal.nonempty_class, ?_, ?_⟩ <;>
          simp only [GenerationCriterion.Holds] <;> tauto

/-- Theorem 5.1 with countable separating example types.

This repeats `theorem_5_1` and adds `Countable X` to both separation clauses. The
proof is the authors' proof of `criterion_counterexample_of_no_path`, with the same
witnesses: the cofinite class on `Nat`, the row class on `Nat × Nat`, and the
transversal class on `(n : Nat) × Fin (n + 2)`. -/
theorem theorem_5_1_countable (a b : GenerationCriterion) :
    ((∀ (X : Type) (H : HypothesisClass X), UUS H → (∃ h, H h) → a.Holds H → b.Holds H) ↔
      a.Reaches b) ∧
    (¬ a.Reaches b →
      ∃ X : Type, Countable X ∧ ∃ H : HypothesisClass X,
        UUS H ∧ (∃ h, H h) ∧ a.Holds H ∧ ¬ b.Holds H) ∧
    (a.Reaches b → a ≠ b →
      ∃ X : Type, Countable X ∧ ∃ H : HypothesisClass X,
        UUS H ∧ (∃ h, H h) ∧ b.Holds H ∧ ¬ a.Holds H) := by
  refine ⟨comparison_diagram_complete a b, countable_counterexample_of_no_path a b, ?_⟩
  intro hr hne
  apply countable_counterexample_of_no_path b a
  cases a <;> cases b <;> simp_all [GenerationCriterion.Reaches]

/-- Lemma C.1. The row class has a generator with at most two mistakes on every
realizable play but is not non-uniformly generatable. Nonemptiness uses the authors'
witness from `criterion_counterexample_of_no_path`. -/
theorem lemma_C_1 :
    (∃ h, Rows.H h) ∧ UUS Rows.H ∧ UniformMistakeBound Rows.generator Rows.H 2 ∧
      ¬ NonuniformGeneration Rows.H :=
  ⟨⟨Rows.hypothesis Set.univ (fun _ => 0), Set.univ, ⟨0, Set.mem_univ 0⟩, (fun _ => 0), rfl⟩,
   Rows.uus, Rows.uniform_two_mistakes, Rows.not_nonuniform⟩

/-- Lemma C.2. The transversal class is realizably no-regret generatable but not
generatable in the limit. The horizon-`T` generators combine `mf_generator_attained`
with `Transversal.mf_le_one`. -/
theorem lemma_C_2 :
    (∃ h, Transversal.H h) ∧ UUS Transversal.H ∧
    (∀ T : Nat, MF Transversal.H T ≤ 1) ∧
    (∀ T : Nat, ∃ G : Generator Transversal.X, ∀ xs, xs.Nodup → xs.length = T →
      ∀ h, Transversal.H h → Realizes h (G.play xs) → mistakes h (G.play xs) ≤ 1) ∧
    RealizableNoRegret Transversal.H ∧ ¬ GenerationInLimit Transversal.H := by
  refine ⟨Transversal.nonempty_class, Transversal.uus, Transversal.mf_le_one, fun T => ?_,
    Transversal.no_regret, Transversal.not_limit⟩
  obtain ⟨G, hG⟩ := mf_generator_attained Transversal.H Transversal.uus
    Transversal.nonempty_class T
  exact ⟨G, fun xs hn hl h hh hr => (hG xs hn hl h hh hr).trans (Transversal.mf_le_one T)⟩

/-- Proposition 5.2. Regret bounds transfer to contaminated demonstrations. Both
parts hold for arbitrary trajectories, not only for plays of one generator. -/
theorem proposition_5_2 :
    (∀ (h : Hypothesis X) (τ : Trajectory X) (r : ℝ), (regret h τ : ℝ) ≤ r →
      (mistakes h τ : ℝ) ≤ r + (demonstrationLoss h τ : ℝ)) ∧
    (∀ (h : Hypothesis X) (τ : Nat → Trajectory X) (r : Nat → ℝ),
      (∀ᶠ t in Filter.atTop, (regret h (τ t) : ℝ) ≤ r t) →
      r =o[Filter.atTop] (fun t : Nat => (t : ℝ)) →
      (fun t => (demonstrationLoss h (τ t) : ℝ)) =o[Filter.atTop] (fun t : Nat => (t : ℝ)) →
      (fun t => (mistakes h (τ t) : ℝ)) =o[Filter.atTop] (fun t : Nat => (t : ℝ))) :=
  ⟨contamination_transfer_real, contamination_transfer_littleO⟩

/-- Prose claim in Section 5.3, cited from earlier work. Every countable nonempty UUS
class is non-uniformly generatable. -/
theorem countable_uus_nonuniformly_generatable (H : HypothesisClass X)
    [Countable {h // H h}] (hu : UUS H) (hne : ∃ h, H h) : NonuniformGeneration H :=
  countable_uus_nonuniform H hu hne

/-- Proposition 5.4. The cofinite class is countable, UUS and non-uniformly
generatable, but `MF_T = SMF_T = T`. The agnostic conclusion combines
`cofinite_nonuniform_not_no_regret` with `agnostic_no_regret_implies_realizable`. -/
theorem proposition_5_4 :
    (∃ code : {h : Hypothesis Nat // Cofinite.H h} → Nat, ∀ a b, code a = code b → a = b) ∧
    UUS Cofinite.H ∧
    (∀ T : Nat, MF Cofinite.H T = T ∧ SMF Cofinite.H T = T) ∧
    (NonuniformGeneration Cofinite.H ∧ ¬ RealizableNoRegret Cofinite.H) ∧
    ¬ AgnosticNoRegret Cofinite.H :=
  ⟨Cofinite.countable_class, Cofinite.uus, Cofinite.dimensions_eq_horizon,
   cofinite_nonuniform_not_no_regret,
   fun ha => cofinite_nonuniform_not_no_regret.2
     (agnostic_no_regret_implies_realizable Cofinite.H ha)⟩

/-! ## Section 6 and Appendices D to F: Littlestone dimension -/

/-- Definition 6.1. `H` shatters a binary instance tree of depth `d`. -/
abbrev ShattersTreeOfDepth (H : HypothesisClass X) (d : Nat) : Prop := Shatters H d

/-- Definition 6.1. `Ldim(H) ≤ d`: no tree of depth `d + 1` is shattered. -/
abbrev LittlestoneDimensionAtMost (H : HypothesisClass X) (d : Nat) : Prop := LdimLE H d

/-- Lemma D.1. Sequential Sauer-Shelah bound for the unit-weight capacity. -/
theorem lemma_D_1 (H : HypothesisClass X) (d : Nat) (hd : LdimLE H d) (n : Nat) :
    capacity H (fun _ => 1) n ≤
      ((∑ i ∈ Finset.range (min d n + 1), n.choose i : Nat) : ℝ≥0∞) :=
  capacity_sauer_binomial H d hd n

/-- Lemma D.2. Realizable capacity update. The paper's depth `n ≥ 2` is written as
`n + 2`. -/
theorem lemma_D_2 (H : HypothesisClass X) (w : Hypothesis X → ℝ≥0∞) :
    ((Set.range w).Finite → ∀ (n : Nat) (D : Set X), D.Nonempty →
      ∃ z ∈ D, ∀ x ∈ D, capacity (restrict H x true) w n ≤ capacity (restrict H z true) w n) ∧
    (∀ (n : Nat) (z x : X),
      capacity (restrict H x true) w (n + 1) ≤ capacity (restrict H z true) w (n + 1) →
      capacity (restrict H x true) (fun h => if h z then w h else 2 * w h) n ≤
        capacity H w (n + 2)) :=
  ⟨fun hw n D hD => capacity_maximizer H w hw n D hD,
   fun n z x hmax => capacity_realizable_update H w n z x hmax⟩

/-- Lemma D.3. Agnostic capacity update. `signedFactor η (h z) (h x)` is
`1 + η (h(x) - h(z))`. -/
theorem lemma_D_3 (H : HypothesisClass X) (w : Hypothesis X → ℝ≥0∞)
    (n : Nat) (z x : X) (η : ℝ≥0∞) (hη : η ≤ 1)
    (hmax : capacity (restrict H x true) w (n + 1) ≤ capacity (restrict H z true) w (n + 1)) :
    capacity H (fun h => signedFactor η (h z) (h x) * w h) n ≤ capacity H w (n + 2) :=
  capacity_agnostic_update H w n z x η hη hmax

/-- Lemma E.1. A finite UUS class of Littlestone dimension one that forces `m`
mistakes by horizon `2^m - 1`. -/
theorem lemma_E_1 (m : Nat) :
    MFForces (SharpnessComponent.H (2^m)) (2^m - 1) m ∧
    (1 ≤ m →
      Finite {h // SharpnessComponent.H (2^m) h} ∧ UUS (SharpnessComponent.H (2^m)) ∧
        LdimLE (SharpnessComponent.H (2^m)) 1 ∧ Shatters (SharpnessComponent.H (2^m)) 1 ∧
        m ≤ MF (SharpnessComponent.H (2^m)) (2^m - 1)) :=
  ⟨SharpnessComponent.component_forces m, SharpnessComponent.single_component m⟩

/-- Lemma E.2. Product classes of Littlestone dimension `q` that force `q m` mistakes
by horizon `2 q (2^m - 1)`. The paper's class `B_{q,m}` is `SharpnessProduct.H q (2^m)`. -/
theorem lemma_E_2 :
    (∀ q K : Nat, Finite {h // SharpnessProduct.H q K h} ∧ UUS (SharpnessProduct.H q K) ∧
      (2 ≤ K → LdimLE (SharpnessProduct.H q K) q ∧ Shatters (SharpnessProduct.H q K) q)) ∧
    (∀ q m : Nat, 1 ≤ q → 1 ≤ m →
      MFForces (SharpnessProduct.H q (2^m)) (2 * q * (2^m - 1)) (q * m) ∧
      q * m ≤ MF (SharpnessProduct.H q (2^m)) (2 * q * (2^m - 1))) :=
  ⟨fun q K => ⟨SharpnessProduct.finite_class q K, SharpnessProduct.uus q K,
     SharpnessProduct.exact_dimension q K⟩,
   fun q m hq hm => ⟨SharpnessProduct.product_forces q m hq hm,
     SharpnessProduct.product_lower q m hq hm⟩⟩

/-- Proposition F.1. A countable UUS class of VC dimension one with `MF_T = SMF_T = T`.
The no-regret conclusions combine `VCCounterexample.dimensions_eq_horizon` with
`realizable_no_regret_iff_sublinear` and `agnostic_no_regret_implies_realizable`, as
the authors do for the cofinite class in `cofinite_nonuniform_not_no_regret`. -/
theorem proposition_F_1 :
    VCDimension VCCounterexample.H = 1 ∧ VCCounterexample.VCOne VCCounterexample.H ∧
    (∃ code : {h : Hypothesis VCCounterexample.String // VCCounterexample.H h} → Nat,
      ∀ a b, code a = code b → a = b) ∧
    UUS VCCounterexample.H ∧
    (∀ T : Nat, MF VCCounterexample.H T = T ∧ SMF VCCounterexample.H T = T) ∧
    (∀ (T : Nat) (G : Generator VCCounterexample.String),
      ∃ xs h, xs.length = T ∧ VCCounterexample.H h ∧ Legal (G.play xs) ∧
        Realizes h (G.play xs) ∧ mistakes h (G.play xs) = T ∧
        regret h (G.play xs) = (T : Int)) ∧
    ¬ RealizableNoRegret VCCounterexample.H ∧ ¬ AgnosticNoRegret VCCounterexample.H := by
  have hnr : ¬ RealizableNoRegret VCCounterexample.H := by
    intro hnr
    have hs := (realizable_no_regret_iff_sublinear VCCounterexample.H VCCounterexample.uus
      ⟨VCCounterexample.path [], [], rfl⟩).mp hnr
    obtain ⟨N, hN⟩ := hs 2
    have hb := hN (N + 1) (by omega)
    rw [(VCCounterexample.dimensions_eq_horizon (N + 1)).1] at hb
    omega
  exact ⟨VCCounterexample.vc_dimension_eq_one, VCCounterexample.vc_one,
    VCCounterexample.countable_class, VCCounterexample.uus,
    VCCounterexample.dimensions_eq_horizon, VCCounterexample.every_generator_linear, hnr,
    fun ha => hnr (agnostic_no_regret_implies_realizable VCCounterexample.H ha)⟩

end GenLimit.NoRegretLanguageGeneration.Results
