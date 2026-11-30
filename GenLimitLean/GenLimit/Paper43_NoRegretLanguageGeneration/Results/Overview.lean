import GenLimit.Paper43_NoRegretLanguageGeneration.AnytimeAgnostic
import GenLimit.Paper43_NoRegretLanguageGeneration.AnytimeAgnosticReal
import GenLimit.Paper43_NoRegretLanguageGeneration.AnytimeRealizable
import GenLimit.Paper43_NoRegretLanguageGeneration.ArbitraryAgnosticProfiles
import GenLimit.Paper43_NoRegretLanguageGeneration.ArbitraryProfiles
import GenLimit.Paper43_NoRegretLanguageGeneration.ArbitraryProfilesReserve
import GenLimit.Paper43_NoRegretLanguageGeneration.AsymptoticBridge
import GenLimit.Paper43_NoRegretLanguageGeneration.Basic
import GenLimit.Paper43_NoRegretLanguageGeneration.BinomialEstimate
import GenLimit.Paper43_NoRegretLanguageGeneration.BlockReserve
import GenLimit.Paper43_NoRegretLanguageGeneration.Blocks
import GenLimit.Paper43_NoRegretLanguageGeneration.Capacity
import GenLimit.Paper43_NoRegretLanguageGeneration.CapacityAgnostic
import GenLimit.Paper43_NoRegretLanguageGeneration.CapacityBounds
import GenLimit.Paper43_NoRegretLanguageGeneration.CapacityTrees
import GenLimit.Paper43_NoRegretLanguageGeneration.CaroWei
import GenLimit.Paper43_NoRegretLanguageGeneration.ClassicalDimensions
import GenLimit.Paper43_NoRegretLanguageGeneration.Cofinite
import GenLimit.Paper43_NoRegretLanguageGeneration.CommonAgnosticProfiles
import GenLimit.Paper43_NoRegretLanguageGeneration.CommonAnytimeProfiles
import GenLimit.Paper43_NoRegretLanguageGeneration.CommonProfiles
import GenLimit.Paper43_NoRegretLanguageGeneration.CompactnessGap
import GenLimit.Paper43_NoRegretLanguageGeneration.ComparisonDiagram
import GenLimit.Paper43_NoRegretLanguageGeneration.Comparisons
import GenLimit.Paper43_NoRegretLanguageGeneration.Contamination
import GenLimit.Paper43_NoRegretLanguageGeneration.CountableGeneration
import GenLimit.Paper43_NoRegretLanguageGeneration.EpochScheduling
import GenLimit.Paper43_NoRegretLanguageGeneration.Examples
import GenLimit.Paper43_NoRegretLanguageGeneration.FiniteClass
import GenLimit.Paper43_NoRegretLanguageGeneration.FiniteMinimax
import GenLimit.Paper43_NoRegretLanguageGeneration.Forcing
import GenLimit.Paper43_NoRegretLanguageGeneration.ForcingEmbedding
import GenLimit.Paper43_NoRegretLanguageGeneration.IndependentFunction
import GenLimit.Paper43_NoRegretLanguageGeneration.Littlestone
import GenLimit.Paper43_NoRegretLanguageGeneration.LogEstimate
import GenLimit.Paper43_NoRegretLanguageGeneration.ManuscriptBounds
import GenLimit.Paper43_NoRegretLanguageGeneration.MarkedForcing
import GenLimit.Paper43_NoRegretLanguageGeneration.MarkedUnion
import GenLimit.Paper43_NoRegretLanguageGeneration.NamedProfiles
import GenLimit.Paper43_NoRegretLanguageGeneration.NearLinearProfile
import GenLimit.Paper43_NoRegretLanguageGeneration.Nonrepeat
import GenLimit.Paper43_NoRegretLanguageGeneration.NoRegretImplication
import GenLimit.Paper43_NoRegretLanguageGeneration.PairedLowerBound
import GenLimit.Paper43_NoRegretLanguageGeneration.PairedPoints
import GenLimit.Paper43_NoRegretLanguageGeneration.Plays
import GenLimit.Paper43_NoRegretLanguageGeneration.PredictionAgnostic
import GenLimit.Paper43_NoRegretLanguageGeneration.PredictionAgnosticPotential
import GenLimit.Paper43_NoRegretLanguageGeneration.PredictionAnytime
import GenLimit.Paper43_NoRegretLanguageGeneration.PredictionNoRegret
import GenLimit.Paper43_NoRegretLanguageGeneration.PredictionRates
import GenLimit.Paper43_NoRegretLanguageGeneration.PredictionRealizable
import GenLimit.Paper43_NoRegretLanguageGeneration.Representation
import GenLimit.Paper43_NoRegretLanguageGeneration.Rows
import GenLimit.Paper43_NoRegretLanguageGeneration.SauerBinomial
import GenLimit.Paper43_NoRegretLanguageGeneration.SharpnessComponent
import GenLimit.Paper43_NoRegretLanguageGeneration.SharpnessParameters
import GenLimit.Paper43_NoRegretLanguageGeneration.SharpnessProduct
import GenLimit.Paper43_NoRegretLanguageGeneration.SharpnessProductForcing
import GenLimit.Paper43_NoRegretLanguageGeneration.SharpnessUnion
import GenLimit.Paper43_NoRegretLanguageGeneration.SparseGraph
import GenLimit.Paper43_NoRegretLanguageGeneration.Sublinear
import GenLimit.Paper43_NoRegretLanguageGeneration.Support
import GenLimit.Paper43_NoRegretLanguageGeneration.Transversal
import GenLimit.Paper43_NoRegretLanguageGeneration.Uniform
import GenLimit.Paper43_NoRegretLanguageGeneration.VCCounterexample

/-!
# No-Regret Language Generation

Jiaxun Li, Vinod Raman, and Ambuj Tewari (arXiv:2610.23641v1).

The fifteen theorems below follow the numbering of the main text. The manuscript labels
refer to the table in `PaperMaps/Paper43_NoRegretLanguageGeneration.md`. Where the authors give
several Lean statements for one paper theorem, we factor out their common parameters
and join their conclusions with `∧`. Each part keeps the assumptions, quantifiers and
conclusion of its original theorem in `PredictionToGeneration`.

`MF` and `SMF` are the realizable and signed finite-horizon forcing dimensions.
-/

namespace GenLimit.NoRegretLanguageGeneration.Results

open PredictionToGeneration

variable {X : Type}

/-- Theorem 3.1. Finite-horizon realizable minimax.

PaperMap label `thm:mf-finite-characterization`.
FiniteMinimax states the forcing threshold, attainment, and adversarial lower bound separately.
The paper assumes a positive horizon. The Lean statements also apply at zero.
`strategy_iff_generator` relates finite strategies to history generators. -/
theorem theorem_3_1 (H : HypothesisClass X) (hu : UUS H) (hne : ∃ h, H h) (T : Nat) :
    (MFForces H T (MF H T) ∧ ∀ m, MFForces H T m → m ≤ MF H T) ∧
    (∃ G : Generator X, ∀ xs, xs.Nodup → xs.length = T →
      ∀ h, H h → Realizes h (G.play xs) → mistakes h (G.play xs) ≤ MF H T) ∧
    (∀ (G : Generator X),
      ∃ xs h, xs.Nodup ∧ xs.length = T ∧ H h ∧ Realizes h (G.play xs) ∧
        MF H T ≤ mistakes h (G.play xs)) :=
  ⟨mf_spec H hu hne T,
   mf_generator_attained H hu hne T,
   mf_generator_lower_bound H hu hne T⟩

/-- Theorem 3.2. Uniform realizable mistake bounds.

PaperMap label `thm:mf-infinite-characterization`.
Uniform gives the threshold characterization on finite prefixes, its equivalence with the
infinite-play bound for a fixed generator, and an infinite lower witness. -/
theorem theorem_3_2 (H : HypothesisClass X) (hu : UUS H) :
    ((∃ h, H h) → ∀ (B : Nat),
      (¬ WellFoundedForces (RealizableBad H (B + 1)) []) ↔
        ∃ G : Generator X, UniformMistakeBound G H B) ∧
    (∀ (G : Generator X) (B : Nat), UniformMistakeBound G H B ↔ InfiniteMistakeBound G H B) ∧
    (∀ (m : Nat), WellFoundedForces (RealizableBad H m) [] → ∀ (G : Generator X),
      ∃ h, H h ∧ ∃ D : PositiveContinuation h [], ∃ T,
        ∀ n, m ≤ mistakes h (G.play (D.history (T + n)))) :=
  ⟨realizable_uniform_characterization H hu,
   uniform_iff_infinite H hu,
   wellFounded_infinite_lower_bound H hu⟩

/-- Theorem 3.3 (Characterization of realizable no-regret generation).

PaperMap label `thm:horizon-anytime-main`. -/
theorem theorem_3_3 (H : HypothesisClass X) (hu : UUS H) (hne : ∃ h, H h) :
    (RealizableNoRegret H ↔
      (fun t : Nat => (MF H t : ℝ)) =o[Filter.atTop] (fun t : Nat => (t : ℝ))) ∧
    (∀ (b : Nat → ℝ), Monotone b → (∀ c : ℝ, ∃ t, c < b t) → (∀ t, 1 ≤ t → 1 ≤ b t) →
      (∀ t, 1 ≤ t → (MF H t : ℝ) ≤ b t) →
      ∃ G : Generator X, ∀ xs, xs.Nodup → 1 ≤ xs.length →
        ∀ h, H h → Realizes h (G.play xs) →
          (mistakes h (G.play xs) : ℝ) ≤ 4 * b xs.length) :=
  ⟨realizable_no_regret_iff_isLittleO H hu hne,
   horizon_to_anytime_real H hu hne⟩

section
open Blocks

/-- Theorem 3.4. Finite-horizon versus uniform mistake bounds.

PaperMap label `thm:compactness-gap`.
CompactnessGap separates positive finite reserve, unbounded reserve, and zero reserve.
The zero-reserve conclusion is the endpoint correction recorded in the PaperMap. -/
theorem theorem_3_4 :
    (∀ (k : Nat), 1 ≤ k →
      Countable {h // BoundedClass (fun n => n + 1) k h} ∧
      UUS (BoundedClass (fun n => n + 1) k) ∧
      (∀ T, 1 ≤ T → MF (BoundedClass (fun n => n + 1) k) T = 1) ∧
      (∀ m, WellFoundedForces (RealizableBad (BoundedClass (fun n => n + 1) k) m) [] ↔ m ≤ k)) ∧
    (Countable {h // Class (fun n => n + 1) (fun _ => 1) h} ∧
      UUS (Class (fun n => n + 1) (fun _ => 1)) ∧
      (∀ T, 1 ≤ T → MF (Class (fun n => n + 1) (fun _ => 1)) T = 1) ∧
      (∀ m, WellFoundedForces (RealizableBad (Class (fun n => n + 1) (fun _ => 1)) m) [])) ∧
    (∀ (size : Nat → Nat), (∀ n, 0 < size n) → ∀ (T : Nat), MF (BoundedClass size 0) T = 0) :=
  ⟨Blocks.compactness_gap_finite,
   Blocks.compactness_gap_infinite,
   Blocks.compactness_zero⟩

end

/-- Theorem 3.5. Slow growth of anytime mistakes.

PaperMap label `thm:slow-growth`. -/
theorem theorem_3_5 (H : HypothesisClass X) (hu : UUS H)
    (hne : ∃ h, H h) (d : Nat) (hd : ∀ T, MF H T ≤ d)
    (r : Nat → Nat) (hmono : ∀ i j, i ≤ j → r i ≤ r j)
    (hunbounded : ∀ b, ∃ t, b < r t) (hpositive : ∀ t, 1 ≤ t → 1 ≤ r t) :
    ∃ G : Generator X, ∀ xs, xs.Nodup → 1 ≤ xs.length →
      ∀ h, H h → Realizes h (G.play xs) → mistakes h (G.play xs) ≤ d * r xs.length :=
  slow_growth_anytime H hu hne d hd r hmono hunbounded hpositive

section
open ArbitraryProfiles

/-- Theorem 3.6 (Arbitrary finite-horizon profiles).

PaperMap label `thm:arbitrary-profile`.
ArbitraryProfiles also proves the theorem's rescaling consequence for the same witness class. -/
theorem theorem_3_6 (f : Nat → Nat) (hmono : Monotone f) :
    ((∀ t, 1 ≤ t → 1 ≤ f t ∧ f t ≤ t) →
      Countable {h // H f h} ∧ UUS (H f) ∧
        ∀ T, 4 ≤ T → f (T / 4) ≤ MF (H f) T ∧ MF (H f) T ≤ f (8 * T)) ∧
    ((∀ t, 1 ≤ t → f t ≤ t) → (∃ C N : Nat, ∀ t, N ≤ t → f (8 * t) ≤ C * f t) →
      (fun t : Nat => (MF (H f) t : ℝ)) =Θ[Filter.atTop] (fun t : Nat => (f t : ℝ))) :=
  ⟨ArbitraryProfiles.arbitrary_profile f hmono,
   ArbitraryProfiles.theta_of_rescaling f hmono⟩

end

/-- Theorem 4.1. Finite-horizon agnostic minimax.

PaperMap label `thm:smf-characterization`.
FiniteMinimax uses signed integer thresholds and quantifies over every natural horizon. -/
theorem theorem_4_1 (H : HypothesisClass X) (hu : UUS H) (hne : ∃ h, H h) (T : Nat) :
    (SMFForces H T (SMF H T : Int) ∧ ∀ m : Int, SMFForces H T m → m ≤ (SMF H T : Int)) ∧
    (∃ G : Generator X, ∀ xs, xs.Nodup → xs.length = T →
      ∀ h, H h → regret h (G.play xs) ≤ (SMF H T : Int)) ∧
    (∀ (G : Generator X),
      ∃ xs h, xs.Nodup ∧ xs.length = T ∧ H h ∧ (SMF H T : Int) ≤ regret h (G.play xs)) :=
  ⟨smf_spec H hu hne T,
   smf_generator_attained H hu hne T,
   smf_generator_lower_bound H hu hne T⟩

/-- Theorem 4.2 (Characterization of agnostic no-regret generation).

PaperMap label `thm:agnostic-horizon-anytime-main`.
In the quantitative statement, AnytimeAgnosticReal assumes the envelope bounds `SMF`
at every horizon and assumes positivity at positive horizons. -/
theorem theorem_4_2 (H : HypothesisClass X) (hu : UUS H) (hne : ∃ h, H h) :
    (AgnosticNoRegret H ↔
      Asymptotics.IsLittleO Filter.atTop (fun t => (SMF H t : ℝ)) (fun t => (t : ℝ))) ∧
    (∀ (b : ℕ → ℝ), Monotone b → (∀ c : ℝ, ∃ t, c < b t) → (∀ t, 1 ≤ t → 1 ≤ b t) →
      (∀ t, (SMF H t : ℝ) ≤ b t) →
      ∃ G : Generator X, ∀ xs, xs.Nodup → 1 ≤ xs.length →
        ∀ h, H h → (regret h (G.play xs) : ℝ) ≤ 4 * b xs.length) :=
  ⟨agnostic_no_regret_iff_isLittleO H hu hne,
   agnostic_horizon_to_anytime_real H hu hne⟩

section
open PairedPoints

/-- Theorem 4.4. Realizable and agnostic separation.

PaperMap label `thm:pair-separation`.
PairedPoints supplies the countability witness, UUS, and the uniform bound for its generator.
PairedLowerBound proves the separation using the signed witness `PairedPoints.smf_forces_third`. -/
theorem theorem_4_4 :
    (∃ code : {h : Hypothesis Point // H h} → Nat,
      ∀ a b, code a = code b → a = b) ∧
    UUS H ∧ UniformMistakeBound generator H 2 ∧
    (∀ (T : Nat), MF H T ≤ 2 ∧ T ≤ 3 * SMF H T) :=
  ⟨PairedPoints.countable_class,
   PairedPoints.uus,
   PairedPoints.uniform_two_mistakes,
   PairedPoints.paired_separation⟩

end

section
open ArbitraryProfiles

/-- Theorem 4.5. Arbitrary agnostic profiles.

PaperMap label `thm:arbitrary-agnostic-profile`. -/
theorem theorem_4_5 (f : Nat → Nat) (hmono : Monotone f) :
    ((∀ t, 1 ≤ t → 1 ≤ f t ∧ f t ≤ t) →
      Countable {h // H f h} ∧ UUS (H f) ∧
        ∀ T, 4 ≤ T → f (T / 4) ≤ MF (H f) T ∧
          MF (H f) T ≤ SMF (H f) T ∧ SMF (H f) T ≤ f (8 * T)) ∧
    ((∀ t, 1 ≤ t → f t ≤ t) → (∃ C N : Nat, ∀ t, N ≤ t → f (8 * t) ≤ C * f t) →
      (fun t : Nat => (SMF (H f) t : ℝ)) =Θ[Filter.atTop] (fun t : Nat => (f t : ℝ))) :=
  ⟨ArbitraryProfiles.arbitrary_agnostic_profile f hmono,
   ArbitraryProfiles.agnostic_theta_of_rescaling f hmono⟩

end

/-- Theorem 5.1 (Informal). Comparison of six generation criteria.

PaperMap label `thm:comparison-realizable-criteria`. -/
theorem theorem_5_1 (a b : GenerationCriterion) :
    ((∀ (X : Type) (H : HypothesisClass X), UUS H → (∃ h, H h) → a.Holds H → b.Holds H) ↔
      a.Reaches b) ∧
    (¬ a.Reaches b →
      ∃ X : Type, ∃ H : HypothesisClass X, UUS H ∧ (∃ h, H h) ∧ a.Holds H ∧ ¬ b.Holds H) ∧
    (a.Reaches b → a ≠ b →
      ∃ X : Type, ∃ H : HypothesisClass X, UUS H ∧ (∃ h, H h) ∧ b.Holds H ∧ ¬ a.Holds H) :=
  ⟨comparison_diagram_complete a b,
   criterion_counterexample_of_no_path a b,
   comparison_path_strict a b⟩

/-- Theorem 5.3 (Finite-class bounds).

PaperMap label `thm:finite-class-bounds`.
FiniteClass gives the integer base-two logarithm bound in `finite_class_uniform_bound`.
ManuscriptBounds gives the paper's real-floor form. -/
theorem theorem_5_3 (F : Finset (Hypothesis X)) (hu : UUS (fun h => h ∈ F)) (hne : F.Nonempty) :
    (∃ G : Generator X, UniformMistakeBound G (fun h => h ∈ F)
      ⌊Real.logb 2 (F.card : ℝ)⌋₊) ∧
    (∀ (T : Nat),
      (SMF (fun h => h ∈ F) T : ℝ) ≤ Real.sqrt (8 * (T : ℝ) * Real.logb 2 (F.card : ℝ))) ∧
    (Asymptotics.IsLittleO Filter.atTop (fun t => (SMF (fun h => h ∈ F) t : ℝ)) (fun t => (t : ℝ))) :=
  ⟨finite_class_uniform_floor F hu hne,
   finite_class_agnostic_bound F hu hne,
   finite_class_agnostic_isLittleO F hu hne⟩

/-- Theorem 6.1. Realizable bounds for finite Littlestone dimension.

PaperMap label `thm:finite-ldim-realizable`. -/
theorem theorem_6_1 (H : HypothesisClass X) (hu : UUS H) (hne : ∃ h, H h) (d : Nat) :
    (∀ (T : Nat), LdimLE H d →
      MF H T ≤ ⌊Real.logb 2 (∑ i ∈ Finset.range (min d (2 * T) + 1), ((2 * T).choose i : ℝ))⌋₊) ∧
    (∀ (T : Nat), 0 < d → LdimLE H d → (MF H T : ℝ) ≤ 4 * (d : ℝ) * Real.logb 2 (1 + (T : ℝ) / d)) ∧
    (0 < d → LdimLE H d →
      ∃ G : Generator X, ∀ xs, xs.Nodup → 1 ≤ xs.length →
        ∀ h, H h → Realizes h (G.play xs) →
          (mistakes h (G.play xs) : ℝ) ≤ 4 + 16 * (d : ℝ) * ldimLog d xs.length) ∧
    (0 < d → LdimLE H d → (fun t => (MF H t : ℝ)) =o[Filter.atTop] (fun t : Nat => (t : ℝ))) :=
  ⟨finite_ldim_realizable_floor H hu hne d,
   finite_ldim_realizable_rate H hu hne d,
   finite_ldim_realizable_anytime H hu hne d,
   finite_ldim_realizable_littleO H hu hne d⟩

/-- Theorem 6.2. Agnostic bounds for finite Littlestone dimension.

PaperMap label `thm:finite-ldim-agnostic`. -/
theorem theorem_6_2 (H : HypothesisClass X) (hu : UUS H) (hne : ∃ h, H h) (d : Nat) :
    (∀ (T : Nat), LdimLE H d → ∀ (η : ℝ), 0 < η → η ≤ 1 / 2 →
      (SMF H T : ℝ) ≤ Real.logb 2 (sauer (2 * T) d : ℝ) / η + η * (T : ℝ)) ∧
    (∀ (T : Nat), 0 < d → LdimLE H d →
      (SMF H T : ℝ) ≤ 4 * Real.sqrt ((d : ℝ) * (T : ℝ) * Real.logb 2 (1 + (T : ℝ) / d))) ∧
    (0 < d → LdimLE H d →
      ∃ G : Generator X, ∀ xs, xs.Nodup → 1 ≤ xs.length →
        ∀ h, H h → (regret h (G.play xs) : ℝ) ≤
          4 + 16 * Real.sqrt ((d : ℝ) * (xs.length : ℝ) * ldimLog d xs.length)) ∧
    (0 < d → LdimLE H d → (fun t => (SMF H t : ℝ)) =o[Filter.atTop] (fun t : Nat => (t : ℝ))) :=
  ⟨finite_ldim_agnostic_bound H hu hne d,
   finite_ldim_agnostic_rate H hu hne d,
   finite_ldim_agnostic_anytime H hu hne d,
   finite_ldim_agnostic_littleO H hu hne d⟩

section
open Sharpness

/-- Theorem 6.3 (Sharpness of the realizable finite-Littlestone bound).

PaperMap label `thm:sharp-ldim-generation`.
`Sharpness.sharpness` gives the two-sided bounds using natural logarithms. ManuscriptBounds
gives the base-two version, and `Sharpness.sharpness_theta` states the asymptotic consequence. -/
theorem theorem_6_3 (d : Nat) (hd : 2 ≤ d) :
    (Countable {h // Sharpness.H d h} ∧ UUS (Sharpness.H d) ∧
      LdimLE (Sharpness.H d) d ∧ Shatters (Sharpness.H d) d ∧
      ∀ T : Nat, 3 ≤ T →
        (d : ℝ) * Real.logb 2 (1 + (T : ℝ) / d) / 16 ≤ (MF (Sharpness.H d) T : ℝ) ∧
        (MF (Sharpness.H d) T : ℝ) ≤ 8 * (d : ℝ) * Real.logb 2 (1 + (T : ℝ) / d)) ∧
    ((fun T : Nat => (MF (H d) T : ℝ)) =Θ[Filter.atTop]
      (fun T : Nat => (d : ℝ) * Real.log (1 + (T : ℝ) / d))) :=
  ⟨sharpness_base_two d hd,
   Sharpness.sharpness_theta d hd⟩

end

end GenLimit.NoRegretLanguageGeneration.Results
