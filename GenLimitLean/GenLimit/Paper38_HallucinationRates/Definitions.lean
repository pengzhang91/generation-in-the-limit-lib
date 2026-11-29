import GenLimit.Core.GenericGeneration
import GenLimit.Core.NaturalDensity

/-!
# Hallucination rates: the model

Source: Panigrahi--Wei--Zhang, *Hallucination Rates in Language Generation*,
arXiv:2607.23361v1, Definitions 2.1--2.4 and 2.6.

Inputs enumerate the target exactly and injectively. Outputs must be fresh
relative to the input history, but may repeat earlier outputs. Round `n`
sees `n + 1` inputs; this translates the paper's one-based rounds to Lean.
Time density and breadth are different quantities: the former counts rounds,
whereas the latter counts distinct strings in the target's fixed ordering.
-/

namespace GenLimit.HallucinationRates

open Filter
open GenLimit.Generic
open GenLimit.KleinbergWei

/-- Definition 2.1, using the shared finite-history interface. -/
structure FreshGenerator (α : Type*) where
  run : Generic.Generator α
  fresh : ∀ t xs, run t xs ∉ sequenceSample xs

/-- An exact enumeration without input repetitions. -/
def Enumeration {α : Type*} (x : Stream α) (K : Generic.Language α) : Prop :=
  Function.Injective x ∧ Generic.Presents x K

/-- The output after receiving the input at zero-based round `n`. -/
def prediction {α : Type*} (G : FreshGenerator α) (x : Stream α) (n : ℕ) : α :=
  output G.run x (n + 1)

theorem prediction_fresh {α : Type*} (G : FreshGenerator α) (x : Stream α) (n : ℕ) :
    prediction G x n ∉ Generic.sample x (n + 1) := by
  simpa only [prediction, Generic.output, Generic.sequenceSample_prefix] using
    G.fresh (n + 1) (fun i => x i)

/-- Correct rounds; freshness is part of the generator's contract. -/
def correctTimes {α : Type*} (G : FreshGenerator α) (K : Generic.Language α)
    (x : Stream α) : Set ℕ := {n | prediction G x n ∈ K}

/-- Hallucination rounds, counted with multiplicity in time. -/
def wrongTimes {α : Type*} (G : FreshGenerator α) (K : Generic.Language α)
    (x : Stream α) : Set ℕ := (correctTimes G K x)ᶜ

/-- The usual ordering of rounds. -/
def timeOrder : OrderedLanguage where
  carrier := Set.univ
  enumeration := id
  enumeration_injective := Function.injective_id
  range_enumeration := Set.range_id

/-- Definition 2.4: upper asymptotic fraction of hallucination rounds. -/
noncomputable def hallucinationRate {α : Type*} (G : FreshGenerator α)
    (K : Generic.Language α) (x : Stream α) : ℝ :=
  timeOrder.upperDensity (wrongTimes G K x)

/-- Definition 2.2, for a fixed generator and collection. -/
def FiniteErrorGenerates {α : Type*} (G : FreshGenerator α)
    (C : LanguageClass α) : Prop :=
  ∀ K ∈ C, ∀ x, Enumeration x K → ∀ᶠ n in atTop, prediction G x n ∈ K

def FiniteErrorGeneratable {α : Type*} (C : LanguageClass α) : Prop :=
  ∃ G : FreshGenerator α, FiniteErrorGenerates G C

/-- A single generator must meet the rate bound on every admissible run. -/
def RateGenerates {α : Type*} (G : FreshGenerator α)
    (C : LanguageClass α) (β : ℝ) : Prop :=
  ∀ K ∈ C, ∀ x, Enumeration x K → hallucinationRate G K x ≤ β

def RateGeneratable {α : Type*} (C : LanguageClass α) (β : ℝ) : Prop :=
  ∃ G : FreshGenerator α, RateGenerates G C β

/-- The set of distinct outputs, for Definition 2.3. -/
def outputSet {α : Type*} (G : FreshGenerator α) (x : Stream α) : Set α :=
  Set.range (prediction G x)

/-- Breadth in the fixed increasing ordering of the natural-number universe. -/
noncomputable def upperBreadth (G : FreshGenerator ℕ) (K : Set ℕ)
    (hK : K.Infinite) (x : Stream ℕ) : ℝ :=
  (OrderedLanguage.increasing K hK).upperDensity (outputSet G x)

noncomputable def lowerBreadth (G : FreshGenerator ℕ) (K : Set ℕ)
    (hK : K.Infinite) (x : Stream ℕ) : ℝ :=
  (OrderedLanguage.increasing K hK).lowerDensity (outputSet G x)

def UpperBreadthGenerates (G : FreshGenerator ℕ) (C : LanguageClass ℕ)
    (α : ℝ) : Prop :=
  ∀ K ∈ C, ∀ hK : K.Infinite, ∀ x, Enumeration x K → α ≤ upperBreadth G K hK x

def LowerBreadthGenerates (G : FreshGenerator ℕ) (C : LanguageClass ℕ)
    (α : ℝ) : Prop :=
  ∀ K ∈ C, ∀ hK : K.Infinite, ∀ x, Enumeration x K → α ≤ lowerBreadth G K hK x

/-- Both guarantees must be achieved by the same algorithm. -/
def RateWithUpperBreadthGeneratable (C : LanguageClass ℕ) (β α : ℝ) : Prop :=
  ∃ G, RateGenerates G C β ∧ UpperBreadthGenerates G C α

def RateWithLowerBreadthGeneratable (C : LanguageClass ℕ) (β α : ℝ) : Prop :=
  ∃ G, RateGenerates G C β ∧ LowerBreadthGenerates G C α

/-- Definition 2.6's additional restriction concerns outputs, not inputs. -/
def NoOutputRepetitions {α : Type*} (G : FreshGenerator α) : Prop :=
  ∀ x, Function.Injective x → Function.Injective (prediction G x)

end GenLimit.HallucinationRates
