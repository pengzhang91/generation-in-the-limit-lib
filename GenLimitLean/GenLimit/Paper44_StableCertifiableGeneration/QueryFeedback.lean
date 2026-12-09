import GenLimit.Paper44_StableCertifiableGeneration.Definitions
import GenLimit.Paper27_FeedbackQueriesAndMistakes.Definitions
import GenLimit.Paper27_FeedbackQueriesAndMistakes.SourceQuery

/-!
# Stable and certifiable generation with query feedback (Section 4)

The membership-query model of Charikar--Pabbaraju as used in Section 4
(p. 8): at round `n ≥ 1` the generator has seen the prefix `σ̄ₙ` of an
enumeration of the target `K` and the answers `a₁, …, aₙ₋₁`; it asks one
query `yₙ = query σ̄ₙ (a₁ … aₙ₋₁)`, receives `aₙ = 1{yₙ ∈ K}`, and outputs
`G(σ̄ₙ, ᾱₙ)`. Round `0` has no query and outputs `G((), ())`.

The answer history is literally P27's `sourceQueryFeedback` of the induced
one-query policy, whose round `t` sees `t + 1` examples and `t` earlier
answers. Countable inner covers (Definition 4.4) are P27's
`FeedbackQueries.HasCountableInnerCover`, reused unchanged.
-/

namespace GenLimit.StableCertifiableGeneration

universe u

variable {X : Type u}

/-- Definition 4.1: a query-feedback generator, a query strategy together with
set-valued output maps `Gₙ : Xⁿ × {0,1}ⁿ → B_X`. Outputs are required to be
infinite on every pair of lists (pairs of different lengths never occur in a
run, so this is harmless). -/
structure QueryFeedbackGenerator (X : Type u) where
  /-- The query asked after seeing the current examples and the earlier answers. -/
  query : List X → List Bool → X
  /-- The output after the current answer has been received. -/
  output : List X → List Bool → Set X
  /-- Every output is infinite. -/
  output_infinite : ∀ σ α, (output σ α).Infinite

/-- The query strategy in P27's source-timed format: round `t` sees the
`t + 1` examples `e 0, …, e t` and `t` earlier answers. -/
def QueryFeedbackGenerator.policy (Q : QueryFeedbackGenerator X) :
    FeedbackQueries.SourceQueryPolicy X :=
  fun _ xs answers => Q.query (List.ofFn xs) answers

/-- The answers `ᾱₙ = (a₁, …, aₙ)` received by `Q` on the enumeration `e` of
the target `K` (P27's truthful one-query feedback). -/
noncomputable def answers (Q : QueryFeedbackGenerator X) (K : Set X)
    (e : ℕ → X) : ℕ → List Bool :=
  FeedbackQueries.sourceQueryFeedback Q.policy K e

/-- The output `G(σ̄ₙ, ᾱₙ)` of `Q` at round `n` on the enumeration `e` of `K`. -/
noncomputable def roundOutput (Q : QueryFeedbackGenerator X) (K : Set X)
    (e : ℕ → X) (n : ℕ) : Set X :=
  Q.output (textPrefix e n) (answers Q K e n)

/-! ## Reconstructing the queries and the signed information -/

/-- The queries `y₁, …, yₙ` reconstructed from an interaction history
`(σ, α)` with `α = (a₁, …, aₙ)`: `y_{t+1} = query (σ.take (t+1)) (α.take t)`. -/
def queriesOf (Q : QueryFeedbackGenerator X) (σ : List X) (α : List Bool) :
    List X :=
  (List.range α.length).map fun t => Q.query (σ.take (t + 1)) (α.take t)

/-- `Pₙ = supp(σ̄ₙ) ∪ {y_t : a_t = 1}`: observed examples and positively
answered query points. -/
def positiveInfo (Q : QueryFeedbackGenerator X) (σ : List X) (α : List Bool) :
    Set X :=
  supp σ ∪ {y | (y, true) ∈ (queriesOf Q σ α).zip α}

/-- `Nₙ = {y_t : a_t = 0}`: negatively answered query points. -/
def negativeInfo (Q : QueryFeedbackGenerator X) (σ : List X) (α : List Bool) :
    Set X :=
  {y | (y, false) ∈ (queriesOf Q σ α).zip α}

/-- Section 4, the signed version space
`V_L(P, N) = {L ∈ L : P ⊆ L, L ∩ N = ∅}`. -/
def signedVersionSpace (H : Set (Set X)) (P N : Set X) : Set (Set X) :=
  {L | L ∈ H ∧ P ⊆ L ∧ Disjoint L N}

/-! ## Definitions 4.1 and 4.2 -/

/-- Definition 4.1: `Q` generates every target of `H` in the limit with query
feedback. -/
def IsLimitGeneratorWithQueries (Q : QueryFeedbackGenerator X)
    (H : Set (Set X)) : Prop :=
  ∀ K ∈ H, ∀ e : ℕ → X, IsEnumeration e K →
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → roundOutput Q K e n ⊆ K

/-- Definition 4.1: generation in the limit with query feedback. -/
def LimitGeneratableWithQueries (H : Set (Set X)) : Prop :=
  ∃ Q : QueryFeedbackGenerator X, IsLimitGeneratorWithQueries Q H

/-- Definition 4.2 for one query-feedback generator. -/
def IsStableGeneratorWithQueries (Q : QueryFeedbackGenerator X)
    (H : Set (Set X)) : Prop :=
  ∀ K ∈ H, ∀ e : ℕ → X, IsEnumeration e K →
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      roundOutput Q K e n = roundOutput Q K e n₀ ∧ roundOutput Q K e n₀ ⊆ K

/-- Definition 4.2: stable generation with query feedback. -/
def StablyGeneratableWithQueries (H : Set (Set X)) : Prop :=
  ∃ Q : QueryFeedbackGenerator X, IsStableGeneratorWithQueries Q H

/-! ## Definition 4.3 -/

/-- Definition 4.3(i), soundness on realizable interactions. An interaction is
read as *realizable* when it is the round-`n` history produced by `Q` on some
enumeration `e` of some target `K ∈ H`. If the certificate accepts that
history, the output lies in every language of `H` consistent with all
examples and all answers, i.e. in `⋂ V_L(Pₙ, Nₙ)`. -/
def IsSoundQueryCertificate (H : Set (Set X)) (Q : QueryFeedbackGenerator X)
    (c : List X → List Bool → Bool) : Prop :=
  ∀ K ∈ H, ∀ e : ℕ → X, IsEnumeration e K → ∀ n : ℕ,
    c (textPrefix e n) (answers Q K e n) = true →
      roundOutput Q K e n ⊆
        Generic.subclassCore
          (signedVersionSpace H
            (positiveInfo Q (textPrefix e n) (answers Q K e n))
            (negativeInfo Q (textPrefix e n) (answers Q K e n)))

/-- Definition 4.3(ii): eventual certification on the induced interaction. -/
def CertifiesEventuallyWithQueries (H : Set (Set X))
    (Q : QueryFeedbackGenerator X) (c : List X → List Bool → Bool) : Prop :=
  ∀ K ∈ H, ∀ e : ℕ → X, IsEnumeration e K →
    ∃ n : ℕ, c (textPrefix e n) (answers Q K e n) = true

/-- Definition 4.3: certifiable generation with query feedback. -/
def CertifiablyGeneratableWithQueries (H : Set (Set X)) : Prop :=
  ∃ (Q : QueryFeedbackGenerator X) (c : List X → List Bool → Bool),
    IsSoundQueryCertificate H Q c ∧ CertifiesEventuallyWithQueries H Q c

/-- The condition of Theorem 4.6: every target `K` has finite positive
witnesses `P ⊆ K` and finite negative witnesses `N ⊆ X ∖ K` whose signed
version space has an infinite common intersection. -/
def HasSignedCertifyingWitnesses (H : Set (Set X)) : Prop :=
  ∀ K ∈ H, ∃ P N : Finset X, (↑P : Set X) ⊆ K ∧ Disjoint (↑N : Set X) K ∧
    (Generic.subclassCore (signedVersionSpace H ↑P ↑N)).Infinite

end GenLimit.StableCertifiableGeneration
