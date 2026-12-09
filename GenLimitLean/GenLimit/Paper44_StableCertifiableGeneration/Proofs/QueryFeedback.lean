import GenLimit.Paper44_StableCertifiableGeneration.Proofs.Certifiable
import GenLimit.Paper44_StableCertifiableGeneration.QueryFeedback

/-!
# Section 4: Theorems 4.5, 4.6 and Proposition B.1

The answer history `answers Q K e n` is P27's truthful feedback; the first
lemmas unfold it. The fixed query schedule `u 0, u 1, …` (a surjection
`ℕ → X`) is used by the generators of Theorems 4.5 and 4.6.
-/

namespace GenLimit.StableCertifiableGeneration

universe u

variable {X : Type u}

/-! ## The interaction history -/

@[simp] theorem answers_length (Q : QueryFeedbackGenerator X) (K : Set X)
    (e : ℕ → X) (n : ℕ) : (answers Q K e n).length = n := by
  sorry

theorem answers_succ (Q : QueryFeedbackGenerator X) (K : Set X) (e : ℕ → X) (n : ℕ) :
    answers Q K e (n + 1) = answers Q K e n ++
      [FeedbackQueries.membershipAnswer K (Q.query (textPrefix e (n + 1)) (answers Q K e n))] := by
  sorry

theorem answers_take (Q : QueryFeedbackGenerator X) (K : Set X) (e : ℕ → X)
    {n m : ℕ} (hnm : n ≤ m) : (answers Q K e m).take n = answers Q K e n := by
  sorry

/-- The reconstructed queries are the queries actually asked. -/
theorem queriesOf_answers (Q : QueryFeedbackGenerator X) (K : Set X) (e : ℕ → X) (n : ℕ) :
    queriesOf Q (textPrefix e n) (answers Q K e n) =
      (List.range n).map fun t => Q.query (textPrefix e (t + 1)) (answers Q K e t) := by
  sorry

/-- Every recorded answer is the truthful membership answer for its query. -/
theorem answer_eq_membership_of_mem_zip (Q : QueryFeedbackGenerator X) (K : Set X)
    (e : ℕ → X) (n : ℕ) {y : X} {b : Bool}
    (h : (y, b) ∈ (queriesOf Q (textPrefix e n) (answers Q K e n)).zip (answers Q K e n)) :
    b = FeedbackQueries.membershipAnswer K y := by
  sorry

theorem positiveInfo_subset (Q : QueryFeedbackGenerator X) {K : Set X} {e : ℕ → X}
    {n : ℕ} (hpre : supp (textPrefix e n) ⊆ K) :
    positiveInfo Q (textPrefix e n) (answers Q K e n) ⊆ K := by
  sorry

theorem negativeInfo_disjoint (Q : QueryFeedbackGenerator X) (K : Set X) (e : ℕ → X)
    (n : ℕ) : Disjoint (negativeInfo Q (textPrefix e n) (answers Q K e n)) K := by
  sorry

theorem positiveInfo_finite (Q : QueryFeedbackGenerator X) (σ : List X) (α : List Bool) :
    (positiveInfo Q σ α).Finite := by
  sorry

theorem negativeInfo_finite (Q : QueryFeedbackGenerator X) (σ : List X) (α : List Bool) :
    (negativeInfo Q σ α).Finite := by
  sorry

/-- A query asked in round `t + 1 ≤ n` is recorded in the positive or the
negative information at round `n`, according to its membership in `K`. -/
theorem query_mem_info (Q : QueryFeedbackGenerator X) (K : Set X) (e : ℕ → X)
    {t n : ℕ} (htn : t < n) :
    let y := Q.query (textPrefix e (t + 1)) (answers Q K e t)
    (y ∈ K → y ∈ positiveInfo Q (textPrefix e n) (answers Q K e n)) ∧
      (y ∉ K → y ∈ negativeInfo Q (textPrefix e n) (answers Q K e n)) := by
  sorry

/-! ## The fixed query schedule -/

/-- The generator that queries `u |α|` in each round (the `(t+1)`-st query is
`u t`) and outputs `out α`. -/
def scheduledQueryGenerator (u : ℕ → X) (out : List X → List Bool → Set X)
    (hout : ∀ σ α, (out σ α).Infinite) : QueryFeedbackGenerator X where
  query _ α := u α.length
  output := out
  output_infinite := hout

theorem scheduled_answers_get (u : ℕ → X) (out : List X → List Bool → Set X)
    (hout : ∀ σ α, (out σ α).Infinite) (K : Set X) (e : ℕ → X) (n : ℕ) :
    answers (scheduledQueryGenerator u out hout) K e n =
      (List.range n).map fun t => FeedbackQueries.membershipAnswer K (u t) := by
  sorry

/-! ## Theorem 4.5 -/

theorem limitQ_of_stableQ {H : Set (Set X)} (h : StablyGeneratableWithQueries H) :
    LimitGeneratableWithQueries H := by
  sorry

/-- (ii) ⇒ (iii): all outputs of a successful query-feedback generator form a
countable inner cover. -/
theorem innerCover_of_limitQ [Countable X] {H : Set (Set X)} (hH : Generic.UUS H)
    (h : LimitGeneratableWithQueries H) : FeedbackQueries.HasCountableInnerCover H := by
  sorry

/-- (iii) ⇒ (i): query `u t` in round `t + 1`; output the first cover element
that avoids every negatively answered point. -/
theorem stableQ_of_innerCover [Countable X] [Infinite X] {H : Set (Set X)}
    (h : FeedbackQueries.HasCountableInnerCover H) : StablyGeneratableWithQueries H := by
  sorry

/-! ## Theorem 4.6 -/

theorem signedWitnesses_of_certQ [Countable X] {H : Set (Set X)} (hH : Generic.UUS H)
    (h : CertifiablyGeneratableWithQueries H) : HasSignedCertifyingWitnesses H := by
  sorry

theorem certQ_of_signedWitnesses [Countable X] [Infinite X] {H : Set (Set X)}
    (h : HasSignedCertifyingWitnesses H) : CertifiablyGeneratableWithQueries H := by
  sorry

/-! ## Proposition B.1 and the arrows into and out of the query notions -/

/-- Proposition B.1 (core): signed certifying witnesses give a stable
generator without feedback. -/
theorem stable_of_signedWitnesses [Countable X] [Infinite X] {H : Set (Set X)}
    (h : HasSignedCertifyingWitnesses H) : StablyGeneratable H := by
  sorry

/-- Certifiable generation gives certifiable generation with query feedback
(ignore the answers). -/
theorem certQ_of_certifiable [Nonempty X] {H : Set (Set X)}
    (h : CertifiablyGeneratable H) : CertifiablyGeneratableWithQueries H := by
  sorry

/-- Generation in the limit gives generation in the limit with query feedback
(ignore the answers). -/
theorem limitQ_of_limit [Nonempty X] {H : Set (Set X)} (h : LimitGeneratable H) :
    LimitGeneratableWithQueries H := by
  sorry

/-- Theorem 4.5. -/
theorem stableQ_iff_limitQ_iff_innerCover [Countable X] [Infinite X] {H : Set (Set X)}
    (hH : Generic.UUS H) :
    (StablyGeneratableWithQueries H ↔ LimitGeneratableWithQueries H) ∧
      (LimitGeneratableWithQueries H ↔ FeedbackQueries.HasCountableInnerCover H) :=
  ⟨⟨limitQ_of_stableQ, fun h => stableQ_of_innerCover (innerCover_of_limitQ hH h)⟩,
    ⟨innerCover_of_limitQ hH, fun h => limitQ_of_stableQ (stableQ_of_innerCover h)⟩⟩

/-- Theorem 4.6. -/
theorem certQ_iff_signedWitnesses [Countable X] [Infinite X] {H : Set (Set X)}
    (hH : Generic.UUS H) :
    CertifiablyGeneratableWithQueries H ↔ HasSignedCertifyingWitnesses H :=
  ⟨signedWitnesses_of_certQ hH, certQ_of_signedWitnesses⟩

/-- Proposition B.1. -/
theorem stablyGeneratable_of_certQ [Countable X] [Infinite X] {H : Set (Set X)}
    (hH : Generic.UUS H) (h : CertifiablyGeneratableWithQueries H) : StablyGeneratable H :=
  stable_of_signedWitnesses (signedWitnesses_of_certQ hH h)

end GenLimit.StableCertifiableGeneration
