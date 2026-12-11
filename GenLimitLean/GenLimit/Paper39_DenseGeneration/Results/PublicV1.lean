import GenLimit.Paper39_DenseGeneration.PublicV1.Closure
import GenLimit.Paper39_DenseGeneration.PublicV1.Example317
import GenLimit.Paper39_DenseGeneration.PublicV1.ChargingCounterexample
import GenLimit.Paper39_DenseGeneration.PublicV1.Repetitions

/-!
# Public-v1 results (arXiv:2608.01320v1)

Statements of the public-v1 edition whose algorithm or model differs from v2.
The public-v1 patient-scope machine uses KM criticality (`GenLimit.Critical`)
and recomputes the focus every round (`PublicV1.Machine`); the v1 model allows
repeated announcements.

- Lemma 3.11 (validity) and Fact 3.12 hold for the public-v1 machine.
- Lemma 3.13 (charging lemma) is false for the public-v1 machine: an explicit
  finite counterexample.  Theorem 3.14 and Theorem 3.19 rely on it and are not
  formalized for the public-v1 machine.
- Example 3.17 holds for the public-v1 machine.
- Lemma 3.18 holds, with a different witness from the printed proof.
- Theorem 5.2 holds for presentations with repetitions.

The v1 statements of Theorems 4.2, 4.4 and 5.9 coincide with v2 and are
covered by `Results.theorem_4_2`, `theorem_4_4` and `theorem_5_9`; the
deterministic upper bound of Section 2 is `Results.theorem_3_15_optimality`.
-/

namespace GenLimit.DenseGeneration.Results

/-- Public v1, Lemma 3.11 (Validity).  On every presentation of a family member
(repetitions allowed), the public-v1 patient-scope machine eventually outputs
only fresh elements of that member. -/
theorem v1_lemma_3_11 (O : OracleFamily) {stream : ℕ → ℕ} {z : ℕ}
    (hP : Presents stream (O.language z)) :
    ∃ T, ∀ t, T ≤ t → PublicV1.output O stream t ∈ O.language z ∧
      (∀ s, s ≤ t → stream s ≠ PublicV1.output O stream t) ∧
      (∀ s, s < t → PublicV1.output O stream s ≠ PublicV1.output O stream t) :=
  PublicV1.lemma_3_11 O hP

/-- Public v1, Fact 3.12.  At every positive round, a value first announced by
the adversary, at its first occurrence, that is not a switch loss lies in the
previous focus and exceeds the previous output. -/
theorem v1_fact_3_12 (O : OracleFamily) (stream : ℕ → ℕ) {t : ℕ} (ht : 0 < t)
    (hattacker : stream t ∈ AdversaryFirst stream (PublicV1.output O stream))
    (hfresh : stream t ∉ sample stream t)
    (hnotSwitch : ¬ PublicV1.SwitchRound O stream t) :
    stream t ∈ O.language (PublicV1.run O stream t).focus ∧
      PublicV1.output O stream (t - 1) < stream t :=
  PublicV1.fact_3_12 O stream ht hattacker hfresh hnotSwitch

/-- Public v1, Lemma 3.13 (Charging Lemma) fails for the public-v1 machine:
the true language is critical and in scope at all times and every output is
valid from round 0, yet some prefix `[n]` holds more than `log₂ n` previously
unannounced switch losses. -/
theorem v1_lemma_3_13_counterexample :
    ∃ (O : OracleFamily) (stream : ℕ → ℕ),
      Presents stream (O.language 0) ∧ Function.Injective stream ∧
      (∀ t, Critical O.language stream t 0 ∧ 0 < (PublicV1.run O stream t).scope) ∧
      (∀ t, PublicV1.output O stream t ∈ O.language 0 ∧
        (∀ s, s ≤ t → stream s ≠ PublicV1.output O stream t) ∧
        (∀ s, s < t → PublicV1.output O stream s ≠ PublicV1.output O stream t)) ∧
      ∃ n : ℕ, Real.logb 2 n <
        (PatientScope.prefixCount (PublicV1.SwitchLoss O stream) n : ℝ) :=
  PublicV1.lemma_3_13_counterexample

/-- Public v1, Example 3.17.  Only the first language is KM-critical, the
public-v1 machine outputs the odd numbers, does not generate the true language
in the limit, and has lower density zero in it. -/
theorem v1_example_3_17 :
    Presents PartialEnumeration.Counterexample.stream
        PartialEnumeration.Counterexample.enumeratedLanguage ∧
    PartialEnumeration.Counterexample.enumeratedLanguage.Infinite ∧
    PartialEnumeration.Counterexample.enumeratedLanguage ⊆
      PartialEnumeration.Counterexample.trueLanguage ∧
    (∀ t i, Critical PartialEnumeration.Counterexample.family
      PartialEnumeration.Counterexample.stream t i ↔ i = 0) ∧
    (∀ t, PublicV1.output PartialEnumeration.Counterexample.oracle
      PartialEnumeration.Counterexample.stream t = 2 * t + 1) ∧
    (¬ ∃ T, ∀ t, T ≤ t → PublicV1.output PartialEnumeration.Counterexample.oracle
      PartialEnumeration.Counterexample.stream t ∈ PartialEnumeration.Counterexample.trueLanguage) ∧
    PublicV1.Example317.lowerDensity PartialEnumeration.Counterexample.oracle
      PartialEnumeration.Counterexample.stream 1 = 0 :=
  PublicV1.Example317.example_3_17

/-- Public v1, Lemma 3.18 (Validity over the intersection closure). -/
theorem v1_lemma_3_18 (O : OracleFamily) {stream : ℕ → ℕ} {E : Language} {z : ℕ}
    (hP : Presents stream E) (hE : E.Infinite) (hsub : E ⊆ O.language z) :
    ∃ T, ∀ t, T ≤ t →
      PublicV1.output (PartialEnumeration.closure O) stream t ∈ O.language z ∧
      (∀ s, s ≤ t → stream s ≠ PublicV1.output (PartialEnumeration.closure O) stream t) ∧
      (∀ s, s < t → PublicV1.output (PartialEnumeration.closure O) stream s ≠
        PublicV1.output (PartialEnumeration.closure O) stream t) :=
  PublicV1.lemma_3_18 O hP hE hsub

/-- Public v1, Theorem 5.2 (Lower Density under `k` Orders).  One deterministic
finite-history generator attains lower density `1/2` in every order against
every presentation, repetitions allowed; it is valid on repetition-free
presentations. -/
theorem v1_theorem_5_2 (O : OracleFamily) {k : ℕ} (orders : Fin (k + 1) → Equiv.Perm ℕ) :
    ∃ G : Generic.Generator ℕ, ∀ (a : ℕ → ℕ) (z : ℕ), Presents a (O.language z) →
      (1 / 2 : ℝ) ≤ MultiOrder.lowerDensity orders
          (GeneratorFirst a (fun t => Generic.historyOutput G a (t + 1)))
          (O.language z) (O.infinite' z) ∧
        (Function.Injective a →
          MultiOrder.ValidRun (fun t => Generic.historyOutput G a (t + 1)) a (O.language z)) :=
  PublicV1.theorem_5_2_with_repetitions O orders

end GenLimit.DenseGeneration.Results
