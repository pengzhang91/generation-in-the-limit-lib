import GenLimit.Paper48_BeyondAdversarialGeneration.Proofs.Transport
import GenLimit.Support.EnumerationProgress
import GenLimit.Core.NaturalDensity

/-!
# Beyond adversarial generation: signalling by descents (Theorems 3.1, D.2, D.3, Lemma B.4) and Appendix C

The generator of Theorem 3.1 and Lemma B.4 reads only the times at which the
example sequence decreases. Started at time `k`, it outputs `g` of the first
`k` examples until the first descent; afterwards, if the last two descents
are at paper times `d' < d`, it outputs `d - d' - 2` (with `d' = k` before
the second descent). The paper outputs `d - d' - 1`; the extra `1` makes every
stage contain at least one rising example, so that a signal `0` can also be
sent.

The adversary of the active model sends a target string `s` by a stage of
`s + 1` increasing padding strings followed by the previous signal, which is
smaller than all of them. Taking the padding from a sparse part of the target
(positions `2^j` of its increasing enumeration) makes the signals a set of
lower density `1` (Appendix D).

Appendix C: an injective choice of one signal string per language identifies
the language from the first example (Theorem C.2), and then the generator can
list the rest of the language without repetition.
-/

namespace GenLimit.BeyondAdversarialGeneration.Proofs

open GenLimit.BeyondAdversarialGeneration GenLimit.Support

universe u

variable {α : Type u}

/-- Paper time `j ≥ 2` of the history `xs` is a descent: `x_j < x_{j-1}`
(zero-based `xs (j - 1) < xs (j - 2)`). -/
def IsDescentAt {t : ℕ} (xs : Fin t → ℕ) (j : ℕ) : Prop :=
  ∃ h : j - 1 < t, 2 ≤ j ∧ xs ⟨j - 1, h⟩ < xs ⟨j - 2, by omega⟩

/-- The largest descent time `j` with `k < j ≤ n`, or `0` if there is none. -/
noncomputable def lastDescent (k : ℕ) {t : ℕ} (xs : Fin t → ℕ) (n : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (fun j => k < j ∧ IsDescentAt xs j) n

/-- The descent-signalling generator started at time `k` with initial guess `g`. -/
noncomputable def descentGenerator (k : ℕ) (g : (Fin k → ℕ) → ℕ) : Generic.Generator ℕ :=
  fun t xs =>
    if hkt : k ≤ t then
      if lastDescent k xs t = 0 then g fun i => xs ⟨i, lt_of_lt_of_le i.2 hkt⟩
      else
        lastDescent k xs t -
          (if lastDescent k xs (lastDescent k xs t - 1) = 0 then k
            else lastDescent k xs (lastDescent k xs t - 1)) - 2
    else 0

/-- A staged stream for `descentGenerator k`: stage `i + 1` ends at paper time
`d (i + 1) = d i + s (i + 1) + 2`, and the descents after time `k` are exactly
the stage ends. -/
structure IsStaged (k : ℕ) (x : Generic.Stream ℕ) (d s : ℕ → ℕ) : Prop where
  d_zero : d 0 = k
  d_succ : ∀ i, d (i + 1) = d i + s (i + 1) + 2
  descent_iff : ∀ j, k < j → (x (j - 1) < x (j - 2) ↔ ∃ i, j = d (i + 1))

/-- SG1: the outputs of the descent generator on a staged stream. -/
theorem descentGenerator_output_staged {k : ℕ} (hk : 1 ≤ k) (g : (Fin k → ℕ) → ℕ)
    {x : Generic.Stream ℕ} {d s : ℕ → ℕ} (hx : IsStaged k x d s) :
    (∀ t, k ≤ t → t < d 1 → Generic.output (descentGenerator k g) x t = g fun i => x i) ∧
      ∀ i t, d (i + 1) ≤ t → t < d (i + 2) →
        Generic.output (descentGenerator k g) x t = s (i + 1) := by
  sorry

/-- SG2: every infinite `K ⊆ ℕ` has a staged enumeration extending a given
injective prefix `p` from `K`, with first signal any `s₀ ∈ K` outside the
prefix, every signal presented exactly at the end of the next stage, and the
later signals of lower density `1` in `K`. -/
theorem exists_staged_enumeration (k : ℕ) (hk : 1 ≤ k) {K : Set ℕ} (hK : K.Infinite)
    (p : Fin k → ℕ) (hp : Function.Injective p) (hpK : ∀ i, p i ∈ K) (s₀ : ℕ) (hs₀ : s₀ ∈ K)
    (hs₀p : s₀ ∉ Set.range p) :
    ∃ x d s, HallucinationRates.Enumeration x K ∧ (∀ i : Fin k, x i = p i) ∧
      IsStaged k x d s ∧ s 0 = s₀ ∧ (∀ i, s i ∈ K) ∧ (∀ i, x (d (i + 1) - 1) = s i) ∧
      1 ≤ (KleinbergWei.OrderedLanguage.increasing K hK).lowerDensity
        (Set.range fun i => s (i + 1)) := by
  sorry

/-- SG3: Theorem D.2 on `ℕ` for one explicit generator. -/
theorem descentGenerator_activelyGeneratesWithLowerDensity (C : Generic.LanguageClass ℕ)
    (hU : Generic.UUS C) :
    ActivelyGeneratesWithLowerDensity (descentGenerator 1 fun _ => 0) C 1 := by
  sorry

/-- SG4: Theorem D.3 (and Lemma B.4) on `ℕ` for one explicit generator. -/
theorem descentGenerator_activelyKGeneratesWithLowerDensity (k : ℕ) (hk : 1 ≤ k)
    {C : Generic.LanguageClass ℕ} (hU : Generic.UUS C) (g : (Fin k → ℕ) → ℕ)
    (hg : ∀ L ∈ C, ∃ y : Fin k → ℕ, Function.Injective y ∧ (∀ i, y i ∈ L) ∧
      g y ∈ L ∧ g y ∉ Set.range y) :
    ActivelyKGeneratesWithLowerDensity k (descentGenerator k g) C 1 := by
  sorry

/-- SG5: Theorem 3.1. -/
theorem theorem_3_1_proof [Countable α] [Infinite α] (C : Generic.LanguageClass α)
    (hU : Generic.UUS C) : ActivelyGeneratable .R C := by
  sorry

/-- SG6: Lemma B.4. -/
theorem lemma_B_4_proof [Countable α] [Infinite α] (k : ℕ) (hk : 1 ≤ k)
    {C : Generic.LanguageClass α} (hU : Generic.UUS C) (g : (Fin k → α) → α)
    (hg : ∀ L ∈ C, ∃ y : Fin k → α, Function.Injective y ∧ (∀ i, y i ∈ L) ∧
      g y ∈ L ∧ g y ∉ Set.range y) :
    ActivelyKGeneratable .R k C := by
  sorry

/-- SG7: Theorem D.2. -/
theorem theorem_D_2_proof (C : Generic.LanguageClass ℕ) (hU : Generic.UUS C) :
    ∃ G : Generic.Generator ℕ, ActivelyGeneratesWithLowerDensity G C 1 := by
  sorry

/-- SG8: Theorem D.3. -/
theorem theorem_D_3_proof (k : ℕ) (hk : 1 ≤ k) (C : Generic.LanguageClass ℕ)
    (hU : Generic.UUS C) (h : ActivelyKGeneratable .R k C) :
    ∃ G : Generic.Generator ℕ, ActivelyKGeneratesWithLowerDensity k G C 1 := by
  sorry

/-- SG9: signal strings of Theorem C.2: one string of each language, all distinct. -/
theorem exists_injective_signals (F : Generic.LanguageFamily α) (hF : ∀ i, (F i).Infinite) :
    ∃ s : ℕ → α, Function.Injective s ∧ ∀ i, s i ∈ F i := by
  sorry

/-- SG10: Theorem C.2. -/
theorem theorem_C_2_proof [Countable α] (F : Generic.LanguageFamily α)
    (hF : ∀ i, (F i).Infinite) : ActivelyKIdentifiable F 1 := by
  sorry

/-- SG11: an indexed family of infinite languages is actively `1`-generatable
without repetition (the remark after Theorem C.2). -/
theorem activelyOneGeneratable_NR_of_family [Countable α] (F : Generic.LanguageFamily α)
    (hF : ∀ i, (F i).Infinite) : ActivelyKGeneratable .NR 1 (Set.range F) := by
  sorry

/-- SG12: the remark after Theorem C.2. -/
theorem countable_activelyOneGeneratable_NR_proof [Countable α] [Infinite α]
    {C : Generic.LanguageClass α} (hC : C.Countable) (hU : Generic.UUS C) :
    ActivelyKGeneratable .NR 1 C := by
  sorry

end GenLimit.BeyondAdversarialGeneration.Proofs
