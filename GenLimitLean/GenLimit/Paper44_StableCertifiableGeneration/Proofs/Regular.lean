import GenLimit.Paper44_StableCertifiableGeneration.Proofs.Teaching
import GenLimit.Paper16_ComplexityBarriers.Results.Overview

/-!
# Theorem 5.10: families of binary regular languages

* (i) P16's Theorem 4.1 lower-bound family is not `2^(n^|F|)`-uniformly
  generatable (through the bridge to `MGeneratable`). Its common
  intersection is therefore finite (otherwise the constant generator would be
  `0`-uniform), so Theorem 5.9 gives `CGTD = 1`.
* (ii) `{Σ*} ∪ {Σ* ∖ {w} : |w| < ℓ}`: every tell-tale for `Σ*` contains all
  `2^ℓ − 1` short words, while the common intersection `Σ* ∖ W` is infinite.
  The language `Σ* ∖ {w}` is accepted by the DFA with `|w| + 2` states that
  tracks the matched prefix of `w` and moves to an accepting sink on a
  mismatch.
-/

namespace GenLimit.StableCertifiableGeneration

open Examples

/-! ## Part (ii) -/

/-- The short words `W = {w : |w| < ℓ}`. -/
def shortWords (ℓ : ℕ) : Set (List Bool) := {w | w.length < ℓ}

theorem shortWords_finite (ℓ : ℕ) : (shortWords ℓ).Finite := by
  sorry

theorem shortWords_ncard (ℓ : ℕ) : (shortWords ℓ).ncard = 2 ^ ℓ - 1 := by
  sorry

theorem punctureShortWordsFamily_ncard (ℓ : ℕ) :
    (punctureShortWordsFamily ℓ).ncard = 2 ^ ℓ := by
  sorry

/-- `Σ*` is accepted by a one-state DFA. -/
theorem dfaAtMost_univ {s : ℕ} (hs : 1 ≤ s) :
    ComplexityBarriers.Blocks.DFAAtMost s Set.univ := by
  sorry

/-- `Σ* ∖ {w}` is accepted by a DFA with `|w| + 2` states. -/
theorem dfaAtMost_compl_singleton (w : List Bool) :
    ComplexityBarriers.Blocks.DFAAtMost (w.length + 2) (Set.univ \ {w}) := by
  sorry

theorem punctureShortWordsFamily_regular (ℓ : ℕ) :
    ∀ L ∈ punctureShortWordsFamily ℓ,
      L.Infinite ∧ ComplexityBarriers.Blocks.DFAAtMost (ℓ + 1) L := by
  sorry

theorem punctureShortWordsFamily_itd (ℓ : ℕ) :
    ((2 ^ ℓ - 1 : ℕ) : ℕ∞) ≤ ITD (punctureShortWordsFamily ℓ) := by
  sorry

theorem punctureShortWordsFamily_core (ℓ : ℕ) :
    Generic.subclassCore (punctureShortWordsFamily ℓ) = Set.univ \ shortWords ℓ := by
  sorry

theorem punctureShortWordsFamily_cgtd (ℓ : ℕ) : CGTD (punctureShortWordsFamily ℓ) = 0 := by
  sorry

theorem punctureShortWordsFamily_uniformAt_zero (ℓ : ℕ) :
    UniformlyGeneratableAt (punctureShortWordsFamily ℓ) 0 := by
  sorry

/-! ## Part (i) -/

/-- A collection with an infinite common intersection is `0`-uniformly
generatable. -/
theorem uniformAt_zero_of_core_infinite {X : Type*} {H : Set (Set X)}
    (h : (Generic.subclassCore H).Infinite) : UniformlyGeneratableAt H 0 := by
  sorry

theorem regular_lower_bound :
    ∃ k : ℕ, ∀ ℓ n : ℕ, 1 ≤ ℓ → 1 ≤ n → ∃ F : Finset (Set (List Bool)),
      F.card = 2 ^ ℓ ∧
      (∀ L ∈ F, L.Infinite ∧ ComplexityBarriers.Blocks.DFAAtMost (k * ℓ * n) L) ∧
      ¬ UniformlyGeneratableAt (↑F : Set (Set (List Bool))) (2 ^ (n ^ F.card)) ∧
      CGTD (↑F : Set (Set (List Bool))) = 1 := by
  sorry

theorem regular_tellTale_family (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ∃ F : Finset (Set (List Bool)),
      F.card = 2 ^ ℓ ∧
      (∀ L ∈ F, L.Infinite ∧ ComplexityBarriers.Blocks.DFAAtMost (ℓ + 1) L) ∧
      ITD (↑F : Set (Set (List Bool))) ≤ NCTDPlus (↑F : Set (Set (List Bool))) ∧
      ((F.card - 1 : ℕ) : ℕ∞) ≤ ITD (↑F : Set (Set (List Bool))) ∧
      CGTD (↑F : Set (Set (List Bool))) = 0 ∧
      UniformlyGeneratableAt (↑F : Set (Set (List Bool))) 0 := by
  sorry

end GenLimit.StableCertifiableGeneration
