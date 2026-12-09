import GenLimit.Paper45_PrivateUniformGeneration.NestedBranching
import Mathlib.Data.Rat.Init
import Mathlib.Order.Interval.Set.Basic

/-!
# The example classes of Appendices A, C and D

Wang and Ye (arXiv:2611.00797v1), pp. 30–33.
-/

namespace GenLimit.PrivateUniformGeneration.Examples

open GenLimit.Generic

/-! ## Appendix A -/

/-- Lemma A.1: the open rational intervals `(a, b) ∩ ℚ`, `a < b`, on `X₁ = ℚ`. -/
def intervalClass : LanguageClass ℚ :=
  {L | ∃ a b : ℚ, a < b ∧ L = Set.Ioo a b}

/-- Lemma A.2: `L_n = ({0} × [n]) ∪ ({n} × ℕ)` on `X₂ = ℕ²`, where `[n] = {1, …, n}`. -/
def spineLanguage (n : ℕ) : Language (ℕ × ℕ) :=
  {p | (p.1 = 0 ∧ 1 ≤ p.2 ∧ p.2 ≤ n) ∨ p.1 = n}

/-- Lemma A.2: `C₂ = {L_n : n ≥ 1}`. -/
def spineClass : LanguageClass (ℕ × ℕ) :=
  {L | ∃ n : ℕ, 1 ≤ n ∧ L = spineLanguage n}

/-! ## Appendix C -/

/-- Lemma C.1: `L_i = (ℕ ∖ {i}) × ℕ` on `X = ℕ²`. -/
def omitRowLanguage (i : ℕ) : Language (ℕ × ℕ) := {p | p.1 ≠ i}

/-- Lemma C.1: `C₁ = {L_i : i ∈ ℕ}`. -/
def omitRowClass : LanguageClass (ℕ × ℕ) := Set.range omitRowLanguage

/-- Lemma C.2: `C₂ = {B ∪ F : F ⊆ A finite} ∪ {D}`. -/
def finiteExtensionClass {X : Type*} (A B D : Set X) : LanguageClass X :=
  {L | ∃ F ⊆ A, F.Finite ∧ L = B ∪ F} ∪ {D}

/-! ## Appendix D -/

/-- Lemma D.1: `L_s = {(w, j) : s is a prefix of w}` on `X_q = {0,1}^q × ℕ`. -/
def prefixLanguage (q : ℕ) (s : List Bool) : Language ((Fin q → Bool) × ℕ) :=
  {p | s <+: List.ofFn p.1}

/-- Lemma D.1: `C_bin,q = {L_s : s ∈ {0,1}^{≤ q}}`. -/
def prefixClass (q : ℕ) : LanguageClass ((Fin q → Bool) × ℕ) :=
  {L | ∃ s : List Bool, s.length ≤ q ∧ L = prefixLanguage q s}

/-- Lemma D.2: `L_i = ([k] ∖ {i}) × ℕ` on `X_k = [k] × ℕ`. -/
def omitLanguage (k : ℕ) (i : Fin k) : Language (Fin k × ℕ) := {p | p.1 ≠ i}

/-- Lemma D.2: `C_omit,k = {L_i : i ∈ [k]}`. -/
def omitClass (k : ℕ) : LanguageClass (Fin k × ℕ) := Set.range (omitLanguage k)

end GenLimit.PrivateUniformGeneration.Examples
