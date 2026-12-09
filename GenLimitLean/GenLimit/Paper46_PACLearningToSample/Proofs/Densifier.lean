import GenLimit.Paper46_PACLearningToSample.Proofs.Samples

/-!
# P46 proofs: Theorem 6.12 for the count-first Algorithm 2 (blueprint DN1–DN11)

Union bound: Lemma 6.13 at `(ε/(n+1), δ/4)` for the positives, and per round
`δ/(4n)` each for counting, Claim 3.3 (`β = 8γ`, `η = δ/(8nN⁻)`) and Lemma 6.14
(`c = ½`). The rounds are handled by induction on the number of rounds left
(`alg2Rounds_bad_le`), with the invariant `RoundInv`.
-/

namespace GenLimit.PACLearningToSample.Proofs

open GenLimit.DiscreteIID GenLimit.PACLearningToSample
open scoped ENNReal NNReal

noncomputable section

universe u

variable {α : Type u}

/-- DN1. -/
theorem one_le_alg2NMinus {n sizeC : ℕ} (hn : 1 ≤ n) (hC : 1 ≤ sizeC) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1) : 1 ≤ alg2NMinus n sizeC δ := by
  sorry

/-- DN2. -/
theorem alg2Gamma_pos_le_one {n sizeC : ℕ} (hn : 1 ≤ n) (hC : 1 ≤ sizeC) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1) : 0 < alg2Gamma n sizeC δ ∧ alg2Gamma n sizeC δ ≤ 1 := by
  sorry

/-- DN3. -/
theorem inv_two_pow_le_mass {n : ℕ} (s : Finset (Word n)) (hs : s.Nonempty) :
    (1 / 2 : ℝ) ^ n ≤ mass s := by
  sorry

/-- DN4. -/
theorem interLang_append_singleton [Fintype α] [DecidableEq α] (hs : List (Concept α))
    (h : Concept α) : interLang (hs ++ [h]) = interLang hs ∩ lang h := by
  sorry

/-- DN5: breadth of an intersection, by the union bound. -/
theorem breadth_interLang_ge [Fintype α] [Inhabited α] (L : Finset α) (hs : List (Concept α))
    (ε' : ℝ) (h : ∀ c ∈ hs, 1 - ε' ≤ probability (uniformOn L) {x | c x = true}) :
    1 - hs.length * ε' ≤ probability (uniformOn L) ↑(interLang hs) := by
  sorry

/-- DN6: an ERM output on data that a concept of `C` labels without error
also labels it without error. -/
theorem erm_consistent (C : Set (Concept α)) (erm : List (α × Bool) → Concept α)
    (herm : IsERMOracle C erm) (f : Concept α) (hf : f ∈ C) (S : List (α × Bool))
    (hS : ∀ e ∈ S, f e.1 = e.2) : erm S ∈ C ∧ ∀ e ∈ S, erm S e.1 = e.2 := by
  sorry

/-- The invariant of the corrected rounds with `r` rounds left. -/
def RoundInv {n : ℕ} (C : Set (Concept (Word n))) (Spos : List (Word n)) (r : ℕ)
    (hs : List (Concept (Word n))) : Prop :=
  hs ≠ [] ∧ hs.length + r = n + 1 ∧ (∀ h ∈ hs, h ∈ C ∧ ∀ x ∈ Spos, h x = true) ∧
    mass (interLang hs) ≤ (1 / 2 : ℝ) ^ (hs.length - 1)

/-- The success event of Theorem 6.12. -/
def Alg2Good {n : ℕ} (f : Concept (Word n)) (ε γ : ℝ) (hs : List (Concept (Word n))) : Prop :=
  hs.length ≤ n + 1 ∧ 1 - ε ≤ probability (uniformOn (lang f)) ↑(interLang hs) ∧
    mass (interLang hs) ≤ mass (lang f) / γ

/-- DN7: one round's negatives are good (Claim 3.3 and Lemma 6.14) except with
probability `δ/(2n)`, when `⋂ hs` is large. -/
theorem round_negatives_bad_le {n : ℕ} (hn : 1 ≤ n) (C : Set (Concept (Word n)))
    (O : DensifierOracles (Word n)) (hgen : IsApproxGeneratorForIntersections C n O.gen)
    (x₀ : Word n) (f : Concept (Word n)) (hf : f ∈ C) (hne : (lang f).Nonempty) (δ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hs : List (Concept (Word n))) (hsne : hs ≠ [])
    (hslen : hs.length ≤ n) (hsC : ∀ h ∈ hs, h ∈ C)
    (hlarge : mass (lang f) / (8 * alg2Gamma n C.ncard δ) ≤ mass (interLang hs)) :
    probability
      (samples (genDraw O x₀ hs (δ / (8 * n * alg2NMinus n C.ncard δ))) (alg2NMinus n C.ncard δ))
      {Sneg | ¬ ((∀ x ∈ Sneg, x ∉ lang f) ∧ ∀ c ∈ C, (∀ x ∈ Sneg, c x = false) →
        mass ((interLang hs).filter fun x => c x = true) ≤ (1 / 2) * mass (interLang hs))} ≤
      δ / (2 * n) := by
  sorry

/-- DN8: the rounds fail with probability at most `r · 3δ/(4n)`. -/
theorem alg2Rounds_bad_le {n : ℕ} (hn : 1 ≤ n) (C : Set (Concept (Word n)))
    (O : DensifierOracles (Word n)) (herm : IsERMOracle C O.erm)
    (hgen : IsApproxGeneratorForIntersections C n O.gen)
    (hcount : IsApproxCounterForIntersections C n O.count) (x₀ : Word n)
    (f : Concept (Word n)) (hf : f ∈ C) (hne : (lang f).Nonempty)
    (ε δ αhat : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hα : mass (lang f) ≤ αhat) (hα' : αhat ≤ (1 + ε) * mass (lang f)) (Spos : List (Word n))
    (hSposL : ∀ x ∈ Spos, f x = true)
    (hSpos : ∀ c ∈ C, (∀ x ∈ Spos, c x = true) →
      1 - ε / (n + 1) ≤ probability (uniformOn (lang f)) {x | c x = true})
    (r : ℕ) (hs : List (Concept (Word n))) (hinv : RoundInv C Spos r hs) :
    probability (alg2Rounds O x₀ n C.ncard ε δ αhat Spos r hs)
      {hs' | ¬ Alg2Good f ε (alg2Gamma n C.ncard δ) hs'} ≤ r * (3 * δ / (4 * n)) := by
  sorry

/-- DN9: the positives are good (Lemma 6.13 at `(ε/(n+1), δ/4)`). -/
theorem positives_bad_le {n : ℕ} (C : Set (Concept (Word n))) (f : Concept (Word n))
    (hne : (lang f).Nonempty) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    probability (samples (uniformOn (lang f)) (alg2NPlus n C.ncard ε δ))
      {Spos | ¬ ∀ c ∈ C, (∀ x ∈ Spos, c x = true) →
        1 - ε / (n + 1) ≤ probability (uniformOn (lang f)) {x | c x = true}} ≤ δ / 4 := by
  sorry

/-- DN10 (`theorem_6_12`). -/
theorem theorem_6_12' {n : ℕ} (hn : 1 ≤ n) (C : Set (Concept (Word n)))
    (O : DensifierOracles (Word n)) (herm : IsERMOracle C O.erm)
    (hgen : IsApproxGeneratorForIntersections C n O.gen)
    (hcount : IsApproxCounterForIntersections C n O.count) (x₀ : Word n)
    (f : Concept (Word n)) (hf : f ∈ C) (hne : (lang f).Nonempty)
    (ε δ αhat : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hα : mass (lang f) ≤ αhat) (hα' : αhat ≤ (1 + ε) * mass (lang f)) :
    1 - δ ≤ probability (algorithm2 O x₀ (uniformOn (lang f)) n C.ncard ε δ αhat)
      {hs | hs.length ≤ n + 1 ∧
        1 - ε ≤ probability (uniformOn (lang f)) ↑(interLang hs) ∧
        mass (interLang hs) ≤ mass (lang f) / alg2Gamma n C.ncard δ} := by
  sorry

end

end GenLimit.PACLearningToSample.Proofs
