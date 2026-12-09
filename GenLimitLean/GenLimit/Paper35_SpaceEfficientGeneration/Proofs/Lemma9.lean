import GenLimit.Paper35_SpaceEfficientGeneration.Proofs.Automata

/-!
# P35 proofs: Lemma 9

Blueprint ids `L9a`–`L9g`. The proof follows the paper (pp. 21–23) with the
relations `D_i` ("the right languages agree on strings of length at least
`i`") on the disjoint union of the two automata. `D_{i+1}` is determined by
`D_i` one step later, so once two consecutive relations agree the sequence is
constant; the number of classes drops at each strict step, so this happens by
`i = |Q₁| + |Q₂| - 1`.
-/

namespace GenLimit.SpaceEfficientGeneration.Proofs

open GenLimit.SpaceEfficientGeneration
open scoped symmDiff

universe u v

variable {σ : Type u}

/-- L9a. The disjoint-union automaton `M` of the proof (its start state is
irrelevant). -/
def sumDFA {Q₁ Q₂ : Type v} (A : DFA σ Q₁) (B : DFA σ Q₂) : DFA σ (Q₁ ⊕ Q₂) where
  step q a := Sum.elim (fun q => Sum.inl (A.step q a)) (fun q => Sum.inr (B.step q a)) q
  start := Sum.inl A.start
  accept := {q | Sum.elim (fun q => q ∈ A.accept) (fun q => q ∈ B.accept) q}

theorem sumDFA_evalFrom_inl {Q₁ Q₂ : Type v} (A : DFA σ Q₁) (B : DFA σ Q₂) (q : Q₁)
    (x : List σ) : (sumDFA A B).evalFrom (Sum.inl q) x = Sum.inl (A.evalFrom q x) := by
  sorry

theorem sumDFA_evalFrom_inr {Q₁ Q₂ : Type v} (A : DFA σ Q₁) (B : DFA σ Q₂) (q : Q₂)
    (x : List σ) : (sumDFA A B).evalFrom (Sum.inr q) x = Sum.inr (B.evalFrom q x) := by
  sorry

/-- L9b. `D_i`: the right languages of `p` and `q` agree on strings of length
at least `i`. -/
def AgreeFrom {Q : Type v} (M : DFA σ Q) (i : ℕ) (p q : Q) : Prop :=
  ∀ w : List σ, i ≤ w.length → (M.evalFrom p w ∈ M.accept ↔ M.evalFrom q w ∈ M.accept)

theorem agreeFrom_equivalence {Q : Type v} (M : DFA σ Q) (i : ℕ) :
    Equivalence (AgreeFrom M i) := by
  sorry

theorem agreeFrom_mono {Q : Type v} (M : DFA σ Q) {i j : ℕ} (hij : i ≤ j) {p q : Q}
    (h : AgreeFrom M i p q) : AgreeFrom M j p q := by
  sorry

/-- L9c. Recursion (8): `D_{i+1}(p, q)` iff `D_i` holds after every symbol. -/
theorem agreeFrom_succ_iff {Q : Type v} (M : DFA σ Q) (i : ℕ) (p q : Q) :
    AgreeFrom M (i + 1) p q ↔ ∀ a, AgreeFrom M i (M.step p a) (M.step q a) := by
  sorry

/-- L9d. Once `D_{i+1} ⊆ D_i`, every later `D_j` is contained in `D_i`. -/
theorem agreeFrom_stable {Q : Type v} (M : DFA σ Q) {i : ℕ}
    (h : ∀ p q, AgreeFrom M (i + 1) p q → AgreeFrom M i p q) :
    ∀ j, i ≤ j → ∀ p q, AgreeFrom M j p q → AgreeFrom M i p q := by
  sorry

/-- L9e. The relations stabilize by `|Q| - 1` (class counting). -/
theorem agreeFrom_stable_at_card {Q : Type v} [Fintype Q] [Nonempty Q] (M : DFA σ Q) :
    ∀ j p q, AgreeFrom M j p q → AgreeFrom M (Fintype.card Q - 1) p q := by
  sorry

/-- L9f. The bound the proof of Lemma 9 gives: `|Q_A| + |Q_B| - 1`. -/
theorem lemma_9_sharp {Q₁ Q₂ : Type v} [Fintype Q₁] [Fintype Q₂] (A : DFA σ Q₁)
    (B : DFA σ Q₂) (hfin : (langOf A ∆ langOf B).Finite) (x : List σ)
    (hx : Fintype.card Q₁ + Fintype.card Q₂ - 1 ≤ x.length) :
    x ∉ langOf A ∆ langOf B := by
  sorry

/-- L9g. Lemma 9 (pp. 10, 21). -/
theorem lemma_9 {Q₁ Q₂ : Type v} [Fintype Q₁] [Fintype Q₂] (A : DFA σ Q₁) (B : DFA σ Q₂)
    {s : ℕ} (hA : Fintype.card Q₁ ≤ s) (hB : Fintype.card Q₂ ≤ s)
    (hfin : (langOf A ∆ langOf B).Finite) (x : List σ) (hx : 2 * s - 1 ≤ x.length) :
    x ∉ langOf A ∆ langOf B := by
  sorry

end GenLimit.SpaceEfficientGeneration.Proofs
