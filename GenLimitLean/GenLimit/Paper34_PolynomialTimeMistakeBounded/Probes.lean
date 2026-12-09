import GenLimit.Paper34_PolynomialTimeMistakeBounded.Bridges
import Mathlib.Tactic.IntervalCases

/-!
# Paper 34: non-vacuity probes

Small checks, all proved, that the definitions are not vacuous: a generator can
make a mistake, the families contain the expected languages and exclude others,
maxterms are counted as in the paper, richness and pierceability are
satisfiable, the game with numbers has plays, and the bound of Lemma 12 is
attained at its first nontrivial value.
-/

namespace GenLimit.PolynomialTimeMistakeBounded.Probes

open GenLimit.Generic GenLimit.PolynomialTimeMistakeBounded

/-- The constant generator `0` makes one mistake on the language `{1}` of words
of length 1, listed in its only order. -/
theorem constant_generator_errs :
    ListsExactly (fun _ => fun _ => true : Generic.Stream (Word 1)) {fun _ => true} 1 ∧
      mistakes (fun _ _ => fun _ => false : Generic.Generator (Word 1)) {fun _ => true}
        (fun _ => fun _ => true) 1 = 1 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro a ha b hb _
    simp only [Set.mem_Iio] at ha hb
    omega
  · ext y
    simp only [Set.mem_image, Set.mem_Iio, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, -, rfl⟩
      rfl
    · rintro rfl
      exact ⟨0, by norm_num, rfl⟩
  · have hne : (fun _ : Fin 1 => false) ≠ (fun _ => true) := fun h => by
      simpa using congrFun h 0
    classical
    unfold mistakes MistakeBounded.mistakeCount mistakeTrace
    rw [Finset.card_eq_one]
    refine ⟨0, ?_⟩
    ext i
    simp [Generic.CorrectAt, Generic.output, hne]

/-- So a mistake bound of 0 can fail. -/
theorem not_mistakeBoundedOn_zero :
    ¬ MistakeBoundedOn (fun _ _ => fun _ => false : Generic.Generator (Word 1))
      {({fun _ => true} : Generic.Language (Word 1))} 0 := by
  intro h
  have := h _ rfl _ _ constant_generator_errs.1
  rw [constant_generator_errs.2] at this
  omega

/-- The coordinate sets `{x : xᵢ = 1}` are pierceable. -/
theorem coordinates_pierceable (n : ℕ) : Pierceable (fun i : Fin n => {x : Word n | x i = true}) := by
  intro i
  exact ⟨fun j => decide (j ≠ i), by simp, fun j hj => by simp [hj]⟩

/-- A rich family: conjunctions of variables in two variables are `(1, 2)`-rich. -/
theorem conjunctions_rich : IsRich (monotoneConjunctionFamily 2) 1 2 :=
  Results.isRich_monotoneConjunctionFamily 2 1

/-- The constant-1 function belongs to the conjunction, symmetric, 2-CNF and
monotone families; it has no maxterm. -/
theorem univ_mem_families (n : ℕ) :
    Set.univ ∈ conjunctionFamily n ∧ Set.univ ∈ symmetricFamily n ∧
      Set.univ ∈ twoCNFFamily n ∧ Set.univ ∈ monotoneFamily n 0 := by
  refine ⟨⟨fun _ => none, by ext; simp [subcube]⟩, fun σ x => by simp,
    ⟨∅, by ext; simp [twoCNFLanguage]⟩, isUpperSet_univ, by simp [maxterms, Maximal]⟩

/-- The constant-0 function has exactly one maxterm, the all-ones word. -/
theorem maxterms_empty (n : ℕ) :
    maxterms (∅ : Generic.Language (Word n)) = {fun _ => true} := by
  ext x
  simp only [maxterms, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · intro h
    funext j
    have := h.2 (y := fun _ => true) (by simp) (fun i => by simp)
    exact le_antisymm (Bool.le_true _) (this j)
  · rintro rfl
    exact ⟨by simp, fun y _ _ => fun i => by simp⟩

/-- The disjunction of all variables has exactly one maxterm, the all-zeros word
(p. 4: monotone functions with one maxterm are disjunctions of variables). -/
theorem maxterms_disjunction_univ (n : ℕ) :
    maxterms (variableDisjunction (Finset.univ : Finset (Fin n))) = {fun _ => false} := by
  have hout : ∀ y : Word n, y ∉ variableDisjunction Finset.univ ↔ y = fun _ => false := by
    intro y
    simp only [variableDisjunction, Finset.mem_univ, true_and, Set.mem_setOf_eq, not_exists,
      Bool.not_eq_true]
    exact ⟨fun h => funext h, fun h j => by simp [h]⟩
  ext x
  simp only [maxterms, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · intro h
    exact (hout x).1 h.1
  · rintro rfl
    refine ⟨(hout _).2 rfl, fun y hy _ => ?_⟩
    rw [(hout y).1 hy]

/-- A parity: `x₁` is in the family, and the word `1` satisfies it. -/
theorem parity_member :
    parityLanguage ({0} : Finset (Fin 1)) false ∈ parityFamily 1 ∧
      (fun _ : Fin 1 => true) ∈ parityLanguage ({0} : Finset (Fin 1)) false := by
  refine ⟨⟨{0}, false, ⟨0, by simp⟩, rfl⟩, ?_⟩
  show xorOn {0} (fun _ => true) ≠ false
  decide

/-- The language `{10}` is not symmetric. -/
theorem not_symmetric : {x : Word 2 | x 0 = true ∧ x 1 = false} ∉ symmetricFamily 2 := by
  intro h
  have := (h (Equiv.swap 0 1) (fun j => decide (j = 0))).2 ⟨by decide, by decide⟩
  exact absurd this.1 (by decide)

/-- Boards of a two-step play of the game with numbers: `{0, 0}`, `{1}`, `∅`. -/
def tightBoards : ℕ → Multiset ℕ := fun j => if j = 0 then {0, 0} else if j = 1 then {1} else 0

/-- The game has plays, and Lemma 12 is attained at its first nontrivial value: the
number 2 is created at step 2 = 2^(2-1). -/
theorem game_play_tight : IsGamePlay tightBoards (fun j => j) 2 ∧ 2 ^ 1 = 1 + 1 := by
  refine ⟨⟨by decide, ?_⟩, rfl⟩
  intro j hj
  interval_cases j
  · exact ⟨by decide, by decide, {0}, 0, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, {2}, 0, by decide, by decide, by decide, by decide⟩

/-- The decision tree "query `x₁`" computes a monotone function with 2 leaves. -/
theorem decisionTree_member :
    {x : Word 1 | (DecisionTree.node 0 (.leaf false) (.leaf true)).eval x = true}
      ∈ decisionTreeMonotoneFamily 1 2 := by
  refine ⟨?_, _, le_rfl, rfl⟩
  intro x y hxy hx
  simp only [Set.mem_setOf_eq, DecisionTree.eval] at hx ⊢
  have h0 := hxy 0
  cases hx0 : x 0 <;> cases hy0 : y 0 <;> simp_all
  exact absurd h0 (by decide)

end GenLimit.PolynomialTimeMistakeBounded.Probes
