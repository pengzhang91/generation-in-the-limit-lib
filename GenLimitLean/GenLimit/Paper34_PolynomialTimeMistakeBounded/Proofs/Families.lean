import GenLimit.Paper34_PolynomialTimeMistakeBounded.Proofs.Plays
import Mathlib.Tactic.Ring

/-!
# Paper 34 proofs: facts about the families of Section 4

Source: Jimenez, Kozachinskiy, Opazo, arXiv:2606.16077v3, Propositions 9, 10,
Lemma 13 and Corollary 24 c.

* Weights are invariant under permutations of the variables, and two words of
  the same weight differ by a permutation (Proposition 9).
* Every weight `i ≤ n` occurs (the piercing words of Corollary 24 c).
* There are `(2n)²` ordered 2-clauses (Proposition 10).
* A 3-CNF is an intersection of between 1 and `(2n)³` disjunctions of 3
  literals (Lemma 13), and over words of length 0 every generator is perfect.
-/

namespace GenLimit.PolynomialTimeMistakeBounded.Proofs

open GenLimit.Generic GenLimit.PolynomialTimeMistakeBounded

variable {n : ℕ}

/-- FA1. Permuting the variables keeps the weight. -/
theorem weight_comp_perm (x : Word n) (σ : Equiv.Perm (Fin n)) : weight (x ∘ σ) = weight x := by
  unfold weight ones
  apply Finset.card_bij (fun j _ => σ j)
  · intro j hj
    simpa using hj
  · intro a _ b _ h
    exact σ.injective h
  · intro j hj
    exact ⟨σ.symm j, by simpa using hj, by simp⟩

/-- FA2. Two words of the same weight differ by a permutation of the variables. -/
theorem exists_perm_of_weight_eq {x y : Word n} (h : weight x = weight y) :
    ∃ σ : Equiv.Perm (Fin n), y = x ∘ σ := by
  classical
  have h1 : Fintype.card {j // y j = true} = Fintype.card {j // x j = true} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact h.symm
  have h2 : Fintype.card {j // ¬ y j = true} = Fintype.card {j // ¬ x j = true} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, h1]
  let e1 := Fintype.equivOfCardEq h1
  let e2 := Fintype.equivOfCardEq h2
  refine ⟨Equiv.subtypeCongr e1 e2, ?_⟩
  funext j
  by_cases hj : y j = true
  · have : (Equiv.subtypeCongr e1 e2) j = (e1 ⟨j, hj⟩ : Fin n) := by
      simp [Equiv.subtypeCongr, hj]
    simp only [Function.comp, this]
    rw [hj]; exact ((e1 ⟨j, hj⟩).2).symm
  · have : (Equiv.subtypeCongr e1 e2) j = (e2 ⟨j, hj⟩ : Fin n) := by
      simp [Equiv.subtypeCongr, hj]
    simp only [Function.comp, this]
    have h3 := (e2 ⟨j, hj⟩).2
    simp only [Bool.not_eq_true] at hj h3
    rw [hj, h3]

/-- FA3. Every weight `i ≤ n` is the weight of some word. -/
theorem exists_word_weight {i : ℕ} (hi : i ≤ n) : ∃ x : Word n, weight x = i := by
  refine ⟨fun j => decide ((j : ℕ) < i), ?_⟩
  unfold weight ones
  have : (Finset.univ.filter fun j : Fin n => (decide ((j : ℕ) < i)) = true).card =
      (Finset.range i).card := by
    apply Finset.card_bij (fun (j : Fin n) _ => (j : ℕ))
    · intro j hj
      simpa using hj
    · intro a _ b _ h
      exact Fin.ext h
    · intro k hk
      rw [Finset.mem_range] at hk
      exact ⟨⟨k, by omega⟩, by simpa using hk, rfl⟩
  rw [this, Finset.card_range]

/-- FA4. There are `(2n)²` ordered 2-clauses. -/
theorem card_clause2 : Fintype.card (Clause2 n) = (2 * n) ^ 2 := by
  simp only [Clause2, Literal, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

/-- FA5. For `n ≥ 1`, a 3-CNF is an intersection of `k` disjunctions of 3
literals with `1 ≤ k ≤ (2n)³` (the empty 3-CNF uses the tautology
`ℓ ∨ ¬ℓ ∨ ℓ`). -/
theorem threeCNFLanguage_eq_iInter (hn : 1 ≤ n) (φ : Finset (Clause3 n)) :
    ∃ k, 0 < k ∧ k ≤ (2 * n) ^ 3 ∧ ∃ D : Fin k → Generic.Language (Word n),
      (∀ j, D j ∈ disjunction3Family n) ∧ threeCNFLanguage φ = ⋂ j, D j := by
  classical
  rcases φ.eq_empty_or_nonempty with rfl | hφ
  · refine ⟨1, by norm_num, ?_, fun _ => {x | Clause3.Holds ((⟨0, hn⟩, true), (⟨0, hn⟩, false), (⟨0, hn⟩, true)) x},
      fun _ => ⟨_, rfl⟩, ?_⟩
    · calc 1 ≤ 2 * n := by omega
        _ ≤ (2 * n) ^ 3 := Nat.le_self_pow (by norm_num) _
    · ext x
      simp only [threeCNFLanguage, Finset.notMem_empty, false_imp_iff, implies_true,
        Set.mem_setOf_eq, Set.mem_iInter, true_iff]
      intro _
      unfold Clause3.Holds Literal.Holds
      cases x ⟨0, hn⟩ <;> simp
  · refine ⟨φ.card, Finset.card_pos.2 hφ, ?_, fun j => {x | Clause3.Holds (φ.equivFin.symm j).1 x},
      fun j => ⟨_, rfl⟩, ?_⟩
    · have h1 : φ.card ≤ Fintype.card (Clause3 n) := Finset.card_le_univ φ
      have h2 : Fintype.card (Clause3 n) = (2 * n) ^ 3 := by
        simp only [Clause3, Literal, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
        ring
      omega
    · ext x
      simp only [threeCNFLanguage, Set.mem_setOf_eq, Set.mem_iInter]
      constructor
      · intro h j
        exact h _ (φ.equivFin.symm j).2
      · intro h c hc
        simpa using h (φ.equivFin ⟨c, hc⟩)

/-- FA6. Over words of length 0 every generator makes no mistakes: the only
nonempty language is the single word, which is output at round 0. -/
theorem mistakeBoundedOn_word_zero (G : Generic.Generator (Word 0))
    (F : Generic.LanguageClass (Word 0)) : MistakeBoundedOn G F 0 := by
  intro L _ x m hx
  have hsub : ∀ a b : Word 0, a = b := fun a b => funext fun j => j.elim0
  refine (mistakes_le_card_filter (fun _ => False) fun i hi _ => ?_).trans (by simp)
  have hi0 : i = 0 := by
    by_contra h
    have := hx.1 (Set.mem_Iio.2 hi) (Set.mem_Iio.2 (show 0 < m by omega)) (hsub _ _)
    omega
  subst hi0
  refine ⟨by rw [hsub (output G x 0) (x 0)]; exact listsExactly_mem hx hi, ?_⟩
  intro h
  obtain ⟨j, hj, -⟩ := mem_sample_iff.mp h
  omega

end GenLimit.PolynomialTimeMistakeBounded.Proofs
