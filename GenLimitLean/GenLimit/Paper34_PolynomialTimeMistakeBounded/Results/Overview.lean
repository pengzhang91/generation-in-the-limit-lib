import GenLimit.Paper34_PolynomialTimeMistakeBounded.Results.Supporting
import GenLimit.Paper34_PolynomialTimeMistakeBounded.Proofs.SafeGuessBounds
import GenLimit.Paper34_PolynomialTimeMistakeBounded.Proofs.MinCountBound
import GenLimit.Paper34_PolynomialTimeMistakeBounded.Proofs.LowerBounds
import GenLimit.Paper34_PolynomialTimeMistakeBounded.Proofs.ParityAdversary

/-!
# Paper 34: main results (combinatorial content)

Hector Jimenez, Alexander Kozachinskiy and Vicente Opazo,
*Polynomial-Time Mistake-Bounded Language Generation*, arXiv:2606.16077v3.

The paper's positive results say that a family is *polynomial-time* MBLG. Lean
states their combinatorial content: the paper's algorithm, written as a
selection rule (`VersionSpaceGuess`, `MinCountRule`), exists and every
implementation of it makes at most the stated number of mistakes. The running
time of an implementation is dropped. Explicit constants replace `O(·)`.

The lower bounds of Section 9 hold for every generator, with no time bound,
and are stated in full; explicit constants replace `Ω(·)`.

Theorem 3, Lemmas 14, 15, 17, Propositions 18, 22, Corollary 20 and
Definitions 19, 21 concern running time, one-way functions, signatures, the
strong RSA assumption or PAC learning and are not stated (see the statement
table).
-/

namespace GenLimit.PolynomialTimeMistakeBounded.Results

open GenLimit.Generic GenLimit.PolynomialTimeMistakeBounded

universe u

variable {α : Type u}

/-! ## Upper bounds (Sections 4 and 5) -/

/-- Proposition 7 (p. 6), combinatorial core: for conjunctions of literals the
safe-guess rule is realizable and every generator following it makes at most
`n + 1` mistakes (the paper: `O(n)`). -/
theorem proposition_7 (n : ℕ) :
    (∃ G : Generic.Generator (Word n), VersionSpaceGuess (conjunctionFamily n) G) ∧
      ∀ G : Generic.Generator (Word n), VersionSpaceGuess (conjunctionFamily n) G →
        MistakeBoundedOn G (conjunctionFamily n) (n + 1) :=
  ⟨exists_versionSpaceGuess _, fun _ hG =>
    Proofs.versionSpaceGuess_mistakes_le_of_rank hG (fun S => (Proofs.splitPositions S).card) n
      (fun _ _ _ _ _ hST _ => Finset.card_le_card (Proofs.splitPositions_mono hST))
      (fun _ _ _ _ hS _ _ hy => Proofs.card_splitPositions_lt_insert hS hy)
      (fun _ _ S _ _ => Proofs.card_splitPositions_le S)⟩

/-- Proposition 8 (p. 6), combinatorial core: for parities of at least one
variable, every safe-guess generator makes at most `n` mistakes. -/
theorem proposition_8 (n : ℕ) :
    (∃ G : Generic.Generator (Word n), VersionSpaceGuess (parityFamily n) G) ∧
      ∀ G : Generic.Generator (Word n), VersionSpaceGuess (parityFamily n) G →
        MistakeBoundedOn G (parityFamily n) n :=
  ⟨exists_versionSpaceGuess _, fun _ hG => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · intro L hL
      rw [Proofs.parityFamily_zero] at hL
      simp at hL
    · have h := Proofs.versionSpaceGuess_mistakes_le_of_rank hG Proofs.parityRank (n - 1)
        (fun _ _ _ _ _ hST _ => Proofs.parityRank_mono hST)
        (fun _ _ _ _ hS _ _ hy => Proofs.parityRank_lt_insert hS hy)
        (fun _ hL _ _ hSL => by have := Proofs.parityRank_succ_le hL hSL; omega)
      rwa [Nat.sub_add_cancel hn] at h⟩

/-- Proposition 9 (pp. 6–7), combinatorial core: for symmetric functions, every
safe-guess generator makes at most `n + 1` mistakes (one per weight level). -/
theorem proposition_9 (n : ℕ) :
    (∃ G : Generic.Generator (Word n), VersionSpaceGuess (symmetricFamily n) G) ∧
      ∀ G : Generic.Generator (Word n), VersionSpaceGuess (symmetricFamily n) G →
        MistakeBoundedOn G (symmetricFamily n) (n + 1) :=
  ⟨exists_versionSpaceGuess _, fun _ hG =>
    Proofs.versionSpaceGuess_mistakes_le_of_rank hG Proofs.levelRank n
      (fun _ _ _ _ _ hST _ => Proofs.levelRank_mono hST)
      (fun _ _ _ _ hS _ _ hy => Proofs.levelRank_lt_insert hS hy)
      (fun _ _ S _ _ => Proofs.levelRank_le S)⟩

/-- Proposition 10 (p. 7), combinatorial core: for 2-CNFs, every safe-guess
generator makes at most `4n² + 1` mistakes (the paper: `O(n²)`). -/
theorem proposition_10 (n : ℕ) :
    (∃ G : Generic.Generator (Word n), VersionSpaceGuess (twoCNFFamily n) G) ∧
      ∀ G : Generic.Generator (Word n), VersionSpaceGuess (twoCNFFamily n) G →
        MistakeBoundedOn G (twoCNFFamily n) (4 * n ^ 2 + 1) :=
  ⟨exists_versionSpaceGuess _, fun _ hG =>
    Proofs.versionSpaceGuess_mistakes_le_of_rank hG Proofs.clauseRank (4 * n ^ 2)
      (fun _ _ _ _ _ hST _ => Proofs.clauseRank_mono hST)
      (fun _ _ _ _ _ _ _ hy => Proofs.clauseRank_lt_insert hy)
      (fun _ _ S _ _ => Proofs.clauseRank_le S)⟩

/-- Theorem 11 (p. 8), combinatorial core: the algorithm of Theorem 11 is
realizable, and every generator following it makes at most `q (n + 1)`
mistakes on monotone functions with at most `q` maxterms (the paper:
`O(p(n) · n)`). The algorithm does not depend on `q`. -/
theorem theorem_11 :
    (∀ n, ∃ G : Generic.Generator (Word n), MinCountRule G) ∧
      ∀ (n q : ℕ) (G : Generic.Generator (Word n)), MinCountRule G →
        MistakeBoundedOn G (monotoneFamily n q) (q * (n + 1)) :=
  ⟨fun _ => minCountRule_exists, fun _ q _ hG => Proofs.minCountRule_mistakeBoundedOn hG q⟩

/-- Theorem 1 (p. 4), the restatement of Theorem 11 for all lengths at once: the
rule of Theorem 11 is realizable by one generator for all lengths, and every
generator following it makes at most `p(n)(n + 1)` mistakes on monotone
functions with at most `p(n)` maxterms, for every bound `p`. -/
theorem theorem_1 :
    (∃ G : SeqGenerator, ∀ n, MinCountRule (G n)) ∧
      ∀ G : SeqGenerator, (∀ n, MinCountRule (G n)) →
        ∀ p : ℕ → ℕ, MakesAtMostMistakes G (fun n => monotoneFamily n (p n)) (fun n => p n * (n + 1)) :=
  ⟨⟨fun n => (theorem_11.1 n).choose, fun n => (theorem_11.1 n).choose_spec⟩,
    fun G hG p n => theorem_11.2 n (p n) (G n) (hG n)⟩

/-- Corollary 2 (p. 4), combinatorial core: the rule of Theorem 11 is realizable,
and every generator following it makes at most `p(n)(n + 1)` mistakes on
monotone functions computed by decision trees with at most `p(n)` leaves. -/
theorem corollary_2 :
    (∃ G : SeqGenerator, ∀ n, MinCountRule (G n)) ∧
      ∀ G : SeqGenerator, (∀ n, MinCountRule (G n)) →
        ∀ p : ℕ → ℕ, MakesAtMostMistakes G (fun n => decisionTreeMonotoneFamily n (p n))
          (fun n => p n * (n + 1)) :=
  ⟨theorem_1.1, fun G hG p n =>
    mistakeBoundedOn_mono (theorem_1.2 G hG p n) (decisionTreeMonotoneFamily_subset n (p n)) le_rfl⟩

/-! ## Lower bounds (Section 9) -/

/-- Proposition 23 (p. 14): against a `(p, Q)`-rich family every generator makes
`Ω(p ln(Q/p))` mistakes; explicitly at least `(p/2) ln(Q/p)` on some language
of the family. -/
theorem proposition_23 [Fintype α] (F : Generic.LanguageClass α) {p Q : ℕ} (hp : 1 ≤ p)
    (hpQ : p ≤ Q) (hF : IsRich F p Q) (G : Generic.Generator α) :
    ∃ L ∈ F, ∃ x m, ListsExactly x L m ∧
      (p : ℝ) / 2 * Real.log ((Q : ℝ) / p) ≤ mistakes G L x m := by
  obtain ⟨L, hL, x, m, hx, hb⟩ := proposition_23_harmonic F hpQ hF G
  refine ⟨L, hL, x, m, hx, le_trans ?_ hb⟩
  have h := harmonic_tail_ge_half_log hp hpQ
  calc (p : ℝ) / 2 * Real.log ((Q : ℝ) / p) = p * (Real.log ((Q : ℝ) / p) / 2) := by ring
    _ ≤ p * ∑ j ∈ Finset.Ioc p Q, (1 : ℝ) / j := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg p)

/-- Corollary 24 a (p. 15): every generator makes at least `(n - 1)/4` mistakes on
some conjunction of variables (the paper: `Ω(n)`). -/
theorem corollary_24_a (n : ℕ) (G : Generic.Generator (Word n)) :
    ∃ L ∈ monotoneConjunctionFamily n, ∃ x m, ListsExactly x L m ∧ n ≤ 4 * mistakes G L x m + 1 :=
  Proofs.exists_play_le_four_mul_mistakes _ (isRich_monotoneConjunctionFamily n (n / 2)) G

/-- Corollary 24 b (p. 15): for a polynomially bounded `p`, every generator makes
`Ω(n p(n))` mistakes on monotone functions with at most `p(n)` maxterms. -/
theorem corollary_24_b (p : ℕ → ℕ) (hp : ∃ C k : ℕ, ∀ n, p n ≤ C * (n + 1) ^ k) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n, N ≤ n → ∀ G : Generic.Generator (Word n),
      ∃ L ∈ monotoneFamily n (p n), ∃ x m, ListsExactly x L m ∧
        c * n * p n ≤ mistakes G L x m :=
  Proofs.corollary_24_b_proof p hp

/-- Corollary 24 c (p. 15): every generator makes at least `(n - 1)/4` mistakes on
some symmetric function (the paper: `Ω(n)`). -/
theorem corollary_24_c (n : ℕ) (G : Generic.Generator (Word n)) :
    ∃ L ∈ symmetricFamily n, ∃ x m, ListsExactly x L m ∧ n ≤ 4 * mistakes G L x m + 1 := by
  obtain ⟨L, hL, x, m, hx, hb⟩ :=
    Proofs.exists_play_le_four_mul_mistakes _ (isRich_symmetricFamily n ((n + 1) / 2)) G
  exact ⟨L, hL, x, m, hx, by omega⟩

/-- Corollary 24 d (p. 16): every generator makes at least `(C(n,2) - 1)/4`
mistakes on some 2-CNF (the paper: `Ω(n²)`). -/
theorem corollary_24_d (n : ℕ) (G : Generic.Generator (Word n)) :
    ∃ L ∈ twoCNFFamily n, ∃ x m, ListsExactly x L m ∧ n.choose 2 ≤ 4 * mistakes G L x m + 1 :=
  Proofs.exists_play_le_four_mul_mistakes _ (isRich_twoCNFFamily n (n.choose 2 / 2)) G

/-- Corollary 24 e (p. 16): for `n ≥ 1` every generator makes at least `(n - 1)/2`
mistakes on some parity (the paper: `Ω(n)`, via an average of `(n - 1)/2` over a
random target). -/
theorem corollary_24_e (n : ℕ) (hn : 1 ≤ n) (G : Generic.Generator (Word n)) :
    ∃ L ∈ parityFamily n, ∃ x m, ListsExactly x L m ∧ n ≤ 2 * mistakes G L x m + 1 :=
  Proofs.corollary_24_e_proof hn G

/-- Corollary 24 a transfers to the conjunctions of literals of Proposition 7,
which contain the conjunctions of variables; so Proposition 7 is optimal up to
constants. -/
theorem corollary_24_a_literals (n : ℕ) (G : Generic.Generator (Word n)) :
    ∃ L ∈ conjunctionFamily n, ∃ x m, ListsExactly x L m ∧ n ≤ 4 * mistakes G L x m + 1 := by
  obtain ⟨L, ⟨T, rfl⟩, x, m, hx, hb⟩ := corollary_24_a n G
  refine ⟨_, ⟨fun j => if j ∈ T then some true else none, ?_⟩, x, m, hx, hb⟩
  ext y
  simp only [subcube, monotoneConjunction, Set.mem_setOf_eq]
  constructor
  · intro h j hj
    exact h j true (by simp [hj])
  · intro h j b hb
    by_cases hj : j ∈ T
    · simp only [hj, if_true, Option.some.injEq] at hb
      rw [← hb]; exact h j hj
    · simp [hj] at hb

end GenLimit.PolynomialTimeMistakeBounded.Results
