import GenLimit.Paper34_PolynomialTimeMistakeBounded.Examples
import GenLimit.Paper34_PolynomialTimeMistakeBounded.Proofs.Plays
import GenLimit.Paper34_PolynomialTimeMistakeBounded.Proofs.Game
import GenLimit.Paper34_PolynomialTimeMistakeBounded.Proofs.Maxterms
import GenLimit.Paper34_PolynomialTimeMistakeBounded.Proofs.Families
import GenLimit.Paper34_PolynomialTimeMistakeBounded.Proofs.ParityAlgebra
import GenLimit.Paper34_PolynomialTimeMistakeBounded.Proofs.KPR
import GenLimit.Paper34_PolynomialTimeMistakeBounded.Proofs.RichAdversary
import GenLimit.Support.CountingEstimates
import GenLimit.Support.PermutationPositions
import GenLimit.Paper34_PolynomialTimeMistakeBounded.Proofs.MinCountExists
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Paper 34: supporting statements

Source: Jimenez, Kozachinskiy, Opazo, arXiv:2606.16077v3.

* elementary facts about plays and mistake bounds;
* the safe-guess rule: correctness off exhausted moments, and the paper's
  description of the version-space core for each family of Section 4;
* Lemma 12 (the game with numbers), the decision-tree count behind
  Corollary 2, and the one-maxterm remark of p. 4;
* Lemma 13 (combinatorial core);
* the combinatorial and number-theoretic steps of the reductions in Sections 6
  and 7 (Lemmas 15 and 17 themselves are not formalizable);
* the cited finite bound of Kleinberg, Peale and Reingold [15] and the
  time-free reading of Definition 6;
* Proposition 23 in the harmonic form its proof gives, the richness claims in
  the proof of Corollary 24, and an explicit form of Corollary 24 b.
-/

namespace GenLimit.PolynomialTimeMistakeBounded.Results

open GenLimit.Generic GenLimit.PolynomialTimeMistakeBounded

universe u

variable {α : Type u} {n : ℕ}

/-! ## Plays and mistake bounds -/

/-- A mistake bound passes to subfamilies and to larger bounds. -/
theorem mistakeBoundedOn_mono {G : Generic.Generator α} {F F' : Generic.LanguageClass α} {e e' : ℕ}
    (h : MistakeBoundedOn G F e) (hF : F' ⊆ F) (he : e ≤ e') : MistakeBoundedOn G F' e' :=
  fun L hL x m hx => (h L (hF hL) x m hx).trans he

/-- A play of length `m` has at most `m` mistakes. -/
theorem mistakes_le (G : Generic.Generator α) (L : Generic.Language α) (x : Generic.Stream α) (m : ℕ) :
    mistakes G L x m ≤ m := by
  unfold mistakes MistakeBounded.mistakeCount
  exact (Finset.card_filter_le _ _).trans (Finset.card_range m).le

/-- A listing of `L` has exactly `|L|` entries. -/
theorem listsExactly_ncard {x : Generic.Stream α} {L : Generic.Language α} {m : ℕ}
    (h : ListsExactly x L m) : L.ncard = m := by
  rw [← h.2, Set.ncard_image_of_injOn h.1, ← Finset.coe_Iio, Set.ncard_coe_finset, Nat.card_Iio]

/-- The common step of Lemmas 15 and 17 (pp. 10, 12): a generator that makes at
most `e < m` mistakes on a play of length `m` outputs a fresh member of the
language within its first `e + 1` rounds. -/
theorem exists_correct_of_mistakes_le {G : Generic.Generator α} {L : Generic.Language α}
    {x : Generic.Stream α} {m e : ℕ} (h : mistakes G L x m ≤ e) (he : e < m) :
    ∃ i ≤ e, Generic.CorrectAt G L x i := by
  classical
  by_contra hne
  push_neg at hne
  have hsub : Finset.range (e + 1) ⊆
      (Finset.range m).filter (fun s => mistakeTrace G L x s = true) := by
    intro i hi
    simp only [Finset.mem_range] at hi
    simp only [Finset.mem_filter, Finset.mem_range, mistakeTrace, decide_eq_true_eq]
    exact ⟨by omega, hne i (by omega)⟩
  have h1 := Finset.card_le_card hsub
  simp only [Finset.card_range] at h1
  have h2 : mistakes G L x m =
      ((Finset.range m).filter (fun s => mistakeTrace G L x s = true)).card := rfl
  omega

/-- The open regime of Lemmas 14–15 and the singleton family of Proposition 22
are trivial without a time bound: when the language is known, outputting an
unseen member of it makes no mistakes. -/
theorem open_regime_zero_mistakes [Nonempty α] (L : Generic.Language α) :
    ∃ G : Generic.Generator α, MistakeBoundedOn G {L} 0 := by
  classical
  refine ⟨fun t xs => if h : ∃ y ∈ L, y ∉ sequenceSample xs then h.choose
    else Classical.arbitrary α, ?_⟩
  intro L' hL' x m hx
  rw [Set.mem_singleton_iff] at hL'
  subst hL'
  have key := Proofs.mistakes_le_card_filter (G := fun t xs =>
      if h : ∃ y ∈ L', y ∉ sequenceSample xs then h.choose else Classical.arbitrary α)
    (L := L') (x := x) (m := m) (fun _ => False) ?_
  · simpa using key
  · intro i hi _
    have hex : ∃ y ∈ L', y ∉ sequenceSample (fun j : Fin i => x j) := by
      rw [sequenceSample_prefix]
      exact ⟨x i, Proofs.listsExactly_mem hx hi, Proofs.listsExactly_not_mem_sample hx hi⟩
    unfold Generic.CorrectAt output
    simp only [dif_pos hex]
    rw [← sequenceSample_prefix]
    exact hex.choose_spec

/-! ## The safe-guess rule (Propositions 7–10) -/

/-- Some generator follows the safe-guess rule. -/
theorem exists_versionSpaceGuess [Nonempty α] (F : Generic.LanguageClass α) :
    ∃ G : Generic.Generator α, VersionSpaceGuess F G := by
  classical
  refine ⟨fun t xs =>
    if h : ∃ y ∈ commonCore F (sequenceSample xs), y ∉ sequenceSample xs then h.choose
    else Classical.arbitrary α, ?_⟩
  intro t xs h
  simp only [dif_pos h]
  exact h.choose_spec

/-- A safe guess is correct: if the core of the seen words has an unseen word,
the output of a safe-guess generator is a fresh member of every language of `F`
containing the seen words. -/
theorem versionSpaceGuess_correctAt {F : Generic.LanguageClass α} {G : Generic.Generator α}
    {L : Generic.Language α} {x : Generic.Stream α} {i : ℕ} (hG : VersionSpaceGuess F G)
    (hL : L ∈ F) (hS : (↑(sample x i) : Set α) ⊆ L)
    (hfree : ∃ y ∈ commonCore F (sample x i), y ∉ sample x i) : Generic.CorrectAt G L x i := by
  have h := hG i (fun j => x j) (by rwa [sequenceSample_prefix])
  rw [sequenceSample_prefix] at h
  exact ⟨commonCore_subset_of_mem_versionSpace ⟨hL, hS⟩ h.1, h.2⟩

open Classical in
/-- A safe-guess generator errs only at exhausted moments, where the core of the
seen words contains no unseen word (the paper's "crucial" situations in
Propositions 7–10). -/
theorem versionSpaceGuess_mistakes_le_exhausted {F : Generic.LanguageClass α}
    {G : Generic.Generator α} {L : Generic.Language α} {x : Generic.Stream α} {m : ℕ}
    (hG : VersionSpaceGuess F G) (hL : L ∈ F) (hx : ListsExactly x L m) :
    mistakes G L x m ≤
      ((Finset.range m).filter fun i => commonCore F (sample x i) ⊆ ↑(sample x i)).card := by
  refine Proofs.mistakes_le_card_filter _ fun i hi hne => ?_
  refine versionSpaceGuess_correctAt hG hL (Proofs.listsExactly_sample_subset hx hi.le) ?_
  by_contra hfree
  push_neg at hfree
  exact hne fun y hy => Finset.mem_coe.2 (hfree y hy)

/-- Proposition 7's search set: the core of the seen words in the conjunction
family is the set of words that agree with all of them wherever they all agree
(for no seen words and `n ≥ 1` it is empty). -/
theorem commonCore_conjunctionFamily (S : Finset (Word n)) :
    commonCore (conjunctionFamily n) S = {y | ∀ j b, (∀ s ∈ S, s j = b) → y j = b} := by
  ext y
  constructor
  · intro hy j b hall
    have hmem := hy (subcube fun i => if i = j then some b else none) ⟨⟨_, rfl⟩, ?_⟩
    · exact hmem j b (by simp)
    · intro s hs i b' hi
      by_cases hij : i = j
      · subst hij
        simp only [if_true, Option.some.injEq] at hi
        rw [← hi]
        exact hall s hs
      · simp [hij] at hi
  · rintro hy L ⟨⟨ρ, rfl⟩, hSL⟩ j b hj
    exact hy j b fun s hs => hSL hs j b hj

/-- Proposition 8's search set: for `n ≥ 1` the core of the seen words in the
parity family is their affine span over `𝔽₂`, the sums of an odd number of
seen words. -/
theorem commonCore_parityFamily (hn : 1 ≤ n) (S : Finset (Word n)) (y : Word n) :
    y ∈ commonCore (parityFamily n) S ↔
      ∃ T ⊆ S, Odd T.card ∧ y = fun j => decide (Odd (T.filter fun s => s j = true).card) := by
  constructor
  · intro hy
    by_contra hno
    obtain ⟨I, c, hI, hS, hyL⟩ := Proofs.exists_parity_separating hn hno
    exact hyL (hy _ ⟨⟨I, c, hI, rfl⟩, hS⟩)
  · rintro ⟨T, hT, hodd, rfl⟩ L ⟨⟨I, c, hI, rfl⟩, hS⟩
    exact Proofs.oddSumWord_mem hS hT hodd

/-- Symmetric functions are the functions of the weight. -/
theorem mem_symmetricFamily_iff (L : Generic.Language (Word n)) :
    L ∈ symmetricFamily n ↔ ∃ W : Set ℕ, L = {x | weight x ∈ W} := by
  constructor
  · intro hL
    refine ⟨{k | ∃ x ∈ L, weight x = k}, ?_⟩
    ext y
    simp only [Set.mem_setOf_eq]
    constructor
    · intro hy
      exact ⟨y, hy, rfl⟩
    · rintro ⟨x, hx, hxy⟩
      obtain ⟨σ, rfl⟩ := Proofs.exists_perm_of_weight_eq hxy
      exact (hL σ x).2 hx
  · rintro ⟨W, rfl⟩ σ x
    simp only [Set.mem_setOf_eq, Proofs.weight_comp_perm]

/-- Proposition 9's search set: the core of the seen words in the symmetric
family is the union of the weight levels they occupy (the connected components
of the swap graph in the paper's proof). -/
theorem commonCore_symmetricFamily (S : Finset (Word n)) :
    commonCore (symmetricFamily n) S = {y | ∃ s ∈ S, weight s = weight y} := by
  ext y
  constructor
  · intro hy
    apply hy
    refine ⟨?_, fun s hs => ⟨s, hs, rfl⟩⟩
    rw [mem_symmetricFamily_iff]
    exact ⟨{k | ∃ s ∈ S, weight s = k}, rfl⟩
  · rintro ⟨s, hs, hsy⟩ L ⟨hL, hSL⟩
    obtain ⟨σ, rfl⟩ := Proofs.exists_perm_of_weight_eq hsy
    exact (hL σ s).2 (hSL hs)

open Classical in
/-- Proposition 10's search set: the core of the seen words in the 2-CNF family is
the set of satisfying assignments of `ϕᵢ`, the conjunction of all 2-clauses
true on every seen word. -/
theorem commonCore_twoCNFFamily (S : Finset (Word n)) :
    commonCore (twoCNFFamily n) S =
      twoCNFLanguage (Finset.univ.filter fun c : Clause2 n => ∀ s ∈ S, c.Holds s) := by
  ext y
  constructor
  · intro hy
    apply hy
    refine ⟨⟨_, rfl⟩, fun s hs c hc => ?_⟩
    simp only [Finset.mem_filter] at hc
    exact hc.2 s hs
  · rintro hy L ⟨⟨φ, rfl⟩, hSL⟩ c hc
    apply hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro s hs
    exact hSL hs c hc

/-! ## Theorem 11, Lemma 12 and Corollary 2 -/

/-- Some generator follows the algorithm of Theorem 11 (defined by recursion on
the length of the history, since the counters refer to earlier outputs). -/
theorem minCountRule_exists : ∃ G : Generic.Generator (Word n), MinCountRule G :=
  ⟨Proofs.minCountGen n, Proofs.minCountGen_rule⟩

/-- Lemma 12 (pp. 8–9): in the game with numbers, the number `pick j + 1` created
at step `j + 1` (one-based) needs at least `2 ^ pick j` steps; equivalently a
number `k ≥ 1` first appears after at least `2^(k-1)` steps. -/
theorem lemma_12 {B : ℕ → Multiset ℕ} {pick : ℕ → ℕ} {s : ℕ} (h : IsGamePlay B pick s)
    {j : ℕ} (hj : j < s) : 2 ^ pick j ≤ j + 1 := by
  have h1 := Proofs.le_gamePotential_of_mem (h.2 j hj).1
  have h2 := Proofs.gamePlay_potential_le h j hj.le
  have h3 : 1 ≤ 2 ^ pick j := Nat.one_le_two_pow
  omega

/-- Lemma 12, board form: a number `k ≥ 1` on the board after `s` steps forces
`s ≥ 2^(k-1)`. -/
theorem lemma_12_board {B : ℕ → Multiset ℕ} {pick : ℕ → ℕ} {s : ℕ} (h : IsGamePlay B pick s)
    {k : ℕ} (hk : k ∈ B s) (hk1 : 1 ≤ k) : 2 ^ (k - 1) ≤ s := by
  have h1 := Proofs.le_gamePotential_of_mem hk
  have h2 := Proofs.gamePlay_potential_le h s le_rfl
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have h3 : 2 ^ (k' + 1) = 2 * 2 ^ k' := by rw [Nat.pow_succ, Nat.mul_comm]
  have h4 : 1 ≤ 2 ^ k' := Nat.one_le_two_pow
  rw [Nat.add_sub_cancel]
  omega

/-- p. 4: a monotone function computed by a decision tree has at most as many
maxterms as the tree has 0-leaves. -/
theorem maxterms_ncard_le_zeroLeaves (T : DecisionTree n)
    (hT : IsUpperSet {x : Word n | T.eval x = true}) :
    (maxterms {x : Word n | T.eval x = true}).ncard ≤ T.zeroLeaves := by
  refine le_trans (le_of_eq (congrArg Set.ncard ?_)) (Proofs.zeroMaximal_ncard_le T Set.univ supClosed_univ)
  ext z
  simp only [maxterms, Maximal, Set.mem_setOf_eq, Set.mem_univ, true_and, true_implies,
    Bool.not_eq_true]
  constructor
  · rintro ⟨hz, hmax⟩
    exact ⟨hz, fun y hy hzy => le_antisymm (hmax hy hzy) hzy⟩
  · rintro ⟨hz, hmax⟩
    refine ⟨hz, ?_⟩
    intro y hy hzy
    exact (hmax y hy hzy).le

theorem zeroLeaves_le_leaves (T : DecisionTree n) : T.zeroLeaves ≤ T.leaves := by
  induction T with
  | leaf b => cases b <;> simp [DecisionTree.zeroLeaves, DecisionTree.leaves]
  | node j t₀ t₁ ih₀ ih₁ =>
      simp only [DecisionTree.zeroLeaves, DecisionTree.leaves]
      omega

/-- Corollary 2's family lies inside Theorem 11's family. -/
theorem decisionTreeMonotoneFamily_subset (n s : ℕ) :
    decisionTreeMonotoneFamily n s ⊆ monotoneFamily n s := by
  rintro L ⟨hup, T, hT, rfl⟩
  exact ⟨hup, (maxterms_ncard_le_zeroLeaves T hup).trans ((zeroLeaves_le_leaves T).trans hT)⟩

/-- p. 4: the monotone functions with exactly one maxterm are the disjunctions of
variables. -/
theorem monotone_one_maxterm_iff (L : Generic.Language (Word n)) :
    (IsUpperSet L ∧ (maxterms L).ncard = 1) ↔ ∃ T : Finset (Fin n), L = variableDisjunction T := by
  constructor
  · rintro ⟨hup, h1⟩
    obtain ⟨u, hu⟩ := Set.ncard_eq_one.mp h1
    exact ⟨_, Proofs.eq_variableDisjunction_of_maxterms hup hu⟩
  · rintro ⟨T, rfl⟩
    exact ⟨Proofs.isUpperSet_variableDisjunction T, by
      rw [Proofs.maxterms_variableDisjunction, Set.ncard_singleton]⟩

/-! ## Lemma 13 (combinatorial core) -/

/-- The argument of Lemma 13: a generator with at most `e` mistakes on `F`, run
unchanged on an intersection of `m ≥ 1` members of `F`, makes at most `m · e`
mistakes. -/
theorem mistakeBoundedOn_iInter [Finite α] {G : Generic.Generator α} {F : Generic.LanguageClass α}
    {e : ℕ} (hG : MistakeBoundedOn G F e) {m : ℕ} (hm : 0 < m) (D : Fin m → Generic.Language α)
    (hD : ∀ j, D j ∈ F) : MistakeBoundedOn G {⋂ j, D j} (m * e) := by
  classical
  intro L hL x mm hx
  rw [Set.mem_singleton_iff] at hL
  subst hL
  have hsub : ∀ j, (⋂ j, D j) ⊆ D j := fun j => Set.iInter_subset _ j
  have hext : ∀ j, ∃ xj : Generic.Stream α, (∀ i < mm, xj i = x i) ∧
      ListsExactly xj (D j) (D j).ncard := fun j =>
    Proofs.exists_listsExactly_extend hx (hsub j)
  choose xj hxj1 hxj2 using hext
  have hmm : ∀ j, mm ≤ (D j).ncard := by
    intro j
    rw [← Results.listsExactly_ncard hx]
    exact Set.ncard_le_ncard (hsub j) (Set.toFinite _)
  have hbound : ∀ j, mistakes G (D j) (xj j) mm ≤ e := fun j =>
    ((Proofs.mistakes_mono G (D j) (xj j) (hmm j)).trans (hG (D j) (hD j) (xj j) _ (hxj2 j)))
  have hout : ∀ j, ∀ i < mm, output G (xj j) i = output G x i := by
    intro j i hi
    unfold output
    congr 1
    funext k
    exact hxj1 j k (by omega)
  have hsamp : ∀ j, ∀ i < mm, sample (xj j) i = sample x i := by
    intro j i hi
    exact sample_eq_of_eq_on_prefix fun k hk => hxj1 j k (by omega)
  rw [Proofs.mistakes_eq_card]
  have hsubset : ((Finset.range mm).filter fun i => ¬ Generic.CorrectAt G (⋂ j, D j) x i) ⊆
      (Finset.univ : Finset (Fin m)).biUnion fun j =>
        (Finset.range mm).filter fun i => ¬ Generic.CorrectAt G (D j) (xj j) i := by
    intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi
    rw [Finset.mem_biUnion]
    unfold Generic.CorrectAt at hi
    by_cases hin : output G x i ∈ ⋂ j, D j
    · have hseen : output G x i ∈ sample x i := by
        by_contra hns; exact hi.2 ⟨hin, hns⟩
      refine ⟨⟨0, hm⟩, Finset.mem_univ _, ?_⟩
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨hi.1, ?_⟩
      unfold Generic.CorrectAt
      rw [hout _ i hi.1, hsamp _ i hi.1]
      exact fun h => h.2 hseen
    · rw [Set.mem_iInter, not_forall] at hin
      obtain ⟨j, hj⟩ := hin
      refine ⟨j, Finset.mem_univ _, ?_⟩
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨hi.1, ?_⟩
      unfold Generic.CorrectAt
      rw [hout _ i hi.1]
      exact fun h => hj h.1
  calc _ ≤ _ := Finset.card_le_card hsubset
    _ ≤ ∑ j : Fin m, ((Finset.range mm).filter fun i => ¬ Generic.CorrectAt G (D j) (xj j) i).card :=
        Finset.card_biUnion_le
    _ = ∑ j : Fin m, mistakes G (D j) (xj j) mm := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Proofs.mistakes_eq_card]
    _ ≤ ∑ _j : Fin m, e := Finset.sum_le_sum fun j _ => hbound j
    _ = m * e := by simp

/-- Lemma 13, combinatorial core: a generator with at most `e` mistakes on
disjunctions of 3 literals makes at most `(2n)³ · e` mistakes on 3-CNFs
(a 3-CNF has at most `(2n)³` distinct clauses). The running time is dropped. -/
theorem lemma_13 (G : Generic.Generator (Word n)) (e : ℕ)
    (hG : MistakeBoundedOn G (disjunction3Family n) e) :
    MistakeBoundedOn G (threeCNFFamily n) ((2 * n) ^ 3 * e) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact mistakeBoundedOn_mono (Proofs.mistakeBoundedOn_word_zero G _) subset_rfl (Nat.zero_le _)
  · rintro L ⟨φ, rfl⟩ x m hx
    obtain ⟨k, hk0, hk, D, hD, hφ⟩ := Proofs.threeCNFLanguage_eq_iInter hn φ
    rw [hφ] at hx ⊢
    exact (mistakeBoundedOn_iInter hG hk0 D hD _ rfl x m hx).trans (Nat.mul_le_mul_right e hk)

/-! ## Number-theoretic steps of Section 7 -/

/-- Shamir's trick (p. 11): from `z^q = x^P` with `gcd(P, q) = 1` one gets a
`q`-th root of `x`, namely `z^α x^β` with `αP + βq = 1`. -/
theorem shamir_trick {M : Type*} [CommGroup M] {x z : M} {q P : ℕ} (hcop : Nat.Coprime P q)
    (h : z ^ q = x ^ P) : ∃ y : M, y ^ q = x := by
  refine ⟨z ^ Nat.gcdA P q * x ^ Nat.gcdB P q, ?_⟩
  have key : ((P : ℤ) * Nat.gcdA P q + q * Nat.gcdB P q) = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, hcop.gcd_eq_one]; simp
  have hz : z ^ (q : ℤ) = x ^ (P : ℤ) := by simpa [zpow_natCast] using h
  calc (z ^ Nat.gcdA P q * x ^ Nat.gcdB P q) ^ q
      = (z ^ Nat.gcdA P q * x ^ Nat.gcdB P q) ^ (q : ℤ) := (zpow_natCast _ q).symm
    _ = (z ^ (q : ℤ)) ^ Nat.gcdA P q * x ^ ((q : ℤ) * Nat.gcdB P q) := by
        rw [mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, mul_comm (Nat.gcdA P q : ℤ),
          mul_comm (Nat.gcdB P q : ℤ)]
    _ = x ^ ((P : ℤ) * Nat.gcdA P q + q * Nat.gcdB P q) := by rw [hz, ← zpow_mul, zpow_add]
    _ = x := by rw [key, zpow_one]

/-- Footnote 1 (p. 12): for `p` coprime to `φ(N)`, `x ↦ x^p` is a permutation of
`ℤ_N^*`. -/
theorem pow_bijective_of_coprime_totient (N : ℕ) [NeZero N] {p : ℕ} (h : Nat.Coprime p N.totient) :
    Function.Bijective fun x : (ZMod N)ˣ => x ^ p := by
  have hc : (Nat.card (ZMod N)ˣ).Coprime p := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    exact h.symm
  exact (powCoprime hc).bijective

/-! ## The cited finite bound and the time-free Definition 6 -/

/-- Kleinberg, Peale and Reingold [15] (cited pp. 2, 4): a finite family of
`s` languages has a generator with at most `⌊log₂ s⌋` mistakes (the paper
quotes `⌈log₂ s⌉`). Over a finite universe every family is finite. Proved in
`Proofs/KPR.lean` from P29's weighted-step algebra
(`MistakeBounded.updated_active_weight_le`). -/
theorem kpr_finite_mistake_bound [Fintype α] [Nonempty α] (F : Generic.LanguageClass α) :
    ∃ G : Generic.Generator α, MistakeBoundedOn G F (Nat.log 2 F.ncard) :=
  ⟨_, Proofs.kprGenerator_mistakeBoundedOn F⟩

/-- p. 3: without a time bound every family of size at most `2^q` has a
generator with at most `q` mistakes. -/
theorem mistakeBoundedOn_of_ncard_le [Fintype α] [Nonempty α] (F : Generic.LanguageClass α) {q : ℕ}
    (hF : F.ncard ≤ 2 ^ q) : ∃ G : Generic.Generator α, MistakeBoundedOn G F q := by
  obtain ⟨G, hG⟩ := kpr_finite_mistake_bound F
  refine ⟨G, mistakeBoundedOn_mono hG subset_rfl ?_⟩
  calc Nat.log 2 F.ncard ≤ Nat.log 2 (2 ^ q) := Nat.log_mono_right hF
    _ = q := Nat.log_pow (by norm_num) q

/-- The time-free reading of Definition 6 is satisfied by every family of size
`2^{poly(n)}`; the paper's notion is entirely about running time. -/
theorem polyMistakeGeneratable_of_hasExpPolySize (F : SeqFamily) (hF : HasExpPolySize F) :
    PolyMistakeGeneratable F := by
  obtain ⟨C, k, hC⟩ := hF
  refine ⟨⟨C, k, hC⟩, fun n => (mistakeBoundedOn_of_ncard_le (F n) (hC n)).choose, C, k, ?_⟩
  intro n
  exact (mistakeBoundedOn_of_ncard_le (F n) (hC n)).choose_spec

/-- There are at most `(2n)³` disjunctions of 3 literals. -/
theorem disjunction3Family_ncard_le (n : ℕ) : (disjunction3Family n).ncard ≤ (2 * n) ^ 3 := by
  unfold disjunction3Family
  rw [← Nat.card_coe_set_eq]
  refine (Finite.card_range_le _).trans ?_
  simp
  ring_nf
  rfl

/-- Remark after Theorem 3 (p. 4): without a time bound, disjunctions of 3
literals have a generator with `O(log n)` mistakes. -/
theorem disjunction3_log_mistakes (n : ℕ) :
    ∃ G : Generic.Generator (Word n), MistakeBoundedOn G (disjunction3Family n) (Nat.log 2 ((2 * n) ^ 3)) := by
  obtain ⟨G, hG⟩ := kpr_finite_mistake_bound (disjunction3Family n)
  exact ⟨G, mistakeBoundedOn_mono hG subset_rfl (Nat.log_mono_right (disjunction3Family_ncard_le n))⟩

/-! ## Proposition 23 and the richness claims of Corollary 24 -/

/-- Proposition 23 in the form its proof gives (pp. 14–15): against a
`(p, Q)`-rich family every generator makes at least
`p (1/(p+1) + ⋯ + 1/Q)` mistakes on some language of the family. -/
theorem proposition_23_harmonic [Fintype α] (F : Generic.LanguageClass α) {p Q : ℕ} (hpQ : p ≤ Q)
    (hF : IsRich F p Q) (G : Generic.Generator α) :
    ∃ L ∈ F, ∃ x m, ListsExactly x L m ∧
      (p : ℝ) * ∑ j ∈ Finset.Ioc p Q, (1 : ℝ) / j ≤ mistakes G L x m := by
  classical
  haveI : Nonempty α := ⟨G 0 Fin.elim0⟩
  obtain ⟨B, hB, hFB⟩ := hF
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · have hp : p = 0 := by omega
    subst hp
    have hmem : (Set.univ : Set α) ∈ F := by
      have := hFB ∅ (by simp)
      simpa using this
    obtain ⟨x, hx⟩ := Proofs.exists_listsExactly (L := (Set.univ : Set α)) (Set.toFinite _)
    exact ⟨_, hmem, x, _, hx, by simp⟩
  by_contra hcon
  push_neg at hcon
  obtain ⟨f, hdep, hfree, hmain⟩ := Proofs.rich_stage_play F hQ hpQ hB hFB G
  set H : ℝ := ∑ j ∈ Finset.Ioc p Q, (1 : ℝ) / j with hH
  let late : ℕ → Equiv.Perm (Fin Q) → Prop := fun i π => Q - p ≤ (π.symm (f i π) : ℕ)
  have hlt : ∀ π : Equiv.Perm (Fin Q),
      (((Finset.range (Q - p)).filter fun i => late i π).card : ℝ) < (p : ℝ) * H := by
    intro π
    obtain ⟨L, hL, x, m, hx, hle⟩ := hmain π
    have h1 := hcon L hL x m hx
    have h2 : ((((Finset.range (Q - p)).filter fun i => late i π).card : ℕ) : ℝ) ≤ (mistakes G L x m : ℝ) :=
      by exact_mod_cast hle
    linarith
  have hsum : ∑ π : Equiv.Perm (Fin Q), (((Finset.range (Q - p)).filter fun i => late i π).card : ℝ) <
      ∑ _π : Equiv.Perm (Fin Q), (p : ℝ) * H :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun π _ => hlt π
  have hN : ∀ i ∈ Finset.range (Q - p),
      (((Finset.univ.filter fun π : Equiv.Perm (Fin Q) => late i π).card : ℕ) : ℝ) =
        (p : ℝ) * Q.factorial * (1 / ((Q - i : ℕ) : ℝ)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have h := Support.PermutationPositions.card_perm_late_mul (Q := Q) (i := i) (p := p) (by omega) (f i)
      (fun π π' h => hdep i π π' h) (fun π l hl => hfree i (by omega) π l hl)
    have hpos : (0 : ℝ) < ((Q - i : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < Q - i)
    have h' : ((Q - i : ℕ) : ℝ) * ((Finset.univ.filter fun π : Equiv.Perm (Fin Q) => late i π).card : ℝ) =
        (p : ℝ) * Q.factorial := by exact_mod_cast h
    field_simp
    linarith
  have hexch : ∑ π : Equiv.Perm (Fin Q), (((Finset.range (Q - p)).filter fun i => late i π).card : ℝ) =
      ∑ i ∈ Finset.range (Q - p), (((Finset.univ.filter fun π : Equiv.Perm (Fin Q) => late i π).card : ℕ) : ℝ) := by
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact Finset.sum_comm
  rw [hexch, Finset.sum_congr rfl hN, ← Finset.mul_sum, Support.CountingEstimates.sum_stages_eq_harmonic_tail hpQ,
    Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at hsum
  nlinarith [hsum]

/-- `1/(p+1) + ⋯ + 1/Q ≥ ln(Q/p) / 2` for `1 ≤ p ≤ Q`. -/
theorem harmonic_tail_ge_half_log {p Q : ℕ} (hp : 1 ≤ p) (hpQ : p ≤ Q) :
    Real.log ((Q : ℝ) / p) / 2 ≤ ∑ j ∈ Finset.Ioc p Q, (1 : ℝ) / j :=
  (Support.CountingEstimates.half_log_le_log_succ_ratio hp hpQ).trans
    (Support.CountingEstimates.log_succ_ratio_le_harmonic_tail hpQ)

/-- `1/(p+1) + ⋯ + 1/Q ≥ (Q - p) / Q`. -/
theorem harmonic_tail_ge_ratio {p Q : ℕ} (hpQ : p ≤ Q) :
    ((Q : ℝ) - p) / Q ≤ ∑ j ∈ Finset.Ioc p Q, (1 : ℝ) / j := by
  rcases Nat.eq_zero_or_pos Q with hQ | hQ
  · subst hQ; simp
  calc ((Q : ℝ) - p) / Q = ∑ j ∈ Finset.Ioc p Q, (1 : ℝ) / Q := by
        rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.cast_sub hpQ]; ring
    _ ≤ ∑ j ∈ Finset.Ioc p Q, (1 : ℝ) / j := by
        apply Finset.sum_le_sum
        intro j hj
        simp only [Finset.mem_Ioc] at hj
        have hj0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
        exact one_div_le_one_div_of_le hj0 (by exact_mod_cast hj.2)

/-- Corollary 24 a, proof (p. 15): conjunctions of variables are `(p, n)`-rich for
every `p`, via the sets `Bᵢ = {x : xᵢ = 1}`. -/
theorem isRich_monotoneConjunctionFamily (n p : ℕ) : IsRich (monotoneConjunctionFamily n) p n := by
  refine ⟨fun i => {x : Word n | x i = true}, ?_, fun T _ => ⟨T, ?_⟩⟩
  · intro i
    refine ⟨fun j => decide (j ≠ i), by simp, fun j hj => by simp [hj]⟩
  · ext x
    simp [monotoneConjunction]

/-- Corollary 24 b, proof (p. 15): with `Q = C(n, ⌊n/2⌋)`, monotone functions with
at most `q` maxterms are `(q, Q)`-rich, via `B_S = {x : x has a 1 in S}` for the
`⌊n/2⌋`-subsets `S`. -/
theorem isRich_monotoneFamily (n q : ℕ) : IsRich (monotoneFamily n q) q (n.choose (n / 2)) := by
  classical
  have hcard : (Finset.powersetCard (n / 2) (Finset.univ : Finset (Fin n))).card = n.choose (n / 2) := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  let e := (Finset.equivFinOfCardEq hcard).symm
  refine ⟨fun j => variableDisjunction (e j).1, ?_, ?_⟩
  · intro i
    have hi := Finset.mem_powersetCard.1 (e i).2
    refine ⟨fun l => decide (l ∉ (e i).1), ?_, ?_⟩
    · rintro ⟨l, hl, h⟩
      simp [hl] at h
    · intro j hj
      have hj' := Finset.mem_powersetCard.1 (e j).2
      have hne : (e j).1 ≠ (e i).1 := fun h => hj (e.injective (Subtype.ext h))
      have : ¬ (e j).1 ⊆ (e i).1 := fun hsub =>
        hne (Finset.eq_of_subset_of_card_le hsub (by rw [hi.2, hj'.2]))
      obtain ⟨l, hl, hli⟩ := Finset.not_subset.1 this
      exact ⟨l, hl, by simp [hli]⟩
  · intro T hT
    have heq : (⋂ j ∈ T, variableDisjunction (e j).1) =
        ⋂ T' ∈ T.image (fun j => (e j).1), variableDisjunction T' := by
      ext x; simp
    rw [heq]
    refine ⟨?_, ?_⟩
    · refine isUpperSet_iInter₂ fun T' _ => Proofs.isUpperSet_variableDisjunction T'
    · exact (Proofs.maxterms_biInter_variableDisjunction_ncard_le _).trans
        (Finset.card_image_le.trans hT.le)

/-- Corollary 24 c, proof (p. 15): symmetric functions are `(p, n+1)`-rich for
every `p`, via `Bᵢ = {x : weight x ≠ i}`. -/
theorem isRich_symmetricFamily (n p : ℕ) : IsRich (symmetricFamily n) p (n + 1) := by
  refine ⟨fun i => {x : Word n | weight x ≠ (i : ℕ)}, ?_, ?_⟩
  · intro i
    obtain ⟨w, hw⟩ := Proofs.exists_word_weight (n := n) (i := (i : ℕ)) (by have := i.2; omega)
    refine ⟨w, by simpa using hw, fun j hj => ?_⟩
    simp only [Set.mem_setOf_eq, hw]
    exact fun h => hj (Fin.ext h.symm)
  · intro T _ σ x
    simp [Proofs.weight_comp_perm]

/-- Corollary 24 d, proof (p. 16): 2-CNFs are `(p, C(n,2))`-rich for every `p`, via
`B_{i,j} = {x : xᵢ ∨ xⱼ}` for `i < j`. -/
theorem isRich_twoCNFFamily (n p : ℕ) : IsRich (twoCNFFamily n) p (n.choose 2) := by
  classical
  have hcard : (Finset.powersetCard 2 (Finset.univ : Finset (Fin n))).card = n.choose 2 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  let e := (Finset.equivFinOfCardEq hcard).symm
  have hcl : ∀ k, ∃ c : Clause2 n, ∀ x : Word n, x ∈ variableDisjunction (e k).1 ↔ c.Holds x := by
    intro k
    have h2 := (Finset.mem_powersetCard.1 (e k).2).2
    obtain ⟨a, b, -, hab⟩ := Finset.card_eq_two.1 h2
    refine ⟨((a, true), (b, true)), fun x => ?_⟩
    simp [variableDisjunction, hab, Clause2.Holds, Literal.Holds]
  choose cl hcl using hcl
  refine ⟨fun j => variableDisjunction (e j).1, ?_, ?_⟩
  · intro i
    have hi := Finset.mem_powersetCard.1 (e i).2
    refine ⟨fun l => decide (l ∉ (e i).1), ?_, ?_⟩
    · rintro ⟨l, hl, h⟩
      simp [hl] at h
    · intro j hj
      have hj' := Finset.mem_powersetCard.1 (e j).2
      have hne : (e j).1 ≠ (e i).1 := fun h => hj (e.injective (Subtype.ext h))
      have : ¬ (e j).1 ⊆ (e i).1 := fun hsub =>
        hne (Finset.eq_of_subset_of_card_le hsub (by rw [hi.2, hj'.2]))
      obtain ⟨l, hl, hli⟩ := Finset.not_subset.1 this
      exact ⟨l, hl, by simp [hli]⟩
  · intro T _
    refine ⟨T.image cl, ?_⟩
    ext x
    simp only [twoCNFLanguage, Finset.mem_image, Set.mem_setOf_eq, Set.mem_iInter]
    constructor
    · rintro h j hj
      exact (hcl j x).2 (h _ ⟨j, hj, rfl⟩)
    · rintro h c ⟨j, hj, rfl⟩
      exact (hcl j x).1 (h j hj)

/-- Corollary 24 b with explicit constants for one length `n`: for
`1 ≤ q ≤ C(n, ⌊n/2⌋)` every generator makes at least
`(q/2) ln(C(n, ⌊n/2⌋)/q)` mistakes on monotone functions with at most `q`
maxterms. -/
theorem corollary_24_b_explicit (n q : ℕ) (hq : 1 ≤ q) (hqQ : q ≤ n.choose (n / 2))
    (G : Generic.Generator (Word n)) :
    ∃ L ∈ monotoneFamily n q, ∃ x m, ListsExactly x L m ∧
      (q : ℝ) / 2 * Real.log ((n.choose (n / 2) : ℝ) / q) ≤ mistakes G L x m := by
  obtain ⟨L, hL, x, m, hx, hb⟩ := proposition_23_harmonic _ hqQ (isRich_monotoneFamily n q) G
  refine ⟨L, hL, x, m, hx, le_trans ?_ hb⟩
  have h := harmonic_tail_ge_half_log hq hqQ
  calc (q : ℝ) / 2 * Real.log ((n.choose (n / 2) : ℝ) / q)
      = q * (Real.log ((n.choose (n / 2) : ℝ) / q) / 2) := by ring
    _ ≤ q * ∑ j ∈ Finset.Ioc q (n.choose (n / 2)), (1 : ℝ) / j :=
        mul_le_mul_of_nonneg_left h (Nat.cast_nonneg q)

end GenLimit.PolynomialTimeMistakeBounded.Results
