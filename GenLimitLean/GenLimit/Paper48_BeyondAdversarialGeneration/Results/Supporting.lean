import GenLimit.Paper48_BeyondAdversarialGeneration.Examples
import GenLimit.Support.EnumerationProgress
import GenLimit.Support.FreeSets
import GenLimit.Paper48_BeyondAdversarialGeneration.Proofs.Signalling
import GenLimit.Paper48_BeyondAdversarialGeneration.Proofs.Diagonal
import GenLimit.Paper48_BeyondAdversarialGeneration.Proofs.Blocks
import GenLimit.Paper48_BeyondAdversarialGeneration.Proofs.NeutralWitnesses
import GenLimit.Paper48_BeyondAdversarialGeneration.Proofs.Adversarial
import GenLimit.Paper48_BeyondAdversarialGeneration.Proofs.AppendixB

/-!
# Beyond adversarial generation: supporting results

Panigrahi, Wei and Zhang, *Language Generation Beyond Adversarial Examples*,
arXiv:2612.00881v1.

* The inclusions between the models that the paper uses without a number
  (no-repetition implies repetition; adversarial implies neutral implies
  active; `k`-generation implies `k'`-generation for `k ≤ k'` and implies
  generation in the limit), and the existence and uniqueness of the
  enumeration induced by a global ordering (Definition 2.3).
* The Ramsey-type tools: the infinite hypergraph Ramsey theorem (B.3), the
  Erdős–Hajnal set-mapping theorem quoted in the proof of Lemma 3.3
  ([EH58, Theorem 10]) and Lemma 3.3 itself, all proved (from
  `Support.InfiniteRamsey` and `Support.FreeSets`); and the Erdős–Rado
  canonical Ramsey theorem (B.8), a cited result that is not proved here: it
  is the named proposition `ErdosRado1950`, taken as a hypothesis by
  Lemma B.6 and Theorem B.1 only.
* Proof-level claims with a self-contained statement: the diagonal
  property (1) of Theorem 3.2, Lemma 3.10, Equations (8) and (9) of
  Theorem 4.1.
* The witnesses of the main theorems on their literal universes.
* Appendix B (Theorems B.1, B.2, Lemmas B.4–B.6) and the remark after
  Theorem C.2.

The main results are in `Results.Overview`.
-/

namespace GenLimit.BeyondAdversarialGeneration.Results

open GenLimit.BeyondAdversarialGeneration

universe u v

variable {α : Type u}

/-! ## Inclusions used without a number -/

/-- No-repetition correctness implies correctness. -/
theorem correctIn_R_of_NR {G : Generic.Generator α} {L : Generic.Language α}
    {x : Generic.Stream α} {t : ℕ} (h : CorrectIn .NR G L x t) : CorrectIn .R G L x t :=
  h.1

theorem activelyGeneratable_R_of_NR {C : Generic.LanguageClass α}
    (h : ActivelyGeneratable .NR C) : ActivelyGeneratable .R C := by
  obtain ⟨G, hG⟩ := h
  refine ⟨G, fun L hL => ?_⟩
  obtain ⟨x, hx, T, hT⟩ := hG L hL
  exact ⟨x, hx, T, fun t ht => (hT t ht).1⟩

theorem activelyKGeneratable_R_of_NR {k : ℕ} {C : Generic.LanguageClass α}
    (h : ActivelyKGeneratable .NR k C) : ActivelyKGeneratable .R k C := by
  obtain ⟨G, hG⟩ := h
  refine ⟨G, fun L hL => ?_⟩
  obtain ⟨x, hx, hT⟩ := hG L hL
  exact ⟨x, hx, fun t ht => (hT t ht).1⟩

theorem neutrallyGeneratable_R_of_NR {ord : GlobalOrder α} {C : Generic.LanguageClass α}
    (h : NeutrallyGeneratable .NR ord C) : NeutrallyGeneratable .R ord C := by
  obtain ⟨G, hG⟩ := h
  refine ⟨G, fun L hL x hx => ?_⟩
  obtain ⟨T, hT⟩ := hG L hL x hx
  exact ⟨T, fun t ht => (hT t ht).1⟩

theorem neutrallyKGeneratable_R_of_NR {ord : GlobalOrder α} {k : ℕ}
    {C : Generic.LanguageClass α} (h : NeutrallyKGeneratable .NR ord k C) :
    NeutrallyKGeneratable .R ord k C := by
  obtain ⟨G, hG⟩ := h
  exact ⟨G, fun L hL x hx t ht => (hG L hL x hx t ht).1⟩

theorem adversariallyGeneratable_R_of_NR {C : Generic.LanguageClass α}
    (h : AdversariallyGeneratable .NR C) : AdversariallyGeneratable .R C := by
  obtain ⟨G, hG⟩ := h
  refine ⟨G, fun L hL x hx => ?_⟩
  obtain ⟨T, hT⟩ := hG L hL x hx
  exact ⟨T, fun t ht => (hT t ht).1⟩

/-- Adversarial generation implies neutral generation for every global
ordering: the induced enumeration is one of the enumerations. -/
theorem neutrallyGeneratable_of_adversarially (r : Rep) (ord : GlobalOrder α)
    {C : Generic.LanguageClass α} (h : AdversariallyGeneratable r C) :
    NeutrallyGeneratable r ord C := by
  obtain ⟨G, hG⟩ := h
  exact ⟨G, fun L hL x hx => hG L hL x hx.1⟩

/-- Adversarial generation implies active generation (countable universe,
infinite languages): every target has at least one enumeration. -/
theorem activelyGeneratable_of_adversarially [Countable α] (r : Rep)
    {C : Generic.LanguageClass α} (hU : Generic.UUS C) (h : AdversariallyGeneratable r C) :
    ActivelyGeneratable r C := by
  obtain ⟨G, hG⟩ := h
  refine ⟨G, fun L hL => ?_⟩
  have hx : HallucinationRates.Enumeration (Support.infiniteEnumeration L (hU L hL)) L :=
    ⟨Support.infiniteEnumeration_injective L (hU L hL),
      Support.infiniteEnumeration_presents L (hU L hL)⟩
  exact ⟨_, hx, hG L hL _ hx⟩

/-- Definition 2.3: an infinite language has exactly one enumeration listed
in increasing rank. -/
theorem orderedEnumeration_existsUnique (ord : GlobalOrder α) {L : Generic.Language α}
    (hL : L.Infinite) : ∃! x, IsOrderedEnumeration ord x L := by
  classical
  have hS : (ord '' L).Infinite := hL.image ord.injective.injOn
  have hmem : ∀ k, ∃ a ∈ L, ord a = Nat.nth (· ∈ ord '' L) k := fun k =>
    Nat.nth_mem_of_infinite (p := (· ∈ ord '' L)) hS k
  choose x hxL hxord using hmem
  have hmono : StrictMono (fun n => ord (x n)) := by
    simpa only [hxord] using Nat.nth_strictMono (p := (· ∈ ord '' L)) hS
  have hrange : Set.range (fun n => ord (x n)) = ord '' L := by
    simpa only [hxord] using Nat.range_nth_of_infinite (p := (· ∈ ord '' L)) hS
  refine ⟨x, ⟨⟨fun a b hab => hmono.injective (by simp only [hab]), ?_⟩, hmono⟩, ?_⟩
  · apply Set.Subset.antisymm
    · rintro _ ⟨n, rfl⟩
      exact hxL n
    · intro a ha
      have hra : ord a ∈ Set.range (fun n => ord (x n)) := by
        rw [hrange]
        exact ⟨a, ha, rfl⟩
      obtain ⟨n, hn⟩ := hra
      exact ⟨n, ord.injective hn⟩
  · intro y hy
    have hyP : Set.range y = L := hy.1.2
    have h1 : Set.range (fun n => ord (y n)) = Set.range (fun n => ord (x n)) := by
      rw [hrange, ← hyP]
      ext b
      simp
    have hfun := (StrictMono.range_inj hy.2 hmono).mp h1
    funext n
    exact ord.injective (congrFun hfun n)

/-- Neutral generation implies active generation (infinite languages): the
induced enumeration is one enumeration. -/
theorem activelyGeneratable_of_neutrally (r : Rep) (ord : GlobalOrder α)
    {C : Generic.LanguageClass α} (hU : Generic.UUS C) (h : NeutrallyGeneratable r ord C) :
    ActivelyGeneratable r C := by
  obtain ⟨G, hG⟩ := h
  refine ⟨G, fun L hL => ?_⟩
  obtain ⟨x, hx, -⟩ := orderedEnumeration_existsUnique ord (hU L hL)
  exact ⟨x, hx.1, hG L hL x hx⟩

/-- Active `k`-generation is monotone in `k`. -/
theorem activelyKGeneratable_mono {r : Rep} {k k' : ℕ} (hk : k ≤ k')
    {C : Generic.LanguageClass α} (h : ActivelyKGeneratable r k C) :
    ActivelyKGeneratable r k' C := by
  obtain ⟨G, hG⟩ := h
  refine ⟨G, fun L hL => ?_⟩
  obtain ⟨x, hx, hT⟩ := hG L hL
  exact ⟨x, hx, fun t ht => hT t (hk.trans ht)⟩

/-- Active `k`-generation implies active generation in the limit. -/
theorem activelyGeneratable_of_K {r : Rep} {k : ℕ} {C : Generic.LanguageClass α}
    (h : ActivelyKGeneratable r k C) : ActivelyGeneratable r C := by
  obtain ⟨G, hG⟩ := h
  refine ⟨G, fun L hL => ?_⟩
  obtain ⟨x, hx, hT⟩ := hG L hL
  exact ⟨x, hx, k, hT⟩

/-- Neutral `k`-generation is monotone in `k`. -/
theorem neutrallyKGeneratable_mono {r : Rep} {ord : GlobalOrder α} {k k' : ℕ} (hk : k ≤ k')
    {C : Generic.LanguageClass α} (h : NeutrallyKGeneratable r ord k C) :
    NeutrallyKGeneratable r ord k' C := by
  obtain ⟨G, hG⟩ := h
  exact ⟨G, fun L hL x hx t ht => hG L hL x hx t (hk.trans ht)⟩

/-- Neutral `k`-generation implies neutral generation in the limit. -/
theorem neutrallyGeneratable_of_K {r : Rep} {ord : GlobalOrder α} {k : ℕ}
    {C : Generic.LanguageClass α} (h : NeutrallyKGeneratable r ord k C) :
    NeutrallyGeneratable r ord C := by
  obtain ⟨G, hG⟩ := h
  exact ⟨G, fun L hL x hx => ⟨k, hG L hL x hx⟩⟩

/-- Proof of Theorem 3.9 (p. 15): an adversarial generator may be assumed
never to output a string of its own input. -/
theorem adversarial_fresh_normalization [Infinite α] {G : Generic.Generator α}
    {C : Generic.LanguageClass α} (hG : AdversariallyGenerates .R G C) :
    ∃ G' : Generic.Generator α, AdversariallyGenerates .R G' C ∧
      ∀ t (xs : Fin t → α), G' t xs ∉ Set.range xs := by
  classical
  let fresh : ∀ t, (Fin t → α) → α := fun _ xs =>
    (Infinite.exists_notMem_finset (Finset.univ.image xs)).choose
  have hfresh : ∀ t (xs : Fin t → α), fresh t xs ∉ Set.range xs := by
    rintro t xs ⟨i, hi⟩
    have hmem : xs i ∈ Finset.univ.image xs := Finset.mem_image_of_mem xs (Finset.mem_univ i)
    rw [hi] at hmem
    exact (Infinite.exists_notMem_finset (Finset.univ.image xs)).choose_spec hmem
  refine ⟨fun t xs => if G t xs ∈ Set.range xs then fresh t xs else G t xs, ?_, ?_⟩
  · intro L hL x hx
    obtain ⟨T, hT⟩ := hG L hL x hx
    refine ⟨T, fun t ht => ?_⟩
    obtain ⟨hmem, hnot⟩ := hT t ht
    have hnr : G t (fun i => x i) ∉ Set.range (fun i : Fin t => x i) := by
      rintro ⟨i, hi⟩
      exact hnot (Generic.mem_sample_iff.mpr ⟨i, i.2, hi⟩)
    show Generic.output _ x t ∈ L ∧ Generic.output _ x t ∉ Generic.sample x t
    simp only [Generic.output]
    rw [if_neg hnr]
    exact ⟨hmem, hnot⟩
  · intro t xs
    by_cases h : G t xs ∈ Set.range xs
    · simp only [if_pos h]
      exact hfresh t xs
    · simp only [if_neg h]
      exact h

/-! ## Ramsey-type tools -/

/-- Theorem B.3 (infinite hypergraph Ramsey theorem, [Ram30, Theorem A]).
For finitely many colours on the `n`-subsets of an infinite universe, some
infinite set has all of its `n`-subsets of one colour. -/
theorem theorem_B_3 (U : Type u) [Infinite U] {κ : Type v} [Finite κ] (n : ℕ)
    (χ : Finset U → κ) :
    ∃ T : Set U, T.Infinite ∧ ∃ c : κ, ∀ A : Finset U, A.card = n → ↑A ⊆ T → χ A = c := by
  obtain ⟨T, -, hT, c, hc⟩ := Support.infiniteRamsey n χ (Set.infinite_univ (α := U))
  exact ⟨T, hT, c, hc⟩

/-- [EH58, Theorem 10], quoted in the proof of Lemma 3.3 (p. 8). A set
mapping `Φ` of order `a` with `Φ(A) ∩ A = ∅` and `|Φ(A)| ≤ b` on an infinite
set has an infinite free set `B`: `Φ(A) ∩ B = ∅` for every `a`-subset `A` of
`B`. -/
theorem erdos_hajnal_free_set (V : Type u) [Infinite V] (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (Φ : Finset V → Finset V) (hdisj : ∀ A : Finset V, A.card = a → Disjoint (Φ A) A)
    (hcard : ∀ A : Finset V, A.card = a → (Φ A).card ≤ b) :
    ∃ B : Set V, B.Infinite ∧
      ∀ A : Finset V, A.card = a → ↑A ⊆ B → Disjoint (↑(Φ A) : Set V) B := by
  obtain ⟨B, -, hB, hfree⟩ := Support.exists_infinite_freeSet a b Φ hdisj hcard
    (Set.infinite_univ (α := V))
  exact ⟨B, hB, hfree⟩

/-- Lemma 3.3 (p. 7). Given an infinite `X ⊆ ℕ` and finitely many functions
`g_i` of positive arities `r i`, there is an infinite `Y ⊆ X` such that on
every tuple of distinct elements of `Y`, each `g_i` returns one of its inputs
or an integer outside `Y`. The functions are total on `ℕ^{r i}`; the paper's
domain `X^{r i}_{≠}` is a restriction. -/
theorem lemma_3_3 (X : Set ℕ) (hX : X.Infinite) {ι : Type u} [Finite ι] (r : ι → ℕ)
    (hr : ∀ i, 1 ≤ r i) (g : (i : ι) → (Fin (r i) → ℕ) → ℕ) :
    ∃ Y ⊆ X, Y.Infinite ∧ ∀ i (y : Fin (r i) → ℕ), Function.Injective y → (∀ j, y j ∈ Y) →
      g i y ∉ Y \ Set.range y :=
  Support.exists_infinite_closedOff r g hX

-- Theorem B.8 (the Erdős–Rado canonical Ramsey theorem, [ER50, Theorem I]) is
-- a cited result that is not proved here. It is the named proposition
-- `ErdosRado1950` (in `Examples`, next to `IsCanonicalOn`), and only Lemma B.6
-- and Theorem B.1 below take it as a hypothesis.

/-! ## Proof-level claims of Sections 3 and 4 -/

/-- The diagonal property (1) in the proof of Theorem 3.2 (p. 8), zero-based:
for every generator there are distinct `h₀, h₁, …` such that `G(σ) ≠ h_j` for
every injective sequence `σ` of length `1 ≤ |σ| ≤ 2 (j + 1)` from
`K ∖ {h_j}`, where `K = {h₀, h₁, …}`. -/
theorem theorem_3_2_diagonal (G : Generic.Generator ℕ) :
    ∃ h : ℕ → ℕ, Function.Injective h ∧
      ∀ j (σ : List ℕ), σ.Nodup → (∀ y ∈ σ, y ∈ Set.range h ∧ y ≠ h j) →
        1 ≤ σ.length → σ.length ≤ 2 * (j + 1) → G σ.length σ.get ≠ h j :=
  Proofs.theorem_3_2_diagonal_proof G

/-- Lemma 3.10 (p. 15). If `G` adversarially generates `C` in the limit with
repetition, then for every target `K ∈ C` and enumeration `x` of `K` there are
a finite list `a` of distinct strings of `K` and `m ≥ 1` such that `G(b) ∈ K`
for every list `b` of distinct strings of `K` that properly extends `a` and
contains `x₁, …, x_m` (zero-based `x 0, …, x (m-1)`). -/
theorem lemma_3_10 {G : Generic.Generator α} {C : Generic.LanguageClass α}
    (hG : AdversariallyGenerates .R G C) :
    ∀ K ∈ C, ∀ x, HallucinationRates.Enumeration x K →
      ∃ (a : List α) (m : ℕ), a.Nodup ∧ (∀ y ∈ a, y ∈ K) ∧ 1 ≤ m ∧
        ∀ b : List α, a <+: b → a.length < b.length → b.Nodup → (∀ y ∈ b, y ∈ K) →
          (∀ i, i < m → x i ∈ b) → G b.length b.get ∈ K :=
  Proofs.lemma_3_10_proof hG

/-- Equation (8) in the proof of Theorem 4.1 (p. 18): distinct strings of a
language of `C_k` share at most one integer. -/
theorem theorem_4_1_eq8 (k : ℕ) (hk : 2 ≤ k) :
    ∀ L ∈ blockClass k, ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1 :=
  Proofs.theorem_4_1_eq8_proof k hk

/-- Equation (9) in the proof of Theorem 4.1 (p. 19), with `r = k - 1`: for
every generator `H` on finite sets there is an infinite `M ⊆ ℕ` such that,
whenever the output on an ordered `r`-tuple of distinct `k`-subsets of `M` is
a `k`-set, every element of the output lying in `M` already occurs in an
input. The size condition is automatic on the paper's universe of `k`-sets. -/
theorem theorem_4_1_eq9 (k : ℕ) (hk : 2 ≤ k) (H : Generic.Generator (Finset ℕ)) :
    ∃ M : Set ℕ, M.Infinite ∧
      ∀ A : Fin (k - 1) → Finset ℕ, Function.Injective A →
        (∀ i, (A i).card = k ∧ (↑(A i) : Set ℕ) ⊆ M) → (H (k - 1) A).card = k →
          (↑(H (k - 1) A) : Set ℕ) ∩ M ⊆ ⋃ i, (↑(A i) : Set ℕ) :=
  Proofs.theorem_4_1_eq9_proof k hk H

/-! ## The main witnesses on their literal universes -/

/-- Theorem 3.2's witness: all infinite subsets of `ℕ` are not actively
generatable in the limit without repetition. -/
theorem theorem_3_2_witness : ¬ ActivelyGeneratable .NR allInfinite :=
  Proofs.theorem_3_2_witness_proof

/-- Theorem 3.5's witness (p. 11), with strings coded by their rank in the
paper's order, so that the global ordering is the natural order of `ℕ`. -/
theorem theorem_3_5_witness :
    Generic.UUS hashClass ∧ NeutrallyKGeneratable .R natOrder 1 hashClass ∧
      ¬ NeutrallyGeneratable .NR natOrder hashClass :=
  Proofs.theorem_3_5_witness_proof

/-- Theorem 4.1's witness (p. 18): the block collection `C_k` on finite sets
of positive integers. -/
theorem theorem_4_1_witness (k : ℕ) (hk : 2 ≤ k) :
    Generic.UUS (blockClass k) ∧ (blockClass k).Nonempty ∧
      ActivelyKGeneratable .NR k (blockClass k) ∧
      ¬ ActivelyKGeneratable .R (k - 1) (blockClass k) :=
  Proofs.theorem_4_1_witness_proof k hk

/-- Theorem 4.2's witness (p. 20): the tagged union of the `C_m`, `m ≥ 2`. -/
theorem theorem_4_2_witness :
    Generic.UUS taggedBlockClass ∧ ActivelyGeneratable .NR taggedBlockClass ∧
      ∀ k, ¬ ActivelyKGeneratable .R k taggedBlockClass :=
  Proofs.theorem_4_2_witness_proof

/-- Theorem 5.1's witness (p. 21): `{L₀, L₁}`. -/
theorem theorem_5_1_witness (k : ℕ) (hk : 2 ≤ k) :
    Generic.UUS (twoTailClass k) ∧ NeutrallyKGeneratable .NR natOrder k (twoTailClass k) ∧
      ¬ NeutrallyKGeneratable .R natOrder (k - 1) (twoTailClass k) :=
  Proofs.theorem_5_1_witness_proof k hk

/-- Theorem 5.2's witness (p. 21): `{ℕ ∖ {i} : i ≥ 1}`. -/
theorem theorem_5_2_witness :
    coSingletonClass.Countable ∧ Generic.UUS coSingletonClass ∧
      AdversariallyGeneratable .NR coSingletonClass ∧
      NeutrallyGeneratable .NR natOrder coSingletonClass ∧
      ∀ k, ¬ NeutrallyKGeneratable .R natOrder k coSingletonClass :=
  let h := Proofs.theorem_5_2_witness_proof
  ⟨h.1, h.2.1, h.2.2.1, neutrallyGeneratable_of_adversarially .NR natOrder h.2.2.1, h.2.2.2⟩

/-! ## Appendix B: the original proof of a weaker hierarchy -/

/-- Theorem B.2 (p. 26): all infinite subsets of `ℕ` are not actively
uniformly generatable, even with repetition. -/
theorem theorem_B_2 : ∀ k, ¬ ActivelyKGeneratable .R k allInfinite :=
  Proofs.theorem_B_2_proof

/-- Lemma B.4 (p. 28). If one function of `k` examples is correct at time `k`
on some ordered `k`-tuple of distinct strings of each target, then the
collection is actively `k`-generatable. -/
theorem lemma_B_4 [Countable α] [Infinite α] (k : ℕ) (hk : 1 ≤ k) {C : Generic.LanguageClass α}
    (hU : Generic.UUS C) (g : (Fin k → α) → α)
    (hg : ∀ L ∈ C, ∃ y : Fin k → α, Function.Injective y ∧ (∀ i, y i ∈ L) ∧
      g y ∈ L ∧ g y ∉ Set.range y) :
    ActivelyKGeneratable .R k C :=
  Proofs.lemma_B_4_proof k hk hU g hg

/-- The converse noted before Lemma B.4 (p. 27): active `k`-generation gives
such a function, namely the generator at time `k`. -/
theorem lemma_B_4_converse (k : ℕ) {C : Generic.LanguageClass α}
    (h : ActivelyKGeneratable .R k C) :
    ∃ g : (Fin k → α) → α, ∀ L ∈ C, ∃ y : Fin k → α, Function.Injective y ∧
      (∀ i, y i ∈ L) ∧ g y ∈ L ∧ g y ∉ Set.range y := by
  obtain ⟨G, hG⟩ := h
  refine ⟨G k, fun L hL => ?_⟩
  obtain ⟨x, hx, hT⟩ := hG L hL
  obtain ⟨hmem, hnot⟩ := hT k le_rfl
  refine ⟨fun i => x i, fun i j hij => Fin.ext (hx.1 hij), fun i => ?_, hmem, ?_⟩
  · rw [← hx.2]
    exact Set.mem_range_self _
  · rintro ⟨i, hi⟩
    exact hnot (Generic.mem_sample_iff.mpr ⟨i, i.2, hi⟩)

/-- Lemma B.5 (p. 28): `C_k` is actively `k`-generatable. -/
theorem lemma_B_5 (k : ℕ) (hk : 2 ≤ k) : ActivelyKGeneratable .R k (sumClass k) :=
  Proofs.lemma_B_5_proof k hk

/-- Lemma B.6 (p. 28): `C_k` is not actively `(k - 1)`-generatable. The
paper's proof uses the Erdős–Rado canonical Ramsey theorem (B.8), taken here
as the hypothesis `ErdosRado1950`. -/
theorem lemma_B_6 (hER : ErdosRado1950) (k : ℕ) (hk : 2 ≤ k) :
    ¬ ActivelyKGeneratable .R (k - 1) (sumClass k) :=
  Proofs.lemma_B_6_proof hER k hk

/-- Theorem B.1 (p. 26), assuming the Erdős–Rado canonical Ramsey theorem
(`ErdosRado1950`) through Lemma B.6. -/
theorem theorem_B_1 (hER : ErdosRado1950) (k : ℕ) (hk : 2 ≤ k) :
    Generic.UUS (sumClass k) ∧ ActivelyKGeneratable .R k (sumClass k) ∧
      ¬ ActivelyKGeneratable .R (k - 1) (sumClass k) :=
  ⟨fun _ hL => hL.1, lemma_B_5 k hk, lemma_B_6 hER k hk⟩

/-! ## Appendix C -/

/-- Remark after Theorem C.2 (p. 35): every countable collection is actively
`1`-generatable without repetition. -/
theorem countable_activelyOneGeneratable_NR [Countable α] [Infinite α] {C : Generic.LanguageClass α}
    (hC : C.Countable) (hU : Generic.UUS C) : ActivelyKGeneratable .NR 1 C :=
  Proofs.countable_activelyOneGeneratable_NR_proof hC hU

end GenLimit.BeyondAdversarialGeneration.Results
