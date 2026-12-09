import GenLimit.Paper48_BeyondAdversarialGeneration.Results.Supporting
import GenLimit.Paper48_BeyondAdversarialGeneration.Proofs.NeutralToActive
import GenLimit.Paper48_BeyondAdversarialGeneration.Proofs.Hierarchy

/-!
# Beyond adversarial generation: main results

Debmalya Panigrahi, Fan Wei and Ian Zhang, *Language Generation Beyond
Adversarial Examples*, arXiv:2612.00881v1 (1 Dec 2026).

* Theorem 1.1: `Adv_NR = Adv_R ⊊ Neu_NR ⊊ Neu_R ⊊ Act_NR ⊊ Act_R = All`,
  proved by Theorems 3.1, 3.2, 3.4, 3.5, 3.6, Corollary 3.7, Theorems 3.8, 3.9.
* Theorem 1.2: the active hierarchy (Theorems 4.1, 4.2).
* Theorem 1.3: the neutral hierarchy (Theorems 5.1, 5.2).
* Appendix results: active identification (Theorem C.2) and density of active
  generation (Theorems D.2, D.3).

Conventions: see `Definitions`. Separations are stated over the universe `ℕ`;
when the separation concerns the neutral model on both sides it uses the
natural order `natOrder`. Inclusions are stated for every universe and every
global ordering.
-/

namespace GenLimit.BeyondAdversarialGeneration.Results

open GenLimit.BeyondAdversarialGeneration

universe u

variable {α : Type u}

/-! ## Section 3: comparison between the frameworks -/

/-- Theorem 3.1 (p. 6). Every collection of infinite languages over a
countable universe, possibly uncountable, is actively generatable in the limit
with repetition. -/
theorem theorem_3_1 [Countable α] [Infinite α] (C : Generic.LanguageClass α) (hU : Generic.UUS C) :
    ActivelyGeneratable .R C :=
  Proofs.theorem_3_1_proof C hU

/-- Theorem 3.2 (p. 7). Some collection is not actively generatable in the
limit without repetition (the witness is all infinite subsets of `ℕ`). -/
theorem theorem_3_2 :
    ∃ C : Generic.LanguageClass ℕ, Generic.UUS C ∧ ¬ ActivelyGeneratable .NR C :=
  ⟨allInfinite, fun _ h => h, theorem_3_2_witness⟩

/-- Theorem 3.4 (p. 10). Neutral generation in the limit with repetition, for
any global ordering, implies active `1`-generation without repetition. -/
theorem theorem_3_4 (ord : GlobalOrder α) (C : Generic.LanguageClass α) (hU : Generic.UUS C)
    (h : NeutrallyGeneratable .R ord C) : ActivelyKGeneratable .NR 1 C :=
  Proofs.theorem_3_4_proof ord C hU h

/-- Theorem 3.5 (p. 11). Some collection is neutrally `1`-generatable with
repetition but not neutrally generatable in the limit without repetition. -/
theorem theorem_3_5 :
    ∃ C : Generic.LanguageClass ℕ, Generic.UUS C ∧
      NeutrallyKGeneratable .R natOrder 1 C ∧ ¬ NeutrallyGeneratable .NR natOrder C :=
  ⟨hashClass, theorem_3_5_witness⟩

/-- Theorem 3.6 (p. 12). Neutral generatability in the limit with repetition
is closed under countable unions over one universe and one global ordering. -/
theorem theorem_3_6 (ord : GlobalOrder α) (C : ℕ → Generic.LanguageClass α)
    (h : ∀ i, NeutrallyGeneratable .R ord (C i)) :
    NeutrallyGeneratable .R ord (⋃ i, C i) :=
  Proofs.theorem_3_6_proof ord C h

/-- Corollary 3.7 (p. 13). The same closure without repetition. -/
theorem corollary_3_7 (ord : GlobalOrder α) (C : ℕ → Generic.LanguageClass α)
    (h : ∀ i, NeutrallyGeneratable .NR ord (C i)) :
    NeutrallyGeneratable .NR ord (⋃ i, C i) :=
  Proofs.corollary_3_7_proof ord C h

/-- Claim after Corollary 3.7 (p. 14): neutral generatability (with or
without repetition) is closed under finite unions. Derived from Theorem 3.6
and Corollary 3.7. -/
theorem neutrallyGeneratable_union (r : Rep) (ord : GlobalOrder α)
    {C₁ C₂ : Generic.LanguageClass α} (h₁ : NeutrallyGeneratable r ord C₁)
    (h₂ : NeutrallyGeneratable r ord C₂) : NeutrallyGeneratable r ord (C₁ ∪ C₂) := by
  have hU : C₁ ∪ C₂ = ⋃ i : ℕ, (if i = 0 then C₁ else C₂) := by
    ext L
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (h | h)
      · exact ⟨0, by simpa using h⟩
      · exact ⟨1, by simpa using h⟩
    · rintro ⟨i, hi⟩
      split_ifs at hi
      · exact Or.inl hi
      · exact Or.inr hi
  have hall : ∀ i : ℕ, NeutrallyGeneratable r ord (if i = 0 then C₁ else C₂) := by
    intro i
    split_ifs
    · exact h₁
    · exact h₂
  rw [hU]
  cases r
  · exact theorem_3_6 ord _ hall
  · exact corollary_3_7 ord _ hall

/-- Theorem 3.8 (p. 14). Some collection is neutrally generatable in the limit
without repetition, for every global ordering, but is not adversarially
generatable in the limit even with repetition. -/
theorem theorem_3_8 :
    ∃ C : Generic.LanguageClass ℕ, Generic.UUS C ∧
      (∀ ord : GlobalOrder ℕ, NeutrallyGeneratable .NR ord C) ∧
      ¬ AdversariallyGeneratable .R C :=
  Proofs.theorem_3_8_proof

/-- Theorem 3.9 (p. 15). Adversarial generation in the limit without
repetition is equivalent to adversarial generation with repetition. -/
theorem theorem_3_9 [Countable α] (C : Generic.LanguageClass α) :
    AdversariallyGeneratable .NR C ↔ AdversariallyGeneratable .R C :=
  Proofs.theorem_3_9_proof C

/-! ## Section 4: the active hierarchy -/

/-- Theorem 4.1 (p. 18). For every `k ≥ 2` some collection is actively
`k`-generatable without repetition but not actively `(k - 1)`-generatable
even with repetition. -/
theorem theorem_4_1 (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : Generic.LanguageClass ℕ, Generic.UUS C ∧ C.Nonempty ∧
      ActivelyKGeneratable .NR k C ∧ ¬ ActivelyKGeneratable .R (k - 1) C :=
  Proofs.theorem_4_1_proof k hk

/-- Theorem 4.2 (p. 20). Some collection is actively generatable in the limit
without repetition but is not actively `k`-generatable for any `k`, even with
repetition. -/
theorem theorem_4_2 :
    ∃ C : Generic.LanguageClass ℕ, Generic.UUS C ∧ ActivelyGeneratable .NR C ∧
      ∀ k, ¬ ActivelyKGeneratable .R k C :=
  Proofs.theorem_4_2_proof

/-- Theorem 1.1 (p. 2): `Adv_NR = Adv_R ⊊ Neu_NR ⊊ Neu_R ⊊ Act_NR ⊊ Act_R = All`.
Each inclusion is stated for every universe (and every global ordering), each
strictness by a witness over `ℕ`. Derived from Theorems 3.1–3.9 and 4.1
(`k = 2`), as on pp. 6–15. -/
theorem theorem_1_1 :
    -- `Adv_NR = Adv_R`
    (∀ {α : Type u} [Countable α] (C : Generic.LanguageClass α),
        AdversariallyGeneratable .NR C ↔ AdversariallyGeneratable .R C) ∧
    -- `Adv_R ⊆ Neu_NR`
    (∀ {α : Type u} (ord : GlobalOrder α) (C : Generic.LanguageClass α),
        AdversariallyGeneratable .R C → NeutrallyGeneratable .NR ord C) ∧
    -- `Adv_R ≠ Neu_NR`
    (∃ C : Generic.LanguageClass ℕ, Generic.UUS C ∧
        (∀ ord : GlobalOrder ℕ, NeutrallyGeneratable .NR ord C) ∧
        ¬ AdversariallyGeneratable .R C) ∧
    -- `Neu_NR ⊆ Neu_R`
    (∀ {α : Type u} (ord : GlobalOrder α) (C : Generic.LanguageClass α),
        NeutrallyGeneratable .NR ord C → NeutrallyGeneratable .R ord C) ∧
    -- `Neu_NR ≠ Neu_R`
    (∃ C : Generic.LanguageClass ℕ, Generic.UUS C ∧
        NeutrallyGeneratable .R natOrder C ∧ ¬ NeutrallyGeneratable .NR natOrder C) ∧
    -- `Neu_R ⊆ Act_NR`
    (∀ {α : Type u} (ord : GlobalOrder α) (C : Generic.LanguageClass α), Generic.UUS C →
        NeutrallyGeneratable .R ord C → ActivelyGeneratable .NR C) ∧
    -- `Neu_R ≠ Act_NR`
    (∃ C : Generic.LanguageClass ℕ, Generic.UUS C ∧ ActivelyGeneratable .NR C ∧
        ∀ ord : GlobalOrder ℕ, ¬ NeutrallyGeneratable .R ord C) ∧
    -- `Act_NR ⊆ Act_R`
    (∀ {α : Type u} (C : Generic.LanguageClass α),
        ActivelyGeneratable .NR C → ActivelyGeneratable .R C) ∧
    -- `Act_NR ≠ Act_R`
    (∃ C : Generic.LanguageClass ℕ, Generic.UUS C ∧ ActivelyGeneratable .R C ∧
        ¬ ActivelyGeneratable .NR C) ∧
    -- `Act_R = All`
    (∀ {α : Type u} [Countable α] [Infinite α] (C : Generic.LanguageClass α), Generic.UUS C →
        ActivelyGeneratable .R C) := by
  refine ⟨fun C => theorem_3_9 C, ?_, theorem_3_8, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α ord C h
    haveI : Countable α := ord.injective.countable
    exact neutrallyGeneratable_of_adversarially .NR ord ((theorem_3_9 C).mpr h)
  · intro α ord C h
    exact neutrallyGeneratable_R_of_NR h
  · obtain ⟨C, hU, h1, h2⟩ := theorem_3_5
    exact ⟨C, hU, neutrallyGeneratable_of_K h1, h2⟩
  · intro α ord C hU h
    exact activelyGeneratable_of_K (theorem_3_4 ord C hU h)
  · obtain ⟨C, hU, -, h2, h1⟩ := theorem_4_1 2 le_rfl
    refine ⟨C, hU, activelyGeneratable_of_K h2, fun ord hN => h1 ?_⟩
    exact activelyKGeneratable_R_of_NR (theorem_3_4 ord C hU hN)
  · intro α C h
    exact activelyGeneratable_R_of_NR h
  · obtain ⟨C, hU, h⟩ := theorem_3_2
    exact ⟨C, hU, theorem_3_1 C hU, h⟩
  · intro α _ _ C hU
    exact theorem_3_1 C hU

/-- Theorem 1.2 (p. 2), the active generation hierarchy. -/
theorem theorem_1_2 :
    (∀ k, 2 ≤ k → ∃ C : Generic.LanguageClass ℕ, Generic.UUS C ∧ C.Nonempty ∧
        ActivelyKGeneratable .NR k C ∧ ¬ ActivelyKGeneratable .R (k - 1) C) ∧
    (∃ C : Generic.LanguageClass ℕ, Generic.UUS C ∧ ActivelyGeneratable .NR C ∧
        ∀ k, ¬ ActivelyKGeneratable .R k C) :=
  ⟨theorem_4_1, theorem_4_2⟩

/-! ## Section 5: the neutral hierarchy -/

/-- Theorem 5.1 (p. 21). For every `k ≥ 2` some collection is neutrally
`k`-generatable without repetition but not neutrally `(k - 1)`-generatable
even with repetition (natural order on `ℕ`). -/
theorem theorem_5_1 (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : Generic.LanguageClass ℕ, Generic.UUS C ∧
      NeutrallyKGeneratable .NR natOrder k C ∧ ¬ NeutrallyKGeneratable .R natOrder (k - 1) C :=
  ⟨twoTailClass k, theorem_5_1_witness k hk⟩

/-- Theorem 5.2 (p. 21). Some countable collection is adversarially, hence
neutrally, generatable in the limit without repetition, but is not neutrally
`k`-generatable for any `k`, even with repetition. -/
theorem theorem_5_2 :
    ∃ C : Generic.LanguageClass ℕ, C.Countable ∧ Generic.UUS C ∧
      AdversariallyGeneratable .NR C ∧ NeutrallyGeneratable .NR natOrder C ∧
      ∀ k, ¬ NeutrallyKGeneratable .R natOrder k C :=
  ⟨coSingletonClass, theorem_5_2_witness⟩

/-- Theorem 1.3 (pp. 2–3), the neutral generation hierarchy. -/
theorem theorem_1_3 :
    (∀ k, 2 ≤ k → ∃ C : Generic.LanguageClass ℕ, Generic.UUS C ∧
        NeutrallyKGeneratable .NR natOrder k C ∧
        ¬ NeutrallyKGeneratable .R natOrder (k - 1) C) ∧
    (∃ C : Generic.LanguageClass ℕ, C.Countable ∧ Generic.UUS C ∧
        AdversariallyGeneratable .NR C ∧ NeutrallyGeneratable .NR natOrder C ∧
        ∀ k, ¬ NeutrallyKGeneratable .R natOrder k C) :=
  ⟨theorem_5_1, theorem_5_2⟩

/-! ## Appendices C and D -/

/-- Theorem C.2 (p. 35). Every countable collection, explicitly indexed as
`L₀, L₁, …` (repetitions allowed), is actively `1`-identifiable. -/
theorem theorem_C_2 [Countable α] (F : Generic.LanguageFamily α) (hF : ∀ i, (F i).Infinite) :
    ActivelyKIdentifiable F 1 :=
  Proofs.theorem_C_2_proof F hF

/-- Theorem D.2 (p. 36). Every collection of infinite subsets of `ℕ`, possibly
uncountable, is actively generatable in the limit with lower density `1`. -/
theorem theorem_D_2 (C : Generic.LanguageClass ℕ) (hU : Generic.UUS C) :
    ∃ G : Generic.Generator ℕ, ActivelyGeneratesWithLowerDensity G C 1 :=
  Proofs.theorem_D_2_proof C hU

/-- Theorem D.3 (p. 37). An actively `k`-generatable collection (with
repetition, `k ≥ 1`) is actively `k`-generatable with lower density `1`. -/
theorem theorem_D_3 (k : ℕ) (hk : 1 ≤ k) (C : Generic.LanguageClass ℕ) (hU : Generic.UUS C)
    (h : ActivelyKGeneratable .R k C) :
    ∃ G : Generic.Generator ℕ, ActivelyKGeneratesWithLowerDensity k G C 1 :=
  Proofs.theorem_D_3_proof k hk C hU h

end GenLimit.BeyondAdversarialGeneration.Results
