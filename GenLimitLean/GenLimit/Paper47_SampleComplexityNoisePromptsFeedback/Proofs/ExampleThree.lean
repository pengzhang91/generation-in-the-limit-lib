import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Proofs.Prompts

/-!
# Paper 47 proofs: Example 3

Blueprint ids X1–X6 (added in step 3). The prompt `1ⁿ#` is read off
uniquely from a word, so `L_par^{pₙ}` is `Aₙ` together with the powers
`aᵏ`, `k > n² + n`, of the given parity. The two quotients meet in `Aₙ`,
which has `n` words, so no threshold works at the prompt `p_{m+1}`.
-/

namespace GenLimit.SampleComplexityNPF.Proofs

open GenLimit.Generic GenLimit.ComplexityBarriers GenLimit.SampleComplexityNPF
open scoped Classical

/-- X1: the three-letter alphabet is countable. -/
instance : Countable ExampleThreeSymbol := by
  refine Function.Injective.countable (f := fun s : ExampleThreeSymbol =>
    match s with
    | .one => (0 : ℕ)
    | .hash => 1
    | .a => 2) ?_
  intro x y h
  cases x <;> cases y <;> first | rfl | (simp at h)

/-- X2: the prompt is determined by the word. -/
theorem prompt_append_inj {n m : ℕ} {x y : List ExampleThreeSymbol}
    (h : exampleThreePrompt n ++ x = exampleThreePrompt m ++ y) : n = m ∧ x = y := by
  unfold exampleThreePrompt at h
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => simpa using h
    | succ m => simp [List.replicate_succ] at h
  | succ n ih =>
    cases m with
    | zero => simp [List.replicate_succ] at h
    | succ m =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨h1, h2⟩ := ih h
      exact ⟨by omega, h2⟩

/-- X3: membership in a quotient of Example 3's languages. -/
theorem mem_exampleThree_quotient (par n : ℕ) (hn : 1 ≤ n) (x : List ExampleThreeSymbol) :
    x ∈ quotient (exampleThreeLanguage par) (exampleThreePrompt n) ↔
      x ∈ exampleThreeBlock n ∨
        ∃ k, n ^ 2 + n < k ∧ k % 2 = par ∧ x = List.replicate k .a := by
  change exampleThreePrompt n ++ x ∈ exampleThreeLanguage par ↔ _
  constructor
  · rintro ⟨m, -, y, hy, h⟩
    obtain ⟨rfl, rfl⟩ := prompt_append_inj hy
    exact h
  · intro h
    exact ⟨n, hn, x, rfl, h⟩

/-- X4: the block `Aₙ` has `n` words. -/
theorem exampleThreeBlock_eq (n : ℕ) :
    exampleThreeBlock n = (fun j => List.replicate j ExampleThreeSymbol.a) ''
      Set.Icc (n ^ 2 + 1) (n ^ 2 + n) := by
  ext x
  simp only [exampleThreeBlock, Set.mem_setOf_eq, Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨j, h1, h2, rfl⟩
    exact ⟨j, ⟨h1, h2⟩, rfl⟩
  · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
    exact ⟨j, h1, h2, rfl⟩

theorem replicate_a_injective :
    Function.Injective fun j => List.replicate j ExampleThreeSymbol.a := by
  intro i j h
  simpa using congrArg List.length h

theorem exampleThreeBlock_ncard (n : ℕ) : (exampleThreeBlock n).ncard = n := by
  rw [exampleThreeBlock_eq, Set.ncard_image_of_injective _ replicate_a_injective,
    ← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
  omega

theorem exampleThreeBlock_finite (n : ℕ) : (exampleThreeBlock n).Finite := by
  rw [exampleThreeBlock_eq]
  exact (Set.finite_Icc _ _).image _

/-- X5: the two quotients meet in `Aₙ`. -/
theorem exampleThree_quotient_inter (n : ℕ) (hn : 1 ≤ n) :
    quotient (exampleThreeLanguage 0) (exampleThreePrompt n) ∩
      quotient (exampleThreeLanguage 1) (exampleThreePrompt n) = exampleThreeBlock n := by
  ext x
  rw [Set.mem_inter_iff, mem_exampleThree_quotient 0 n hn, mem_exampleThree_quotient 1 n hn]
  constructor
  · rintro ⟨h0 | ⟨k, -, hk, rfl⟩, h1 | ⟨k', -, hk', hkk⟩⟩
    · exact h0
    · exact h0
    · exact h1
    · exfalso
      have := congrArg List.length hkk
      simp only [List.length_replicate] at this
      omega
  · intro h
    exact ⟨Or.inl h, Or.inl h⟩

/-- X6: each quotient contains infinitely many powers of `a`. -/
theorem exampleThree_quotient_infinite (par n : ℕ) (hn : 1 ≤ n) (hpar : par < 2) :
    (quotient (exampleThreeLanguage par) (exampleThreePrompt n)).Infinite := by
  let g : ℕ → List ExampleThreeSymbol :=
    fun j => List.replicate (2 * (n ^ 2 + n + j + 1) + par) .a
  have hg : Function.Injective g := by
    intro i j h
    have := congrArg List.length h
    simp only [g, List.length_replicate] at this
    omega
  apply (Set.infinite_range_of_injective hg).mono
  rintro _ ⟨j, rfl⟩
  rw [mem_exampleThree_quotient par n hn]
  right
  refine ⟨_, by omega, by omega, rfl⟩

/-- X7: Example 3, assembled. -/
theorem exampleThree_all :
    exampleThreePrompts.Infinite ∧
      (exampleThreeLanguage 0).Infinite ∧ (exampleThreeLanguage 1).Infinite ∧
      PromptRobust {exampleThreeLanguage 0, exampleThreeLanguage 1} exampleThreePrompts ∧
      (∀ n, 1 ≤ n →
        quotient (exampleThreeLanguage 0) (exampleThreePrompt n) ∩
            quotient (exampleThreeLanguage 1) (exampleThreePrompt n) = exampleThreeBlock n ∧
          (exampleThreeBlock n).ncard = n) ∧
      ¬ PromptedUniformlyGeneratable {exampleThreeLanguage 0, exampleThreeLanguage 1}
        exampleThreePrompts := by
  have hP : ∀ n, 1 ≤ n → exampleThreePrompt n ∈ exampleThreePrompts :=
    fun n hn => ⟨n, hn, rfl⟩
  have hLinf : ∀ par, par < 2 → (exampleThreeLanguage par).Infinite := by
    intro par hpar
    have hq := exampleThree_quotient_infinite par 1 le_rfl hpar
    refine Set.Infinite.mono ?_
      (hq.image (List.append_right_injective (exampleThreePrompt 1)).injOn)
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  have hrob : PromptRobust {exampleThreeLanguage 0, exampleThreeLanguage 1}
      exampleThreePrompts := by
    rintro L hL _ ⟨n, hn, rfl⟩
    rcases hL with rfl | hL
    · exact exampleThree_quotient_infinite 0 n hn (by omega)
    · rw [Set.mem_singleton_iff] at hL
      subst hL
      exact exampleThree_quotient_infinite 1 n hn (by omega)
  refine ⟨?_, hLinf 0 (by omega), hLinf 1 (by omega), hrob,
    fun n hn => ⟨exampleThree_quotient_inter n hn, exampleThreeBlock_ncard n⟩, ?_⟩
  · have hinj : Function.Injective fun n => exampleThreePrompt (n + 1) := by
      intro i j h
      have := congrArg List.length h
      simp only [exampleThreePrompt, List.length_append, List.length_replicate,
        List.length_singleton] at this
      omega
    refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective hinj)
    rintro _ ⟨n, rfl⟩
    exact hP (n + 1) (by omega)
  · rintro ⟨m, hm⟩
    have hp := hP (m + 1) (by omega)
    have hMG := mGeneratable_quotientClass_of_prompted hm hp
      (fun L hL => (hrob L hL _ hp).nonempty)
    have hci : Support.classIntersection
        (quotientClass {exampleThreeLanguage 0, exampleThreeLanguage 1}
          (exampleThreePrompt (m + 1))) = exampleThreeBlock (m + 1) := by
      rw [← exampleThree_quotient_inter (m + 1) (by omega)]
      ext x
      simp only [quotientClass, Support.classIntersection, Set.mem_image, Set.mem_insert_iff,
        Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left, Set.mem_setOf_eq,
        Set.mem_inter_iff]
      constructor
      · intro h
        exact ⟨h _ (Or.inl rfl), h _ (Or.inr rfl)⟩
      · rintro ⟨h0, h1⟩ L (rfl | rfl)
        · exact h0
        · exact h1
    refine intersection_obstruction (H := quotientClass {exampleThreeLanguage 0,
      exampleThreeLanguage 1} (exampleThreePrompt (m + 1))) subset_rfl
      ⟨_, ⟨exampleThreeLanguage 0, by simp, rfl⟩⟩ ?_ ?_ hMG
    · rw [hci]
      exact exampleThreeBlock_finite _
    · rw [hci, exampleThreeBlock_ncard]
      omega

end GenLimit.SampleComplexityNPF.Proofs
