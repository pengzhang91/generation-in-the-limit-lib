import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Proofs.LTTQuotient

/-!
# Paper 47 proofs: Appendix E.1's LTT quotient fails over an infinite alphabet

Blueprint id QC1 (added in step 3). The supporting statement
`Results.lttProfile_quotient` was first frozen for every alphabet type `σ`;
it now assumes `[Fintype σ]`, as the paper does, because over `σ = ℕ` it is
false: for `P = (ε, ε, {(01, = 0)})` and `p = 0` the quotient
`P^p` is "no factor `01` and no leading `1`". Any finite list of profiles
mentions finitely many letters; for a letter `a` outside them the words
`a 1 a¹⁴` (in `P^p`, too long for the exceptional set) and `1 a a¹⁴` (not in
`P^p`) satisfy the same profiles. Over a finite alphabet it holds (one
profile per prefix of length `|P| - 1`, `lttProfile_quotient_of_fintype`);
Corollary 8 uses the local version `exists_quotient_profile`.
-/

namespace GenLimit.SampleComplexityNPF.Proofs

open GenLimit.ComplexityBarriers GenLimit.ComplexityBarriers.LTT
open GenLimit.SampleComplexityNPF
open scoped Classical

/-- QC1: the profile `(ε, ε, {(01, = 0)})` over `ℕ`. -/
def no01 : Profile ℕ := ⟨[], [], [⟨[0, 1], .eq, 0⟩]⟩

theorem no01_size : no01.size = 14 := rfl

theorem occurrences_nil_left {σ : Type*} (w : List σ) : occurrences [] w = w.length + 1 := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    rw [occurrences_snoc, ih]
    simp

theorem occurrences_nil_right {σ : Type*} {u : List σ} (hu : u ≠ []) : occurrences u [] = 0 := by
  simp [occurrences, List.suffix_nil, hu]

theorem not_suffix_snoc_of_not_mem {σ : Type*} {u l : List σ} {a : σ} (hu : u ≠ [])
    (ha : a ∉ u) : ¬ u <:+ l ++ [a] := by
  intro h
  obtain ⟨u', b, rfl⟩ := (List.eq_nil_or_concat u).resolve_left hu
  rw [List.concat_eq_append] at h ha
  obtain ⟨hb, -⟩ := (suffix_snoc (p := u') (w := l) (a := a) (b := b)).mp h
  exact ha (by simp [hb])

theorem occurrences_append_replicate {σ : Type*} {u : List σ} {a : σ} (hu : u ≠ [])
    (ha : a ∉ u) (l : List σ) (k : ℕ) :
    occurrences u (l ++ List.replicate k a) = occurrences u l := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ', ← List.append_assoc, occurrences_snoc, ih,
      if_neg (not_suffix_snoc_of_not_mem hu ha)]
    simp

/-- QC1: `lttProfile_quotient` fails for `σ = ℕ`, `P = (ε, ε, {(01, = 0)})`, `p = 0`. -/
theorem lttProfile_quotient_counterexample :
    ¬ ∃ Qs : List (Profile ℕ), (∀ Q ∈ Qs, Q.size < 2 * no01.size) ∧
      ∃ E : Set (List ℕ), (∀ w ∈ E, w.length < no01.size) ∧
        quotient no01.language [0] = {w | ∃ Q ∈ Qs, w ∈ Q.language} ∪ E := by
  rintro ⟨Qs, -, E, hE, heq⟩
  set Λ : List ℕ := Qs.flatMap (fun Q => Q.front ++ Q.back ++ Q.rules.flatMap (·.word)) with hΛ
  set a := Λ.sum + 2 with hadef
  have haΛ : ∀ x ∈ Λ, x < a := fun x hx => by
    have := List.le_sum_of_mem hx
    omega
  have ha0 : a ≠ 0 := by omega
  have ha1 : a ≠ 1 := by omega
  have h01 : a ∉ [0, 1] := by simp [ha0, ha1]
  set w : List ℕ := [a, 1] ++ List.replicate 14 a with hw
  set w' : List ℕ := [1, a] ++ List.replicate 14 a with hw'
  -- `w` is a continuation, `w'` is not
  have hocc0 : occurrences [0, 1] [0, a, 1] = 0 := by
    have e : [0, a, 1] = ([0] ++ [a]) ++ [1] := rfl
    rw [e, occurrences_snoc, occurrences_snoc, show ([0] : List ℕ) = [] ++ [0] from rfl,
      occurrences_snoc, occurrences_nil_right (by simp)]
    have s1 : ¬ ([0, 1] : List ℕ) <:+ [] ++ [0] := by
      rw [show ([0, 1] : List ℕ) = [0] ++ [1] from rfl, suffix_snoc]
      simp
    have s2 : ¬ ([0, 1] : List ℕ) <:+ [] ++ [0] ++ [a] := by
      rw [show ([0, 1] : List ℕ) = [0] ++ [1] from rfl, suffix_snoc]
      intro h
      exact ha1 h.1.symm
    have s3 : ¬ ([0, 1] : List ℕ) <:+ [] ++ [0] ++ [a] ++ [1] := by
      rw [show ([0, 1] : List ℕ) = [0] ++ [1] from rfl, suffix_snoc, List.append_assoc,
        List.nil_append, show ([0] : List ℕ) = [] ++ [0] from rfl, suffix_snoc]
      intro h
      exact ha0 h.2.1.symm
    simp only [s1, s2, s3, if_false]
  have hmem : w ∈ quotient no01.language [0] := by
    change [0] ++ w ∈ no01.language
    refine ⟨List.nil_prefix, List.nil_suffix, ?_⟩
    intro c hc
    simp only [no01, List.mem_singleton] at hc
    subst hc
    show occurrences [0, 1] ([0, a, 1] ++ List.replicate 14 a) = 0
    rw [occurrences_append_replicate (by simp) h01, hocc0]
  have hnot : w' ∉ quotient no01.language [0] := by
    change ¬ ([0] ++ w' ∈ no01.language)
    rintro ⟨-, -, hr⟩
    have := hr _ List.mem_cons_self
    change occurrences [0, 1] ([0, 1, a] ++ List.replicate 14 a) = 0 at this
    rw [occurrences_append_replicate (by simp) h01,
      show ([0, 1, a] : List ℕ) = [0, 1] ++ [a] from rfl, occurrences_snoc] at this
    have hpos : 0 < occurrences [0, 1] [0, 1] := by
      rw [show ([0, 1] : List ℕ) = [0] ++ [1] from rfl, occurrences_snoc,
        if_pos (List.suffix_refl _)]
      omega
    omega
  rw [heq] at hmem hnot
  rcases hmem with ⟨Q, hQ, hwQ⟩ | hwE
  · apply hnot
    left
    refine ⟨Q, hQ, ?_⟩
    have hlet : ∀ x, x ∈ Q.front ++ Q.back ++ Q.rules.flatMap (·.word) → x < a := fun x hx =>
      haΛ x (List.mem_flatMap.mpr ⟨Q, hQ, hx⟩)
    obtain ⟨hf, hb, hr⟩ := hwQ
    refine ⟨?_, ?_, ?_⟩
    · cases hfr : Q.front with
      | nil => exact List.nil_prefix
      | cons c f =>
        exfalso
        rw [hfr] at hf
        obtain ⟨t, ht⟩ := hf
        have hc : c = a := by simpa [w] using congrArg List.head? ht
        have := hlet c (by simp [hfr])
        omega
    · rcases List.eq_nil_or_concat Q.back with hbn | ⟨b', c, hbc⟩
      · rw [hbn]
        exact List.nil_suffix
      · exfalso
        rw [hbc, List.concat_eq_append] at hb
        have hw2 : w = ([a, 1] ++ List.replicate 13 a) ++ [a] := by
          simp [w, List.replicate_succ']
        rw [hw2, suffix_snoc] at hb
        have := hlet c (by simp [hbc, List.concat_eq_append])
        omega
    · intro c hc
      have hu : ∀ x ∈ c.word, x < a := fun x hx =>
        hlet x (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc, hx⟩))
      have hau : a ∉ c.word := fun h => lt_irrefl a (hu a h)
      have key : occurrences c.word w = occurrences c.word w' := by
        by_cases hu0 : c.word = []
        · rw [hu0, occurrences_nil_left, occurrences_nil_left]
          simp [w, w']
        · have e1 : occurrences c.word w = occurrences c.word [a, 1] :=
            occurrences_append_replicate hu0 hau _ _
          have e2 : occurrences c.word w' = occurrences c.word [1] := by
            have : w' = [1] ++ List.replicate 15 a := by simp [w', List.replicate_succ]
            rw [this]
            exact occurrences_append_replicate hu0 hau _ _
          have o1 : occurrences c.word [a, 1] = if c.word <:+ [a, 1] then 1 else 0 := by
            rw [show ([a, 1] : List ℕ) = ([] ++ [a]) ++ [1] from rfl, occurrences_snoc,
              occurrences_snoc, occurrences_nil_right hu0,
              if_neg (not_suffix_snoc_of_not_mem hu0 hau)]
            simp
          have o2 : occurrences c.word [1] = if c.word <:+ [1] then 1 else 0 := by
            rw [show ([1] : List ℕ) = [] ++ [1] from rfl, occurrences_snoc,
              occurrences_nil_right hu0]
            simp
          have hs : c.word <:+ [a, 1] ↔ c.word <:+ [1] := by
            constructor
            · intro h
              have hl := h.length_le
              simp only [List.length_cons, List.length_nil] at hl
              by_cases h2 : c.word.length = 2
              · exfalso
                have := h.eq_of_length (by simp [h2])
                exact hau (by simp [this])
              · exact List.suffix_of_suffix_length_le h (List.suffix_cons a [1])
                  (by simp; omega)
            · intro h
              exact h.trans (List.suffix_cons a [1])
          rw [e1, e2, o1, o2]
          by_cases h1 : c.word <:+ [1]
          · rw [if_pos (hs.mpr h1), if_pos h1]
          · rw [if_neg (fun h => h1 (hs.mp h)), if_neg h1]
      rw [← key]
      exact hr c hc
  · have := hE w hwE
    rw [no01_size] at this
    simp [w] at this

/-- QC2: the statement of `Results.lttProfile_quotient` without `[Fintype σ]` is false at
`σ = ℕ`. -/
theorem lttProfile_quotient_false :
    ¬ ∀ (P : Profile ℕ) (p : List ℕ), ∃ Qs : List (Profile ℕ), (∀ Q ∈ Qs, Q.size < 2 * P.size) ∧
      ∃ E : Set (List ℕ), (∀ w ∈ E, w.length < P.size) ∧
        quotient P.language p = {w | ∃ Q ∈ Qs, w ∈ Q.language} ∪ E :=
  fun h => lttProfile_quotient_counterexample (h no01 [0])

end GenLimit.SampleComplexityNPF.Proofs
