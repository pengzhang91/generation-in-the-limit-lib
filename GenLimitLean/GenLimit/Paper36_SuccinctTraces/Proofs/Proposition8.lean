import GenLimit.Paper36_SuccinctTraces.Proofs.Basic

/-!
# P36 proofs: Proposition 8 (three colors are needed over `{0, 1}`)

Proof (p. 10), for a palette with at most two colors. `L₁ = {ε}` is below the
other four languages and has only `ε`, so `c_{L₁}(ε)` differs from the other
four `c_L(ε)`, which are therefore equal. `L₂ ⊊ L₄, L₅` forces
`c_{L₂}(0) ≠ c_{L₄}(0), c_{L₅}(0)`, so `c_{L₄}(0) = c_{L₅}(0)`; likewise
`c_{L₄}(1) = c_{L₅}(1)` via `L₃`. Then `L₄ ⊊ L₅` has no separating string.
-/

namespace GenLimit.SuccinctTraces

variable {P : Type}

/-- With fewer than three colors, two colors that both differ from a third are
equal. -/
theorem eq_of_ne_of_ne_of_card_lt_three [Fintype P] (hP : Fintype.card P < 3) {a b c : P}
    (ha : a ≠ c) (hb : b ≠ c) : a = b := by
  by_contra hab
  have : 2 < Fintype.card P := Fintype.two_lt_card_iff.mpr ⟨a, b, c, hab, ha, hb⟩
  omega

/-- The strict inclusions among Proposition 8's languages used in the proof
(zero-based: `L₁ … L₅` are indices `0 … 4`). -/
theorem propositionEight_ssubset :
    propositionEightFamily 0 ⊂ propositionEightFamily 1 ∧
      propositionEightFamily 0 ⊂ propositionEightFamily 2 ∧
      propositionEightFamily 0 ⊂ propositionEightFamily 3 ∧
      propositionEightFamily 0 ⊂ propositionEightFamily 4 ∧
      propositionEightFamily 1 ⊂ propositionEightFamily 3 ∧
      propositionEightFamily 1 ⊂ propositionEightFamily 4 ∧
      propositionEightFamily 2 ⊂ propositionEightFamily 3 ∧
      propositionEightFamily 2 ⊂ propositionEightFamily 4 ∧
      propositionEightFamily 3 ⊂ propositionEightFamily 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Set.ssubset_iff_of_subset (by intro x hx; simp_all [propositionEightFamily])).mpr
      ⟨[false], by simp [propositionEightFamily], by simp [propositionEightFamily]⟩
  · exact (Set.ssubset_iff_of_subset (by intro x hx; simp_all [propositionEightFamily])).mpr
      ⟨[true], by simp [propositionEightFamily], by simp [propositionEightFamily]⟩
  · exact (Set.ssubset_iff_of_subset (by intro x hx; simp_all [propositionEightFamily])).mpr
      ⟨[false], by simp [propositionEightFamily], by simp [propositionEightFamily]⟩
  · exact (Set.ssubset_iff_of_subset (by intro x hx; simp_all [propositionEightFamily])).mpr
      ⟨[false], by simp [propositionEightFamily], by simp [propositionEightFamily]⟩
  · exact (Set.ssubset_iff_of_subset (by
        intro x hx; simp only [propositionEightFamily, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx ⊢; tauto)).mpr
      ⟨[true], by simp [propositionEightFamily], by simp [propositionEightFamily]⟩
  · exact (Set.ssubset_iff_of_subset (by
        intro x hx; simp only [propositionEightFamily, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx ⊢; tauto)).mpr
      ⟨[true], by simp [propositionEightFamily], by simp [propositionEightFamily]⟩
  · exact (Set.ssubset_iff_of_subset (by
        intro x hx; simp only [propositionEightFamily, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx ⊢; tauto)).mpr
      ⟨[false], by simp [propositionEightFamily], by simp [propositionEightFamily]⟩
  · exact (Set.ssubset_iff_of_subset (by
        intro x hx; simp only [propositionEightFamily, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx ⊢; tauto)).mpr
      ⟨[false], by simp [propositionEightFamily], by simp [propositionEightFamily]⟩
  · exact (Set.ssubset_iff_of_subset (by
        intro x hx; simp only [propositionEightFamily, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx ⊢; tauto)).mpr
      ⟨[false, true], by simp [propositionEightFamily], by simp [propositionEightFamily]⟩

/-- Proposition 8's argument: a distinguishable scheme on `{L₁, …, L₅}` uses at
least three colors. -/
theorem propositionEight_three_le (P : Type) [Fintype P] (c : ColoringScheme Bool P)
    (h : DistinguishableColoring propositionEightCollection c) : 3 ≤ Fintype.card P := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨h01, h02, h03, h04, h13, h14, h23, h24, h34⟩ := propositionEight_ssubset
  have sep : ∀ i j, propositionEightFamily i ⊂ propositionEightFamily j →
      ∃ x ∈ propositionEightFamily i, trace (c (propositionEightFamily i)) x ≠
        trace (c (propositionEightFamily j)) x :=
    fun i j hij => h _ (Set.mem_range_self i) _ (Set.mem_range_self j) hij
  -- `L₁ = {ε}` is separated from every larger language at `ε`
  have e0 : ∀ j, propositionEightFamily 0 ⊂ propositionEightFamily j →
      c (propositionEightFamily 0) [] ≠ c (propositionEightFamily j) [] := by
    intro j hj he
    obtain ⟨x, hx, hne⟩ := sep 0 j hj
    have hx' : x = [] := by simpa [propositionEightFamily] using hx
    subst hx'
    exact hne (by simp [trace, he])
  have q13 := eq_of_ne_of_ne_of_card_lt_three hlt (e0 1 h01).symm (e0 3 h03).symm
  have q14 := eq_of_ne_of_ne_of_card_lt_three hlt (e0 1 h01).symm (e0 4 h04).symm
  have q23 := eq_of_ne_of_ne_of_card_lt_three hlt (e0 2 h02).symm (e0 3 h03).symm
  have q24 := eq_of_ne_of_ne_of_card_lt_three hlt (e0 2 h02).symm (e0 4 h04).symm
  have q34 := eq_of_ne_of_ne_of_card_lt_three hlt (e0 3 h03).symm (e0 4 h04).symm
  -- `L₂ = {ε, 0}` is separated at `0`, `L₃ = {ε, 1}` at `1`
  have e1 : ∀ j, propositionEightFamily 1 ⊂ propositionEightFamily j →
      c (propositionEightFamily 1) [] = c (propositionEightFamily j) [] →
      c (propositionEightFamily 1) [false] ≠ c (propositionEightFamily j) [false] := by
    intro j hj hq he
    obtain ⟨x, hx, hne⟩ := sep 1 j hj
    have hx' : x = [] ∨ x = [false] := by simpa [propositionEightFamily] using hx
    rcases hx' with rfl | rfl
    · exact hne (by simp [trace, hq])
    · exact hne (by simp [trace, List.inits, hq, he])
  have e2 : ∀ j, propositionEightFamily 2 ⊂ propositionEightFamily j →
      c (propositionEightFamily 2) [] = c (propositionEightFamily j) [] →
      c (propositionEightFamily 2) [true] ≠ c (propositionEightFamily j) [true] := by
    intro j hj hq he
    obtain ⟨x, hx, hne⟩ := sep 2 j hj
    have hx' : x = [] ∨ x = [true] := by simpa [propositionEightFamily] using hx
    rcases hx' with rfl | rfl
    · exact hne (by simp [trace, hq])
    · exact hne (by simp [trace, List.inits, hq, he])
  have f34 := eq_of_ne_of_ne_of_card_lt_three hlt (e1 3 h13 q13).symm (e1 4 h14 q14).symm
  have t34 := eq_of_ne_of_ne_of_card_lt_three hlt (e2 3 h23 q23).symm (e2 4 h24 q24).symm
  -- then `L₄ ⊊ L₅` has no separating string
  obtain ⟨x, hx, hne⟩ := sep 3 4 h34
  have hx' : x = [] ∨ x = [false] ∨ x = [true] := by simpa [propositionEightFamily] using hx
  rcases hx' with rfl | rfl | rfl
  · exact hne (by simp [trace, q34])
  · exact hne (by simp [trace, List.inits, q34, f34])
  · exact hne (by simp [trace, List.inits, q34, t34])

end GenLimit.SuccinctTraces
