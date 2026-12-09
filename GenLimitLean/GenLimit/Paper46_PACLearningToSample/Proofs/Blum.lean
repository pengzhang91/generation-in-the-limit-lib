import GenLimit.Paper46_PACLearningToSample.Proofs.Samples

/-!
# P46 proofs: Lemma 6.4 and Theorem 6.8 on Blum's class (blueprint BL1–BL13)

The key fact (BL6): the string `x_s^i` determines `x_s^j` and `c_s(x_s^j)` for
every `j > i`, because the GGM node at the first position where `i` and `j`
differ is the right sibling stored in `x_s^i`. Theorem 6.8: the learner's
language is the index-suffix of `c_s` starting at the smallest training index
(BL10), and a threshold set of mass `> ε` (BL12) is hit by some sample except
with probability `(1 − ε)^N ≤ δ`.
-/

namespace GenLimit.PACLearningToSample.Proofs

open GenLimit.DiscreteIID GenLimit.PACLearningToSample
open scoped ENNReal NNReal

noncomputable section

universe u

variable {k : ℕ}

/-- BL1. -/
theorem bitsVal_injective : Function.Injective (bitsVal (k := k)) := by
  sorry

/-- BL1b: MSB-first comparison. -/
theorem exists_first_diff_of_bitsVal_lt (i j : Bits k) (h : bitsVal i < bitsVal j) :
    ∃ t : Fin k, (∀ u : Fin k, u < t → i u = j u) ∧ i t = false ∧ j t = true := by
  sorry

/-- BL2. -/
theorem blumBits_length_le (G : Bits k → Bits (2 * k)) (s i : Bits k) :
    (blumBits G s i).length ≤ k * (k + 1) := by
  sorry

/-- BL3 (`wordIndex_blumPoint`). -/
theorem wordIndex_blumPoint' (G : Bits k → Bits (2 * k)) (s i : Bits k) :
    wordIndex (blumPoint G s i) = i := by
  sorry

/-- BL4: equal special strings have equal unpadded bits. -/
theorem blumBits_eq_of_blumPoint_eq (G : Bits k → Bits (2 * k)) (s s' i : Bits k)
    (h : blumPoint G s i = blumPoint G s' i) : blumBits G s i = blumBits G s' i := by
  sorry

/-- BL5: equal unpadded bits store equal right siblings. -/
theorem sibling_eq_of_blumBits_eq (G : Bits k → Bits (2 * k)) (s s' i : Bits k)
    (h : blumBits G s i = blumBits G s' i) (t : Fin k) (ht : i t = false) :
    prgRight G (ggmNode G s ((List.ofFn i).take t.val)) =
      prgRight G (ggmNode G s' ((List.ofFn i).take t.val)) := by
  sorry

/-- BL6: the forward computation of Lemma 6.4 is seed-free. -/
theorem blum_forward_eq (G : Bits k → Bits (2 * k)) (s s' i j : Bits k)
    (h : blumPoint G s i = blumPoint G s' i) (hij : bitsVal i < bitsVal j) :
    blumPoint G s j = blumPoint G s' j ∧ blumLabel G s j = blumLabel G s' j := by
  sorry

/-- BL7 (`lemma_6_4_core`). -/
theorem lemma_6_4_core' (G : Bits k → Bits (2 * k)) :
    ∃ forward : Word (k * (k + 1)) → Bits k → Word (k * (k + 1)) × Bool,
      ∀ s i j : Bits k, bitsVal i < bitsVal j →
        forward (blumPoint G s i) j = (blumPoint G s j, blumLabel G s j) := by
  sorry

/-- BL8 (`blumHyp_seed_free`). -/
theorem blumHyp_seed_free' (G : Bits k → Bits (2 * k)) (s s' i : Bits k)
    (h : blumPoint G s i = blumPoint G s' i) (b : Bool) :
    blumHyp G s (blumPoint G s i) b = blumHyp G s' (blumPoint G s' i) b := by
  sorry

/-- BL9. -/
theorem mem_lang_blumConcept (G : Bits k → Bits (2 * k)) (s : Bits k)
    (y : Word (k * (k + 1))) :
    y ∈ lang (blumConcept G s) ↔
      blumPoint G s (wordIndex y) = y ∧ blumLabel G s (wordIndex y) = true := by
  sorry

/-- BL10: the learner's language is an index-suffix of `c_s`. -/
theorem lang_blumHyp (G : Bits k → Bits (2 * k)) (s : Bits k) (x : Word (k * (k + 1)))
    (hx : x ∈ lang (blumConcept G s)) :
    lang (blumHyp G s x true) =
      (lang (blumConcept G s)).filter fun y => bitsVal (wordIndex x) ≤ bitsVal (wordIndex y) := by
  sorry

/-- BL11: the learner picks a training point of smallest index. -/
theorem blumLearner_eq (G : Bits k → Bits (2 * k)) (s : Bits k) (S : List (Word (k * (k + 1))))
    (hS : S ≠ []) :
    ∃ x ∈ S, (∀ y ∈ S, bitsVal (wordIndex x) ≤ bitsVal (wordIndex y)) ∧
      blumLearner G s S = blumHyp G s x true := by
  sorry

/-- BL12: a threshold set. For `ε < 1` and a nonempty finset `c` there is
`B ⊆ c` with `|B| > ε|c|` such that every point of `B` has at most `ε|c|`
points of `c` strictly below it. -/
theorem exists_threshold_set {β : Type*} [DecidableEq β] (c : Finset β) (hc : c.Nonempty)
    (v : β → ℕ) (ε : ℝ) (hε : ε < 1) :
    ∃ B ⊆ c, ε * c.card < B.card ∧
      ∀ x ∈ B, ((c.filter fun z => v z < v x).card : ℝ) ≤ ε * c.card := by
  sorry

/-- BL13 (`theorem_6_8_core`). -/
theorem theorem_6_8_core' (G : Bits k → Bits (2 * k)) (s : Bits k)
    (hne : (lang (blumConcept G s)).Nonempty) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (N : ℕ)
    (hN : (1 / ε) * Real.log (1 / δ) ≤ N) :
    1 - δ ≤ probability (samples (uniformOn (lang (blumConcept G s))) N)
      {S | tvDist (uniformOn (lang (blumLearner G s S))) (uniformOn (lang (blumConcept G s))) ≤
        ε} := by
  sorry

end

end GenLimit.PACLearningToSample.Proofs
