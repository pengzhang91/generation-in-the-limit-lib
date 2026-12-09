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

theorem bitsVal_succ {k : ℕ} (b : Bits (k + 1)) :
    bitsVal b = (if b 0 then 2 ^ k else 0) + bitsVal (Fin.tail b) := by
  unfold bitsVal
  rw [Fin.sum_univ_succ]
  have e : ∀ i : Fin k, (if b i.succ = true then 2 ^ (k + 1 - 1 - (i.succ : Fin (k + 1)).val)
      else 0) = (if Fin.tail b i = true then 2 ^ (k - 1 - i.val) else 0) := by
    intro i
    rw [show k + 1 - 1 - (i.succ : Fin (k + 1)).val = k - 1 - i.val by rw [Fin.val_succ]; omega]
    rfl
  rw [Finset.sum_congr rfl (fun i _ => e i)]
  simp

theorem bitsVal_lt {k : ℕ} (b : Bits k) : bitsVal b < 2 ^ k := by
  induction k with
  | zero => simp [bitsVal]
  | succ k ih =>
    rw [bitsVal_succ]
    have := ih (Fin.tail b)
    split_ifs <;> rw [pow_succ] <;> omega

/-- BL1. -/
theorem bitsVal_injective : Function.Injective (bitsVal (k := k)) := by
  induction k with
  | zero => intro a b _; funext i; exact i.elim0
  | succ k ih =>
    intro a b hab
    rw [bitsVal_succ, bitsVal_succ] at hab
    have ha := bitsVal_lt (Fin.tail a)
    have hb := bitsVal_lt (Fin.tail b)
    have h0 : a 0 = b 0 := by
      cases h1 : a 0 <;> cases h2 : b 0 <;> simp only [h1, h2] at hab <;>
        first | rfl | (simp at hab; omega)
    have htail : Fin.tail a = Fin.tail b := by
      apply ih
      rw [h0] at hab
      omega
    rw [← Fin.cons_self_tail a, ← Fin.cons_self_tail b, h0, htail]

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
  funext t
  simp only [wordIndex, blumPoint, padWord, blumBits]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp)]
  simp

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
  simp only [lang, blumConcept, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, hl⟩
    have : wordIndex y = i := by rw [← hi, wordIndex_blumPoint']
    rw [this]
    exact ⟨hi, hl⟩
  · rintro ⟨h1, h2⟩
    exact ⟨wordIndex y, h1, h2⟩

/-- BL10: the learner's language is an index-suffix of `c_s`. -/
theorem lang_blumHyp (G : Bits k → Bits (2 * k)) (s : Bits k) (x : Word (k * (k + 1)))
    (hx : x ∈ lang (blumConcept G s)) :
    lang (blumHyp G s x true) =
      (lang (blumConcept G s)).filter fun y => bitsVal (wordIndex x) ≤ bitsVal (wordIndex y) := by
  have hxc := (mem_lang_blumConcept G s x).mp hx
  ext y
  rw [Finset.mem_filter, mem_lang_blumConcept]
  simp only [lang, Finset.mem_filter, Finset.mem_univ, true_and, blumHyp]
  by_cases h1 : bitsVal (wordIndex y) < bitsVal (wordIndex x)
  · rw [if_pos h1]
    constructor
    · intro h; exact absurd h Bool.false_ne_true
    · rintro ⟨-, h⟩; omega
  · rw [if_neg h1]
    by_cases h2 : bitsVal (wordIndex y) = bitsVal (wordIndex x)
    · rw [if_pos h2, Bool.and_true, decide_eq_true_eq]
      constructor
      · rintro rfl; exact ⟨hxc, le_rfl⟩
      · rintro ⟨⟨hy1, _⟩, _⟩
        have hidx : wordIndex y = wordIndex x := bitsVal_injective h2
        rw [← hy1, hidx, hxc.1]
    · rw [if_neg h2, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨hl, hp⟩; exact ⟨⟨hp, hl⟩, by omega⟩
      · rintro ⟨⟨hp, hl⟩, _⟩; exact ⟨hl, hp⟩

/-- BL11: the learner picks a training point of smallest index. -/
theorem blumLearner_eq (G : Bits k → Bits (2 * k)) (s : Bits k) (S : List (Word (k * (k + 1))))
    (hS : S ≠ []) :
    ∃ x ∈ S, (∀ y ∈ S, bitsVal (wordIndex x) ≤ bitsVal (wordIndex y)) ∧
      blumLearner G s S = blumHyp G s x true := by
  obtain ⟨x, hx⟩ : ∃ x, S.argmin (fun x => bitsVal (wordIndex x)) = some x := by
    cases h : S.argmin (fun x => bitsVal (wordIndex x)) with
    | none => exact absurd (List.argmin_eq_none.mp h) hS
    | some x => exact ⟨x, rfl⟩
  refine ⟨x, List.argmin_mem hx, fun y hy => List.le_of_mem_argmin (f := fun x => bitsVal (wordIndex x)) hy hx, ?_⟩
  unfold blumLearner
  rw [hx]

/-- BL12: a threshold set. For `ε < 1` and a nonempty finset `c` there is
`B ⊆ c` with `|B| > ε|c|` such that every point of `B` has at most `ε|c|`
points of `c` strictly below it. -/
theorem exists_threshold_set {β : Type*} [DecidableEq β] (c : Finset β) (hc : c.Nonempty)
    (v : β → ℕ) (ε : ℝ) (hε0 : 0 ≤ ε) (hε : ε < 1) :
    ∃ B ⊆ c, ε * c.card < B.card ∧
      ∀ x ∈ B, ((c.filter fun z => v z < v x).card : ℝ) ≤ ε * c.card := by
  classical
  have hc0 : (0 : ℝ) < c.card := by exact_mod_cast hc.card_pos
  have hex : ∃ t : ℕ, ε * c.card < ((c.filter fun z => v z < t + 1).card : ℝ) := by
    refine ⟨c.sup v, ?_⟩
    have : c.filter (fun z => v z < c.sup v + 1) = c := by
      apply Finset.filter_true_of_mem
      intro z hz
      have := Finset.le_sup (f := v) hz
      omega
    rw [this]
    nlinarith
  set t := Nat.find hex with htdef
  have ht := Nat.find_spec hex
  have hmin : ((c.filter fun z => v z < t).card : ℝ) ≤ ε * c.card := by
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · rw [h0]
      simp only [not_lt_zero', Finset.filter_false, Finset.card_empty, Nat.cast_zero]
      positivity
    · have := Nat.find_min hex (show t - 1 < t by omega)
      push_neg at this
      rwa [show t - 1 + 1 = t by omega] at this
  refine ⟨c.filter fun z => v z < t + 1, Finset.filter_subset _ _, ht, ?_⟩
  intro x hx
  rw [Finset.mem_filter] at hx
  refine le_trans ?_ hmin
  exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right _ (fun z hz => by omega))

/-- BL13 (`theorem_6_8_core`). -/
theorem theorem_6_8_core' (G : Bits k → Bits (2 * k)) (s : Bits k)
    (hne : (lang (blumConcept G s)).Nonempty) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (N : ℕ)
    (hN : (1 / ε) * Real.log (1 / δ) ≤ N) :
    1 - δ ≤ probability (samples (uniformOn (lang (blumConcept G s))) N)
      {S | tvDist (uniformOn (lang (blumLearner G s S))) (uniformOn (lang (blumConcept G s))) ≤
        ε} := by
  classical
  set c := lang (blumConcept G s) with hcdef
  set v : Word (k * (k + 1)) → ℕ := fun y => bitsVal (wordIndex y) with hv
  by_cases hδ1 : 1 ≤ δ
  · linarith [probability_nonneg (samples (uniformOn c) N)
      {S | tvDist (uniformOn (lang (blumLearner G s S))) (uniformOn c) ≤ ε}]
  push_neg at hδ1
  by_cases hε1 : 1 ≤ ε
  · have : {S | tvDist (uniformOn (lang (blumLearner G s S))) (uniformOn c) ≤ ε} = Set.univ := by
      ext S; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact (tvDist_le_one' _ _).trans hε1
    rw [this, probability_univ]
    linarith
  push_neg at hε1
  have hc0 : (0 : ℝ) < c.card := by exact_mod_cast hne.card_pos
  obtain ⟨B, hBc, hBcard, hBlow⟩ := exists_threshold_set c hne v ε hε.le hε1
  have hgood : ∀ S ∈ (samples (uniformOn c) N).support, (∃ x ∈ S, x ∈ B) →
      tvDist (uniformOn (lang (blumLearner G s S))) (uniformOn c) ≤ ε := by
    rintro S hS ⟨x, hxS, hxB⟩
    have hSc : ∀ y ∈ S, y ∈ c := by
      intro y hy
      have := ((samples_support _ _ S).mp hS).2 y hy
      rwa [support_uniformOn _ hne] at this
    obtain ⟨x0, hx0S, hx0min, hlearn⟩ := blumLearner_eq G s S (List.ne_nil_of_mem hxS)
    rw [hlearn, lang_blumHyp G s x0 (hSc x0 hx0S)]
    have hhne : (c.filter fun y => bitsVal (wordIndex x0) ≤ bitsVal (wordIndex y)).Nonempty :=
      ⟨x0, Finset.mem_filter.mpr ⟨hSc x0 hx0S, le_rfl⟩⟩
    rw [remark_1_memorizer' _ c hhne (Finset.filter_subset _ _)]
    have hsplit := Finset.filter_card_add_filter_neg_card_eq_card (s := c)
      (fun y => bitsVal (wordIndex x0) ≤ bitsVal (wordIndex y))
    have hneg : (c.filter fun y => ¬ bitsVal (wordIndex x0) ≤ bitsVal (wordIndex y)) =
        c.filter fun z => v z < v x0 := by
      apply Finset.filter_congr
      intro z _
      simp [hv]
    rw [hneg] at hsplit
    have hmono : (c.filter fun z => v z < v x0).card ≤ (c.filter fun z => v z < v x).card :=
      Finset.card_le_card (Finset.monotone_filter_right _ (fun z hz => by
        have := hx0min x hxS
        simp only [hv] at hz ⊢
        omega))
    have hlow := hBlow x hxB
    have hcast : ((c.filter fun y => bitsVal (wordIndex x0) ≤ bitsVal (wordIndex y)).card : ℝ) =
        c.card - (c.filter fun z => v z < v x0).card := by
      rw [← hsplit]; push_cast; ring
    rw [hcast, sub_div, div_self hc0.ne']
    have h1 : ((c.filter fun z => v z < v x0).card : ℝ) ≤ ε * c.card :=
      le_trans (by exact_mod_cast hmono) hlow
    have h2 : ((c.filter fun z => v z < v x0).card : ℝ) / c.card ≤ ε := by
      rw [div_le_iff₀ hc0]; linarith
    linarith
  have hBprob : probability (uniformOn c) (↑B)ᶜ ≤ 1 - ε := by
    rw [probability_compl, probability_uniformOn_finset c B hne, Finset.inter_eq_right.mpr hBc]
    have : ε < (B.card : ℝ) / c.card := by rw [lt_div_iff₀ hc0]; linarith
    linarith
  have hall := probability_all_mem_le_exp (uniformOn c) (↑B)ᶜ ε hBprob N
  have hexp : Real.exp (-(ε * N)) ≤ δ := by
    have := mul_exp_le_of_log_le 1 ε δ hε hδ N (by simpa using hN)
    simpa using this
  have hcomp : {S : List (Word (k * (k + 1))) | ∀ x ∈ S, x ∈ (↑B : Set _)ᶜ}ᶜ =
      {S | ∃ x ∈ S, x ∈ B} := by
    ext S; simp
  have hc := probability_compl (samples (uniformOn c) N)
    {S : List (Word (k * (k + 1))) | ∀ x ∈ S, x ∈ (↑B : Set _)ᶜ}
  rw [hcomp] at hc
  have hmono : probability (samples (uniformOn c) N) {S | ∃ x ∈ S, x ∈ B} ≤
      probability (samples (uniformOn c) N)
        {S | tvDist (uniformOn (lang (blumLearner G s S))) (uniformOn c) ≤ ε} := by
    rw [← probability_inter_support]
    apply probability_mono
    rintro S ⟨hS1, hS2⟩
    exact hgood S hS2 hS1
  linarith

end

end GenLimit.PACLearningToSample.Proofs
