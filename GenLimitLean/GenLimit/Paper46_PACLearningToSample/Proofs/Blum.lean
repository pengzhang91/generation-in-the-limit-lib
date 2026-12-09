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
  induction k with
  | zero => simp [bitsVal] at h
  | succ k ih =>
    rw [bitsVal_succ, bitsVal_succ] at h
    have hi := bitsVal_lt (Fin.tail i)
    have hj := bitsVal_lt (Fin.tail j)
    by_cases h0 : i 0 = j 0
    · rw [h0] at h
      obtain ⟨t, ht1, ht2, ht3⟩ := ih (Fin.tail i) (Fin.tail j) (by omega)
      refine ⟨t.succ, ?_, ht2, ht3⟩
      intro u hu
      cases u using Fin.cases with
      | zero => exact h0
      | succ u => exact ht1 u (Fin.succ_lt_succ_iff.mp hu)
    · have : i 0 = false ∧ j 0 = true := by
        cases hi0 : i 0 <;> cases hj0 : j 0 <;> simp [hi0, hj0] at h h0 ⊢
        omega
      exact ⟨0, fun u hu => absurd hu (Fin.not_lt_zero u), this⟩

theorem blumBits_length (G : Bits k → Bits (2 * k)) (s i : Bits k) :
    (blumBits G s i).length = k + ((List.finRange k).map fun t => if i t then 0 else k).sum := by
  have hb : ∀ t : Fin k, (if i t = true then ([] : List Bool) else
      List.ofFn (prgRight G (ggmNode G s ((List.ofFn i).take t.val)))).length =
      if i t then 0 else k := by
    intro t; split_ifs <;> simp
  simp only [blumBits, List.length_append, List.length_ofFn, List.length_flatMap, hb]

/-- BL2. -/
theorem blumBits_length_le (G : Bits k → Bits (2 * k)) (s i : Bits k) :
    (blumBits G s i).length ≤ k * (k + 1) := by
  rw [blumBits_length]
  have : ((List.finRange k).map fun t => if i t then 0 else k).sum ≤ k * k := by
    have h := List.sum_le_card_nsmul ((List.finRange k).map fun t => if i t then 0 else k) k
      (by intro x hx; simp only [List.mem_map] at hx; obtain ⟨t, -, rfl⟩ := hx; split_ifs <;> omega)
    simpa using h
  nlinarith

/-- BL3 (`wordIndex_blumPoint`). -/
theorem wordIndex_blumPoint' (G : Bits k → Bits (2 * k)) (s i : Bits k) :
    wordIndex (blumPoint G s i) = i := by
  funext t
  simp only [wordIndex, blumPoint, padWord, blumBits]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp)]
  simp

theorem eq_of_padWord_eq {n : ℕ} (l1 l2 : List Bool) (hl : l1.length = l2.length)
    (hn : l1.length ≤ n) (h : padWord n l1 = padWord n l2) : l1 = l2 := by
  apply List.ext_getElem hl
  intro m h1 h2
  have := congrFun h ⟨m, by omega⟩
  simp only [padWord] at this
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2, Option.getD_some] using this

theorem flatMap_eq_blocks {β γ : Type*} (L : List β) (F G : β → List γ)
    (hlen : ∀ b, (F b).length = (G b).length) (h : L.flatMap F = L.flatMap G) :
    ∀ b ∈ L, F b = G b := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.flatMap_cons, List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (hlen a)
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h1
    · exact ih h2 b hb

theorem ggmNode_append (G : Bits k → Bits (2 * k)) (s : Bits k) (p q : List Bool) :
    ggmNode G s (p ++ q) = ggmNode G (ggmNode G s p) q := by
  simp [ggmNode, List.foldl_append]

/-- BL4: equal special strings have equal unpadded bits. -/
theorem blumBits_eq_of_blumPoint_eq (G : Bits k → Bits (2 * k)) (s s' i : Bits k)
    (h : blumPoint G s i = blumPoint G s' i) : blumBits G s i = blumBits G s' i := by
  refine eq_of_padWord_eq _ _ ?_ (blumBits_length_le G s i) h
  rw [blumBits_length, blumBits_length]

/-- BL5: equal unpadded bits store equal right siblings. -/
theorem sibling_eq_of_blumBits_eq (G : Bits k → Bits (2 * k)) (s s' i : Bits k)
    (h : blumBits G s i = blumBits G s' i) (t : Fin k) (ht : i t = false) :
    prgRight G (ggmNode G s ((List.ofFn i).take t.val)) =
      prgRight G (ggmNode G s' ((List.ofFn i).take t.val)) := by
  have h2 := List.append_cancel_left h
  have := flatMap_eq_blocks _ _ _ (fun u => by split_ifs <;> simp) h2 t (List.mem_finRange t)
  simp only [ht] at this
  exact List.ofFn_injective (by simpa using this)

/-- BL6: the forward computation of Lemma 6.4 is seed-free. -/
theorem blum_forward_eq (G : Bits k → Bits (2 * k)) (s s' i j : Bits k)
    (h : blumPoint G s i = blumPoint G s' i) (hij : bitsVal i < bitsVal j) :
    blumPoint G s j = blumPoint G s' j ∧ blumLabel G s j = blumLabel G s' j := by
  obtain ⟨t, hlt, hit, hjt⟩ := exists_first_diff_of_bitsVal_lt i j hij
  have hbits := blumBits_eq_of_blumPoint_eq G s s' i h
  have htake : ∀ u : ℕ, u ≤ t.val → (List.ofFn j).take u = (List.ofFn i).take u := by
    intro u hu
    apply List.ext_getElem (by simp)
    intro m h1 h2
    simp only [List.getElem_take, List.getElem_ofFn]
    simp only [List.length_take, List.length_ofFn] at h1
    exact (hlt ⟨m, by omega⟩ (by rw [Fin.lt_def]; simp; omega)).symm
  have hnode : ∀ u : ℕ, t.val < u → u ≤ k →
      ggmNode G s ((List.ofFn j).take u) = ggmNode G s' ((List.ofFn j).take u) := by
    intro u hu huk
    have e : (List.ofFn j).take u = ((List.ofFn i).take t.val ++ [true]) ++
        ((List.ofFn j).drop (t.val + 1)).take (u - (t.val + 1)) := by
      have hu' : u = t.val + 1 + (u - (t.val + 1)) := by omega
      conv_lhs => rw [hu', List.take_add]
      congr 1
      rw [List.take_succ, htake t.val le_rfl]
      congr 1
      rw [List.getElem?_ofFn]
      simp [hjt]
    simp only [e, ggmNode_append]
    congr 1
    have hs := sibling_eq_of_blumBits_eq G s s' i hbits t hit
    simp only [ggmNode, List.foldl_cons, List.foldl_nil, if_true] at hs ⊢
    exact hs
  have hF : ∀ u : Fin k, (if j u = true then ([] : List Bool) else
      List.ofFn (prgRight G (ggmNode G s ((List.ofFn j).take u.val)))) =
      (if j u = true then ([] : List Bool) else
      List.ofFn (prgRight G (ggmNode G s' ((List.ofFn j).take u.val)))) := by
    intro u
    by_cases hju : j u = true
    · simp [hju]
    · rw [if_neg hju, if_neg hju]
      rcases lt_trichotomy u t with hut | rfl | hut
      · have hiu : i u = false := by rw [hlt u hut]; simpa using hju
        rw [htake u.val hut.le, sibling_eq_of_blumBits_eq G s s' i hbits u hiu]
      · exact absurd hjt hju
      · rw [hnode u.val hut u.isLt.le]
  have hb : blumBits G s j = blumBits G s' j := by
    unfold blumBits
    rw [List.flatMap_congr (fun u _ => hF u)]
  have hlab : blumLabel G s j = blumLabel G s' j := by
    unfold blumLabel ggmValue
    have := hnode k t.isLt le_rfl
    rw [List.take_of_length_le (by simp)] at this
    rw [this]
  refine ⟨?_, hlab⟩
  unfold blumPoint
  rw [hb]

/-- BL7 (`lemma_6_4_core`). -/
theorem lemma_6_4_core' (G : Bits k → Bits (2 * k)) :
    ∃ forward : Word (k * (k + 1)) → Bits k → Word (k * (k + 1)) × Bool,
      ∀ s i j : Bits k, bitsVal i < bitsVal j →
        forward (blumPoint G s i) j = (blumPoint G s j, blumLabel G s j) := by
  classical
  refine ⟨fun x j => if hx : ∃ s : Bits k, blumPoint G s (wordIndex x) = x then
    (blumPoint G hx.choose j, blumLabel G hx.choose j) else (x, false), ?_⟩
  intro s i j hij
  have hex : ∃ s' : Bits k, blumPoint G s' (wordIndex (blumPoint G s i)) = blumPoint G s i :=
    ⟨s, by rw [wordIndex_blumPoint']⟩
  dsimp only
  rw [dif_pos hex]
  have hs : blumPoint G hex.choose i = blumPoint G s i :=
    (congrArg (blumPoint G hex.choose) (wordIndex_blumPoint' G s i).symm).trans hex.choose_spec
  obtain ⟨h1, h2⟩ := blum_forward_eq G hex.choose s i j hs hij
  rw [h1, h2]

/-- BL8 (`blumHyp_seed_free`). -/
theorem blumHyp_seed_free' (G : Bits k → Bits (2 * k)) (s s' i : Bits k)
    (h : blumPoint G s i = blumPoint G s' i) (b : Bool) :
    blumHyp G s (blumPoint G s i) b = blumHyp G s' (blumPoint G s' i) b := by
  rw [← h]
  funext y
  unfold blumHyp
  rw [wordIndex_blumPoint']
  split_ifs with h1 h2
  · rfl
  · rfl
  · have hlt : bitsVal i < bitsVal (wordIndex y) := by omega
    obtain ⟨e1, e2⟩ := blum_forward_eq G s s' i (wordIndex y) h hlt
    rw [e1, e2]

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
