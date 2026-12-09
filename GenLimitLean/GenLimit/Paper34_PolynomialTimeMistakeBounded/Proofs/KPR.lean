import GenLimit.Paper34_PolynomialTimeMistakeBounded.Proofs.Plays
import GenLimit.Paper29_MistakeBoundedLanguageGeneration.WeightedStep
import Mathlib.Data.Nat.Log

/-!
# Paper 34 proofs: the finite bound of Kleinberg, Peale and Reingold

Source: cited as [15] on pp. 2 and 4 of Jimenez, Kozachinskiy, Opazo,
arXiv:2606.16077v3; the algorithm is Algorithm 1 of P29 (KPR), restricted to a
finite family and to finite plays.

Every language of `F` starts with weight 1. At each round the generator outputs
an unseen word of maximal weighted score; then the languages missing the listed
word get weight 0 and the surviving languages that missed the output get double
weight (P29's `updateWeight`). P29's `updated_active_weight_le` shows that the
total weight never grows, while the target's weight doubles at each mistake.
So `2^{mistakes} ≤ |F|`.

The weights are computed by replaying the history, so the generator is defined
by recursion on the history length.
-/

namespace GenLimit.PolynomialTimeMistakeBounded.Proofs

open GenLimit.Generic GenLimit.PolynomialTimeMistakeBounded

universe u

variable {α : Type u} [Fintype α] [Nonempty α]

/-- The languages of `F` as a finite set (every family over a finite type is
finite). -/
noncomputable def kprActive (F : Generic.LanguageClass α) : Finset (Set α) :=
  (Set.toFinite F).toFinset

/-- An unseen word of maximal weighted score (an arbitrary word if every word is
seen). -/
noncomputable def kprChoice (F : Generic.LanguageClass α) (w : Set α → ℝ) (S : Finset α) : α := by
  classical
  exact if h : (Finset.univ \ S).Nonempty then
      ((Finset.univ \ S).exists_max_image
        (MistakeBounded.weightedScore (kprActive F) w fun L : Set α => L) h).choose
    else Classical.arbitrary α

/-- The weights after a history: P29's update replayed along the history, with
the generator's own earlier choices. -/
noncomputable def kprWeights (F : Generic.LanguageClass α) : ∀ t : ℕ, (Fin t → α) → Set α → ℝ
  | 0, _ => fun _ => 1
  | t + 1, h =>
      MistakeBounded.updateWeight (kprWeights F t fun i => h (Fin.castSucc i)) (fun L : Set α => L)
        (h (Fin.last t))
        (kprChoice F (kprWeights F t fun i => h (Fin.castSucc i))
          (sequenceSample fun i => h (Fin.castSucc i)))

/-- The weighted generator of KPR on a finite family. -/
noncomputable def kprGenerator (F : Generic.LanguageClass α) : Generic.Generator α :=
  fun t h => kprChoice F (kprWeights F t h) (sequenceSample h)

/-- K1. Weights are nonnegative. -/
theorem kprWeights_nonneg (F : Generic.LanguageClass α) (t : ℕ) (h : Fin t → α) (L : Set α) :
    0 ≤ kprWeights F t h L := by
  induction t with
  | zero => simp [kprWeights]
  | succ t ih =>
      simp only [kprWeights, MistakeBounded.updateWeight]
      have := ih (fun i => h (Fin.castSucc i))
      split_ifs <;> linarith

/-- K2. The choice is unseen whenever some word is unseen, and its score is at
least the score of every unseen word (P29's `BeatsObserved`). -/
theorem kprChoice_spec (F : Generic.LanguageClass α) (w : Set α → ℝ) {S : Finset α} {y : α}
    (hy : y ∉ S) :
    kprChoice F w S ∉ S ∧
      MistakeBounded.BeatsObserved (kprActive F) w (fun L : Set α => L) (kprChoice F w S) y := by
  classical
  have hne : (Finset.univ \ S).Nonempty := ⟨y, by simp [hy]⟩
  have hc : kprChoice F w S = ((Finset.univ \ S).exists_max_image
        (MistakeBounded.weightedScore (kprActive F) w fun L : Set α => L) hne).choose := by
    unfold kprChoice; rw [dif_pos hne]
  obtain ⟨h1, h2⟩ := ((Finset.univ \ S).exists_max_image
        (MistakeBounded.weightedScore (kprActive F) w fun L : Set α => L) hne).choose_spec
  rw [← hc] at h1 h2
  exact ⟨(Finset.mem_sdiff.1 h1).2, h2 y (by simp [hy])⟩

/-- K3. Along a play the total weight stays at most `|F|` (P29's
`updated_active_weight_le` at every round, using K2 with the listed word). -/
theorem kpr_total_weight_le (F : Generic.LanguageClass α) {x : Generic.Stream α}
    {L : Generic.Language α} {m : ℕ} (hx : ListsExactly x L m) {i : ℕ} (hi : i ≤ m) :
    ∑ L' ∈ kprActive F, kprWeights F i (fun j => x j) L' ≤ (kprActive F).card := by
  classical
  induction i with
  | zero => simp [kprWeights]
  | succ i ih =>
    have hi' : i < m := hi
    have hprev := ih (by omega)
    have hsamp := sequenceSample_prefix x i
    have hspec := kprChoice_spec F (kprWeights F i (fun j : Fin i => x j)) (S := sample x i)
      (y := x i) (listsExactly_not_mem_sample hx hi')
    have hw : ∀ L', kprWeights F (i+1) (fun j => x j) L' = MistakeBounded.updateWeight
        (kprWeights F i fun j : Fin i => x j) (fun L : Set α => L) (x i)
        (kprChoice F (kprWeights F i fun j : Fin i => x j) (sample x i)) L' := by
      intro L'
      simp only [kprWeights, Fin.coe_castSucc, Fin.val_last]
      rw [hsamp]
    have hle := MistakeBounded.updated_active_weight_le (kprActive F)
      (kprWeights F i fun j : Fin i => x j) (fun L : Set α => L) (x i)
      (kprChoice F (kprWeights F i fun j : Fin i => x j) (sample x i))
      (fun L _ => kprWeights_nonneg F i _ L) hspec.2
    simp only [hw]
    exact hle.trans hprev

/-- K4. Along a play of a language of `F` its weight is `2` to the number of
mistakes so far: the listed word is in the target, and a mistake means the
(unseen) output is outside it. -/
theorem kpr_target_weight (F : Generic.LanguageClass α) {x : Generic.Stream α}
    {L : Generic.Language α} {m : ℕ} (hL : L ∈ F) (hx : ListsExactly x L m) {i : ℕ} (hi : i ≤ m) :
    kprWeights F i (fun j => x j) L = 2 ^ mistakes (kprGenerator F) L x i := by
  classical
  induction i with
  | zero => simp [kprWeights, mistakes_eq_card]
  | succ i ih =>
    have hi' : i < m := hi
    have ih' := ih (by omega)
    have hsamp := sequenceSample_prefix x i
    have hspec := kprChoice_spec F (kprWeights F i (fun j : Fin i => x j)) (S := sample x i)
      (y := x i) (listsExactly_not_mem_sample hx hi')
    have hxL := listsExactly_mem hx hi'
    have hw : kprWeights F (i+1) (fun j => x j) L = MistakeBounded.updateWeight
        (kprWeights F i fun j : Fin i => x j) (fun L : Set α => L) (x i)
        (kprChoice F (kprWeights F i fun j : Fin i => x j) (sample x i)) L := by
      simp only [kprWeights, Fin.coe_castSucc, Fin.val_last]
      rw [hsamp]
    have hout : output (kprGenerator F) x i =
        kprChoice F (kprWeights F i fun j : Fin i => x j) (sample x i) := by
      show kprChoice F _ (sequenceSample _) = _
      rw [hsamp]
    have hcorr : Generic.CorrectAt (kprGenerator F) L x i ↔ output (kprGenerator F) x i ∈ L := by
      unfold Generic.CorrectAt
      rw [hout]
      exact ⟨fun h => h.1, fun h => ⟨h, hspec.1⟩⟩
    have hm : mistakes (kprGenerator F) L x (i+1) = mistakes (kprGenerator F) L x i +
        (if output (kprGenerator F) x i ∈ L then 0 else 1) := by
      rw [mistakes_eq_card, mistakes_eq_card, Finset.range_add_one, Finset.filter_insert]
      by_cases hc : output (kprGenerator F) x i ∈ L
      · have hc' := hcorr.2 hc
        rw [if_neg (not_not.2 hc'), if_pos hc, add_zero]
      · have hc' : ¬ Generic.CorrectAt (kprGenerator F) L x i := fun h => hc (hcorr.1 h)
        rw [if_pos hc', if_neg hc, Finset.card_insert_of_notMem (by simp)]
    rw [hw, hm]
    unfold MistakeBounded.updateWeight
    by_cases hc : output (kprGenerator F) x i ∈ L
    · rw [if_pos hc, add_zero, if_neg (not_not.2 hxL), if_pos (hout ▸ hc)]
      exact ih'
    · rw [if_neg hc, if_neg (not_not.2 hxL), if_neg (hout ▸ hc), ih', pow_succ]
      exact mul_comm _ _

/-- K5. The KPR bound: at most `⌊log₂ |F|⌋` mistakes, from K1, K3, K4 at round
`m` and `Nat.le_log_of_pow_le`. -/
theorem kprGenerator_mistakeBoundedOn (F : Generic.LanguageClass α) :
    MistakeBoundedOn (kprGenerator F) F (Nat.log 2 F.ncard) := by
  classical
  intro L hL x m hx
  have h4 := kpr_target_weight F hL hx le_rfl
  have h3 := kpr_total_weight_le F hx (le_refl m)
  have hLmem : L ∈ kprActive F := (Set.Finite.mem_toFinset _).2 hL
  have h5 : kprWeights F m (fun j => x j) L ≤ ∑ L' ∈ kprActive F, kprWeights F m (fun j => x j) L' :=
    Finset.single_le_sum (f := fun L' => kprWeights F m (fun j => x j) L')
      (fun L' _ => kprWeights_nonneg F m _ L') hLmem
  have hcard : ((kprActive F).card : ℝ) = (F.ncard : ℝ) := by
    simp [kprActive, Set.ncard_eq_toFinset_card F (Set.toFinite F)]
  have h6 : (2 : ℝ) ^ mistakes (kprGenerator F) L x m ≤ (F.ncard : ℝ) := by
    rw [← hcard, ← h4]; exact h5.trans h3
  have h7 : 2 ^ mistakes (kprGenerator F) L x m ≤ F.ncard := by exact_mod_cast h6
  have hpos : F.ncard ≠ 0 := by
    have := Nat.one_le_two_pow (n := mistakes (kprGenerator F) L x m)
    omega
  exact (Nat.le_log_iff_pow_le (by norm_num) hpos).2 h7

end GenLimit.PolynomialTimeMistakeBounded.Proofs
