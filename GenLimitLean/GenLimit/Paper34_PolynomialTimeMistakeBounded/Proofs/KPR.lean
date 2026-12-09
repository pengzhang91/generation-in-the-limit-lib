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
  sorry

/-- K3. Along a play the total weight stays at most `|F|` (P29's
`updated_active_weight_le` at every round, using K2 with the listed word). -/
theorem kpr_total_weight_le (F : Generic.LanguageClass α) {x : Generic.Stream α}
    {L : Generic.Language α} {m : ℕ} (hx : ListsExactly x L m) {i : ℕ} (hi : i ≤ m) :
    ∑ L' ∈ kprActive F, kprWeights F i (fun j => x j) L' ≤ (kprActive F).card := by
  sorry

/-- K4. Along a play of a language of `F` its weight is `2` to the number of
mistakes so far: the listed word is in the target, and a mistake means the
(unseen) output is outside it. -/
theorem kpr_target_weight (F : Generic.LanguageClass α) {x : Generic.Stream α}
    {L : Generic.Language α} {m : ℕ} (hL : L ∈ F) (hx : ListsExactly x L m) {i : ℕ} (hi : i ≤ m) :
    kprWeights F i (fun j => x j) L = 2 ^ mistakes (kprGenerator F) L x i := by
  sorry

/-- K5. The KPR bound: at most `⌊log₂ |F|⌋` mistakes, from K1, K3, K4 at round
`m` and `Nat.le_log_of_pow_le`. -/
theorem kprGenerator_mistakeBoundedOn (F : Generic.LanguageClass α) :
    MistakeBoundedOn (kprGenerator F) F (Nat.log 2 F.ncard) := by
  sorry

end GenLimit.PolynomialTimeMistakeBounded.Proofs
