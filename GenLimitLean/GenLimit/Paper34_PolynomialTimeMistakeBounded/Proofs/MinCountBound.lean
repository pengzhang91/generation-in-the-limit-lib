import GenLimit.Paper34_PolynomialTimeMistakeBounded.Results.Supporting

/-!
# Paper 34 proofs: the mistake bound of Theorem 11

Source: Jimenez, Kozachinskiy, Opazo, arXiv:2606.16077v3, pp. 8–9.

Let `G` follow `MinCountRule` and play a listing of a monotone language `L`.
* Off crucial moments rule 1 makes a safe guess above a seen word, which is in
  `L` because `L` is an upper set (MC1).
* At a crucial moment rule 2 outputs a maximal unseen word; if that is a
  mistake, it is a maxterm of `L` (MC2).
* So the mistakes are at most the sum, over the maxterms `w`, of the number of
  crucial outputs of `w` (MC8).
* The counters at the crucial moments follow the game with numbers (MC6), with
  at most `m ≤ 2ⁿ` steps; Lemma 12 bounds every counter by `n + 1` (MC7).

`maximalUnseen S` is the paper's set `M`. MC3 says how the counters move.
MC4, MC5 and MC5' are the paper's observations that elements of `M` stay until
they are seen (and never return), that `M` loses an element between two crucial
moments, and that new elements of `M` have count 0. MC9 bounds the number of
rounds by `2ⁿ`; MC10 assembles the bound.
-/

namespace GenLimit.PolynomialTimeMistakeBounded.Proofs

open GenLimit.Generic GenLimit.PolynomialTimeMistakeBounded GenLimit.PolynomialTimeMistakeBounded.Results

variable {n : ℕ}

open Classical in
/-- The maximal unseen words (the paper's set `M`). -/
noncomputable def maximalUnseen (S : Finset (Word n)) : Finset (Word n) :=
  Finset.univ.filter fun w => Maximal (fun y => y ∉ S) w

/-- MC1. Off crucial moments a rule-following generator is correct on a play of
a monotone language. -/
theorem minCountRule_correctAt_of_not_upClosed {G : Generic.Generator (Word n)}
    (hG : MinCountRule G) {L : Generic.Language (Word n)} (hL : IsUpperSet L)
    {x : Generic.Stream (Word n)} {m i : ℕ} (hx : ListsExactly x L m) (hi : i < m)
    (hup : ¬ UpClosedSample (sample x i)) : Generic.CorrectAt G L x i := by
  have hS := listsExactly_sample_subset hx hi.le
  unfold UpClosedSample IsUpperSet at hup
  push_neg at hup
  obtain ⟨a, b, hab, ha, hb⟩ := hup
  obtain ⟨hnot, s, hs, hso⟩ := (hG x i).1 ⟨a, ha, b, hab, hb⟩
  exact ⟨hL hso (hS hs), hnot⟩

/-- MC2. A mistake at a crucial moment outputs a maxterm of the target. -/
theorem minCountRule_output_mem_maxterms {G : Generic.Generator (Word n)} (hG : MinCountRule G)
    {L : Generic.Language (Word n)} {x : Generic.Stream (Word n)} {m i : ℕ}
    (hx : ListsExactly x L m) (hi : i < m) (hup : UpClosedSample (sample x i))
    (hwrong : ¬ Generic.CorrectAt G L x i) : output G x i ∈ maxterms L := by
  have hex : ∃ y, y ∉ sample x i := ⟨x i, listsExactly_not_mem_sample hx hi⟩
  obtain ⟨hmax, -⟩ := (hG x i).2 hup hex
  have hS := listsExactly_sample_subset hx hi.le
  have hnotL : output G x i ∉ L := fun hmem => hwrong ⟨hmem, hmax.1⟩
  refine ⟨hnotL, ?_⟩
  intro y hy hle
  exact hmax.2 (fun hyS => hy (hS hyS)) hle

open Classical in
/-- MC3. The counter of `w` grows by one exactly at crucial moments that output `w`. -/
theorem crucialUses_succ (G : Generic.Generator (Word n)) (x : Generic.Stream (Word n)) (t : ℕ)
    (w : Word n) :
    crucialUses G x (t + 1) w =
      crucialUses G x t w + if UpClosedSample (sample x t) ∧ output G x t = w then 1 else 0 := by
  unfold crucialUses
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

/-- MC4. A maximal unseen word stays maximal while it is unseen. -/
theorem mem_maximalUnseen_of_le {x : Generic.Stream (Word n)} {j j' : ℕ} (hjj' : j ≤ j')
    {w : Word n} (hw : w ∈ maximalUnseen (sample x j)) (hw' : w ∉ sample x j') :
    w ∈ maximalUnseen (sample x j') := by
  classical
  simp only [maximalUnseen, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  refine ⟨hw', ?_⟩
  intro y hy hle
  exact hw.2 (fun hyj => hy (sample_mono hjj' hyj)) hle

/-- MC5. Between two consecutive crucial moments `t < t'` of a play (`x t` is
new at `t`), some element of `M` at `t` leaves `M`: at a crucial moment the
unseen words are the down-closure of `M`, and they strictly shrink. -/
theorem exists_mem_maximalUnseen_not_mem {x : Generic.Stream (Word n)} {t t' : ℕ} (htt' : t < t')
    (hcr : UpClosedSample (sample x t)) (hcr' : UpClosedSample (sample x t'))
    (hnew : x t ∉ sample x t) :
    ∃ w ∈ maximalUnseen (sample x t), w ∉ maximalUnseen (sample x t') := by
  classical
  obtain ⟨w, hxw, hw⟩ := (Set.toFinite {y : Word n | y ∉ sample x t}).exists_le_maximal
    (a := x t) hnew
  refine ⟨w, ?_, ?_⟩
  · simp only [maximalUnseen, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hw
  · have hxt' : x t ∈ sample x t' := mem_sample_iff.2 ⟨t, htt', rfl⟩
    have hw' : w ∈ sample x t' := hcr' hxw hxt'
    simp only [maximalUnseen, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun h => h.1 hw'

/-- MC5'. A word that enters `M` after the crucial moment `t` and before the next
crucial moment `t'` has never been output at a crucial moment. -/
theorem crucialUses_eq_zero_of_new {G : Generic.Generator (Word n)} (hG : MinCountRule G)
    {x : Generic.Stream (Word n)} {t t' : ℕ} (htt' : t < t') (hcr : UpClosedSample (sample x t))
    (hnone : ∀ j, t < j → j < t' → ¬ UpClosedSample (sample x j)) {w : Word n}
    (hw' : w ∈ maximalUnseen (sample x t')) (hw : w ∉ maximalUnseen (sample x t)) :
    crucialUses G x t' w = 0 := by
  classical
  unfold crucialUses
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j hj ⟨hjc, hjo⟩
  rw [Finset.mem_range] at hj
  have hjt : j ≤ t := by
    by_contra h
    exact hnone j (by omega) hj hjc
  have hw'' : w ∉ sample x t' := (Finset.mem_filter.1 hw').2.1
  have hex : ∃ y, y ∉ sample x j := ⟨w, fun h => hw'' (sample_mono (by omega) h)⟩
  have hmax := ((hG x j).2 hjc hex).1
  rw [hjo] at hmax
  have hwj : w ∈ maximalUnseen (sample x j) := by
    simp only [maximalUnseen, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hmax
  exact hw (mem_maximalUnseen_of_le hjt hwj (fun h => hw'' (sample_mono (by omega) h)))

/-- MC6. The counters at the crucial moments of a play form a play of the game
with numbers: the board at the `k`-th crucial moment `τ k` is the multiset of
counters of `M`, the step increases the minimal counter (rule 2), erases the
elements of `M` that are seen before the next crucial moment (at least one, by
MC5) and adds the new elements of `M` with counter 0 (MC5'). The last step is
closed by erasing the increased number. -/
theorem minCountRule_gamePlay {G : Generic.Generator (Word n)} (hG : MinCountRule G)
    {x : Generic.Stream (Word n)} {m : ℕ} (hinj : Set.InjOn x (Set.Iio m)) :
    ∃ (s : ℕ) (τ : ℕ → ℕ) (B : ℕ → Multiset ℕ), s ≤ m ∧
      (∀ t < m, UpClosedSample (sample x t) → ∃ k < s, τ k = t) ∧
      IsGamePlay B (fun k => crucialUses G x (τ k) (output G x (τ k))) s := by
  sorry

/-- MC7. On a play with at most `2ⁿ` rounds every word is output at most
`n + 1` times at crucial moments: if the counter of `w` reached `n + 2`, the
crucial moment where it went from `n + 1` to `n + 2` is a game step `k` with
`pick k = n + 1`, and Lemma 12 gives `2^(n+1) ≤ k + 1 ≤ m ≤ 2ⁿ`. -/
theorem crucialUses_le_of_minCountRule {G : Generic.Generator (Word n)} (hG : MinCountRule G)
    {x : Generic.Stream (Word n)} {m : ℕ} (hinj : Set.InjOn x (Set.Iio m)) (hm : m ≤ 2 ^ n)
    (w : Word n) : crucialUses G x m w ≤ n + 1 := by
  sorry

/-- MC8. The mistakes are at most the crucial outputs of the maxterms (MC1, MC2,
and splitting the crucial rounds by their output). -/
theorem mistakes_le_sum_crucialUses {G : Generic.Generator (Word n)} (hG : MinCountRule G)
    {L : Generic.Language (Word n)} (hL : IsUpperSet L) {x : Generic.Stream (Word n)} {m : ℕ}
    (hx : ListsExactly x L m) :
    mistakes G L x m ≤ ∑ w ∈ (Set.toFinite (maxterms L)).toFinset, crucialUses G x m w := by
  classical
  have h1 := mistakes_le_card_filter (G := G) (L := L) (x := x) (m := m)
    (fun i => UpClosedSample (sample x i) ∧ ¬ Generic.CorrectAt G L x i) (fun i hi hP => by
      by_cases hup : UpClosedSample (sample x i)
      · by_contra hc
        exact hP ⟨hup, hc⟩
      · exact minCountRule_correctAt_of_not_upClosed hG hL hx hi hup)
  refine h1.trans ?_
  have hsub : (Finset.range m).filter (fun i => UpClosedSample (sample x i) ∧ ¬ Generic.CorrectAt G L x i) ⊆
      (Set.toFinite (maxterms L)).toFinset.biUnion
        (fun w => (Finset.range m).filter fun j => UpClosedSample (sample x j) ∧ output G x j = w) := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_biUnion]
    refine ⟨output G x i, ?_, ?_⟩
    · rw [Set.Finite.mem_toFinset]
      exact minCountRule_output_mem_maxterms hG hx (Finset.mem_range.1 hi.1) hi.2.1 hi.2.2
    · rw [Finset.mem_filter]
      exact ⟨hi.1, hi.2.1, rfl⟩
  refine (Finset.card_le_card hsub).trans ?_
  refine Finset.card_biUnion_le.trans ?_
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro w _
  unfold crucialUses
  congr

/-- MC9. A listing of a language of words of length `n` has at most `2ⁿ` rounds. -/
theorem listsExactly_le_two_pow {L : Generic.Language (Word n)} {x : Generic.Stream (Word n)}
    {m : ℕ} (hx : ListsExactly x L m) : m ≤ 2 ^ n := by
  rw [← listsExactly_ncard hx]
  refine (Set.ncard_le_card L).trans ?_
  simp [Nat.card_eq_fintype_card]

/-- MC10. Theorem 11's bound, assembled from MC7, MC8 and MC9. -/
theorem minCountRule_mistakeBoundedOn {G : Generic.Generator (Word n)} (hG : MinCountRule G)
    (q : ℕ) : MistakeBoundedOn G (monotoneFamily n q) (q * (n + 1)) := by
  intro L hL x m hx
  refine (mistakes_le_sum_crucialUses hG hL.1 hx).trans ?_
  calc ∑ w ∈ (Set.toFinite (maxterms L)).toFinset, crucialUses G x m w
      ≤ ∑ _w ∈ (Set.toFinite (maxterms L)).toFinset, (n + 1) :=
        Finset.sum_le_sum fun w _ =>
          crucialUses_le_of_minCountRule hG hx.1 (listsExactly_le_two_pow hx) w
    _ = (maxterms L).ncard * (n + 1) := by
        rw [Finset.sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    _ ≤ q * (n + 1) := Nat.mul_le_mul_right _ hL.2

end GenLimit.PolynomialTimeMistakeBounded.Proofs
