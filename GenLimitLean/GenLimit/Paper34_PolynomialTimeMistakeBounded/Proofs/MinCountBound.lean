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

/-- The board at a moment: the counters of the maximal unseen words. -/
noncomputable def board (G : Generic.Generator (Word n)) (x : Generic.Stream (Word n)) (t : ℕ) :
    Multiset ℕ :=
  (maximalUnseen (sample x t)).val.map (crucialUses G x t)

/-- The counters do not move between two moments without crucial moments. -/
theorem crucialUses_eq_of_no_crucial {G : Generic.Generator (Word n)}
    {x : Generic.Stream (Word n)} {a b : ℕ} (hab : a ≤ b)
    (h : ∀ j, a ≤ j → j < b → ¬ UpClosedSample (sample x j)) (w : Word n) :
    crucialUses G x b w = crucialUses G x a w := by
  classical
  unfold crucialUses
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hj, hc, ho⟩
    refine ⟨?_, hc, ho⟩
    by_contra hja
    exact h j (by omega) hj hc
  · rintro ⟨hj, hc, ho⟩
    exact ⟨by omega, hc, ho⟩

/-- One step of the game between two consecutive crucial moments. -/
theorem gameStep_board {G : Generic.Generator (Word n)} (hG : MinCountRule G)
    {x : Generic.Stream (Word n)} {t t' : ℕ} (htt' : t < t')
    (hcr : UpClosedSample (sample x t)) (hcr' : UpClosedSample (sample x t'))
    (hnone : ∀ j, t < j → j < t' → ¬ UpClosedSample (sample x j)) (hnew : x t ∉ sample x t) :
    GameStep (board G x t) (crucialUses G x t (output G x t)) (board G x t') := by
  classical
  have hex : ∃ y, y ∉ sample x t := ⟨x t, hnew⟩
  obtain ⟨hmax, hmin⟩ := (hG x t).2 hcr hex
  have hw0M : output G x t ∈ maximalUnseen (sample x t) := by
    simp only [maximalUnseen, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hmax
  have hcnt : ∀ w, crucialUses G x t' w =
      crucialUses G x t w + if output G x t = w then 1 else 0 := by
    intro w
    rw [crucialUses_eq_of_no_crucial (a := t + 1) (b := t') (by omega)
      (fun j h1 h2 => hnone j (by omega) h2), crucialUses_succ]
    by_cases h : output G x t = w
    · simp [h, hcr]
    · simp [h]
  set w0 := output G x t with hw0
  set M := maximalUnseen (sample x t) with hM
  set M' := maximalUnseen (sample x t') with hM'
  set K := M.filter (fun w => w ∈ M') with hK
  set Lv := M.filter (fun w => w ∉ M') with hLv
  set Nw := M'.filter (fun w => w ∉ M) with hNw
  have hR : (crucialUses G x t w0 + 1) ::ₘ (board G x t).erase (crucialUses G x t w0) =
      M.val.map (crucialUses G x t') := by
    have hcons : M.val = w0 ::ₘ M.val.erase w0 := (Multiset.cons_erase hw0M).symm
    have hB : board G x t = crucialUses G x t w0 ::ₘ (M.val.erase w0).map (crucialUses G x t) := by
      unfold board
      rw [← hM]
      conv_lhs => rw [hcons]
      rw [Multiset.map_cons]
    rw [hB, Multiset.erase_cons_head]
    conv_rhs => rw [hcons]
    rw [Multiset.map_cons, hcnt w0, if_pos rfl]
    congr 1
    apply Multiset.map_congr rfl
    intro w hw
    rw [hcnt w, if_neg, add_zero]
    intro h
    have := (Multiset.Nodup.mem_erase_iff M.nodup).1 hw
    exact this.1 h.symm
  have h1 : M.val = K.val + Lv.val := by
    rw [hK, hLv, Finset.filter_val, Finset.filter_val]
    exact (Multiset.filter_add_not _ _).symm
  have hK' : M'.filter (fun w => w ∈ M) = K := by
    ext a; simp only [hK, Finset.mem_filter]; tauto
  have h2 : M'.val = K.val + Nw.val := by
    rw [← hK', hNw, Finset.filter_val, Finset.filter_val]
    exact (Multiset.filter_add_not _ _).symm
  refine ⟨?_, ?_, ?_⟩
  · exact Multiset.mem_map.2 ⟨output G x t, hw0M, rfl⟩
  · intro a ha
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 ha
    have hw' := Finset.mem_filter.1 hw
    exact hmin w hw'.2
  · refine ⟨Lv.val.map (crucialUses G x t'), Nw.val.map (crucialUses G x t'), ?_, ?_, ?_, ?_⟩
    · rw [Ne, Multiset.map_eq_zero, Finset.val_eq_zero, ← Ne, ← Finset.nonempty_iff_ne_empty]
      obtain ⟨w, hwM, hwM'⟩ := exists_mem_maximalUnseen_not_mem htt' hcr hcr' hnew
      exact ⟨w, Finset.mem_filter.2 ⟨hwM, hwM'⟩⟩
    · rw [hR, h1, Multiset.map_add]
      exact Multiset.le_add_left _ _
    · intro z hz
      obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
      have hw2 := Finset.mem_filter.1 hw
      exact crucialUses_eq_zero_of_new hG htt' hcr hnone hw2.1 hw2.2
    · rw [hR, h1, Multiset.map_add, Multiset.add_sub_cancel_right]
      unfold board
      rw [← hM', h2, Multiset.map_add]

/-- The last step of the game: no later crucial moment, so the whole raised board is
erased. -/
theorem gameStep_board_last {G : Generic.Generator (Word n)} (hG : MinCountRule G)
    {x : Generic.Stream (Word n)} {t : ℕ}
    (hcr : UpClosedSample (sample x t)) (hnew : x t ∉ sample x t) :
    GameStep (board G x t) (crucialUses G x t (output G x t)) 0 := by
  classical
  have hex : ∃ y, y ∉ sample x t := ⟨x t, hnew⟩
  obtain ⟨hmax, hmin⟩ := (hG x t).2 hcr hex
  have hw0M : output G x t ∈ maximalUnseen (sample x t) := by
    simp only [maximalUnseen, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hmax
  have hmem : crucialUses G x t (output G x t) ∈ board G x t :=
    Multiset.mem_map.2 ⟨output G x t, hw0M, rfl⟩
  refine ⟨hmem, ?_, ?_⟩
  · intro a ha
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 ha
    exact hmin w (Finset.mem_filter.1 hw).2
  · refine ⟨(crucialUses G x t (output G x t) + 1) ::ₘ (board G x t).erase
      (crucialUses G x t (output G x t)), 0, Multiset.cons_ne_zero, le_refl _, by simp, ?_⟩
    rw [tsub_self, add_zero]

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
  classical
  let C : Finset ℕ := (Finset.range m).filter fun t => UpClosedSample (sample x t)
  let emb := C.orderEmbOfFin rfl
  let τ : ℕ → ℕ := fun k => if h : k < C.card then emb ⟨k, h⟩ else 0
  let B : ℕ → Multiset ℕ := fun k => if k < C.card then board G x (τ k) else 0
  have hτ : ∀ k (hk : k < C.card), τ k = emb ⟨k, hk⟩ := fun k hk => by simp [τ, hk]
  have hτC : ∀ k, k < C.card → τ k ∈ C := fun k hk => by
    rw [hτ k hk]; exact Finset.orderEmbOfFin_mem C rfl _
  have hlt : ∀ k k', k < C.card → k' < C.card → (τ k < τ k' ↔ k < k') := by
    intro k k' hk hk'
    rw [hτ k hk, hτ k' hk', emb.lt_iff_lt]
    simp
  have hcov : ∀ c ∈ C, ∃ k, k < C.card ∧ τ k = c := by
    intro c hc
    have : c ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin]; exact hc
    obtain ⟨i, hi⟩ := this
    exact ⟨i.1, i.2, by rw [hτ i.1 i.2]; simpa using hi⟩
  have hmem : ∀ c ∈ C, c < m ∧ UpClosedSample (sample x c) := fun c hc => by
    have := Finset.mem_filter.1 hc
    exact ⟨Finset.mem_range.1 this.1, this.2⟩
  have hnew : ∀ t < m, x t ∉ sample x t := by
    intro t ht h
    obtain ⟨j, hj, hjt⟩ := mem_sample_iff.1 h
    have := hinj (Set.mem_Iio.2 (show j < m by omega)) (Set.mem_Iio.2 ht) hjt
    omega
  refine ⟨C.card, τ, B, ?_, ?_, ?_, ?_⟩
  · calc C.card ≤ (Finset.range m).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = m := Finset.card_range m
  · intro t ht hup
    exact hcov t (Finset.mem_filter.2 ⟨Finset.mem_range.2 ht, hup⟩)
  · intro a ha
    by_cases h0 : 0 < C.card
    · simp only [B, if_pos h0] at ha
      obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 ha
      unfold crucialUses
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro j hj ⟨hjc, -⟩
      have hjC : j ∈ C := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by
        have := Finset.mem_range.1 hj
        have := (hmem _ (hτC 0 h0)).1
        omega), hjc⟩
      obtain ⟨k, hk, rfl⟩ := hcov j hjC
      have := (hlt k 0 hk h0).1 (Finset.mem_range.1 hj)
      omega
    · simp only [B, if_neg h0] at ha
      simp at ha
  · intro j hj
    simp only [B, if_pos hj]
    have hj' := hmem _ (hτC j hj)
    by_cases hj1 : j + 1 < C.card
    · simp only [if_pos hj1]
      have hj1' := hmem _ (hτC (j + 1) hj1)
      refine gameStep_board hG ((hlt j (j + 1) hj hj1).2 (by omega)) hj'.2 hj1'.2 ?_ (hnew _ hj'.1)
      intro i h1 h2 hup
      have hiC : i ∈ C := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hup⟩
      obtain ⟨k, hk, rfl⟩ := hcov i hiC
      have a1 := (hlt j k hj hk).1 h1
      have a2 := (hlt k (j + 1) hk hj1).1 h2
      omega
    · simp only [if_neg hj1]
      exact gameStep_board_last hG hj'.2 (hnew _ hj'.1)

/-- MC7. On a play with at most `2ⁿ` rounds every word is output at most
`n + 1` times at crucial moments: if the counter of `w` reached `n + 2`, the
crucial moment where it went from `n + 1` to `n + 2` is a game step `k` with
`pick k = n + 1`, and Lemma 12 gives `2^(n+1) ≤ k + 1 ≤ m ≤ 2ⁿ`. -/
theorem crucialUses_le_of_minCountRule {G : Generic.Generator (Word n)} (hG : MinCountRule G)
    {x : Generic.Stream (Word n)} {m : ℕ} (hinj : Set.InjOn x (Set.Iio m)) (hm : m ≤ 2 ^ n)
    (w : Word n) : crucialUses G x m w ≤ n + 1 := by
  classical
  obtain ⟨s, τ, B, hsm, hcov, hplay⟩ := minCountRule_gamePlay hG hinj
  have key : ∀ t, t ≤ m → crucialUses G x t w ≤ n + 1 := by
    intro t
    induction t with
    | zero => intro _; simp [crucialUses]
    | succ t ih =>
      intro ht
      have ih' := ih (by omega)
      rw [crucialUses_succ]
      split_ifs with h
      · obtain ⟨hup, hout⟩ := h
        obtain ⟨k, hk, hτ⟩ := hcov t (by omega) hup
        have h12 := lemma_12 hplay hk
        simp only [hτ, hout] at h12
        have hc : crucialUses G x t w ≤ n :=
          (Nat.pow_le_pow_iff_right (by norm_num)).1 (h12.trans (by omega))
        omega
      · omega
  exact key m le_rfl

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
