import GenLimit.Paper44_StableCertifiableGeneration.Proofs.Certifiable
import GenLimit.Paper44_StableCertifiableGeneration.QueryFeedback

/-!
# Section 4: Theorems 4.5, 4.6 and Proposition B.1

The answer history `answers Q K e n` is P27's truthful feedback; the first
lemmas unfold it. The fixed query schedule `u 0, u 1, …` (a surjection
`ℕ → X`) is used by the generators of Theorems 4.5 and 4.6.
-/

namespace GenLimit.StableCertifiableGeneration

universe u

variable {X : Type u}

/-! ## The interaction history -/

@[simp] theorem answers_length (Q : QueryFeedbackGenerator X) (K : Set X)
    (e : ℕ → X) (n : ℕ) : (answers Q K e n).length = n :=
  FeedbackQueries.sourceQueryFeedback_length _ _ _ _

theorem answers_succ (Q : QueryFeedbackGenerator X) (K : Set X) (e : ℕ → X) (n : ℕ) :
    answers Q K e (n + 1) = answers Q K e n ++
      [FeedbackQueries.membershipAnswer K (Q.query (textPrefix e (n + 1)) (answers Q K e n))] := by
  show FeedbackQueries.sourceQueryFeedback Q.policy K e (n + 1) = _
  rw [FeedbackQueries.sourceQueryFeedback_succ]
  simp only [QueryFeedbackGenerator.policy, ← textPrefix_eq_ofFn]
  rfl

theorem answers_take (Q : QueryFeedbackGenerator X) (K : Set X) (e : ℕ → X)
    {n m : ℕ} (hnm : n ≤ m) : (answers Q K e m).take n = answers Q K e n := by
  induction m, hnm using Nat.le_induction with
  | base => exact List.take_of_length_le (by simp)
  | succ m _ ih =>
    rw [answers_succ, List.take_append_of_le_length (by simp; omega), ih]

theorem answers_getElem (Q : QueryFeedbackGenerator X) (K : Set X) (e : ℕ → X)
    {t n : ℕ} (htn : t < n) (h : t < (answers Q K e n).length) :
    (answers Q K e n)[t] =
      FeedbackQueries.membershipAnswer K (Q.query (textPrefix e (t + 1)) (answers Q K e t)) := by
  have h1 := answers_take Q K e (n := t + 1) (m := n) htn
  rw [answers_succ] at h1
  have h2 : (answers Q K e n)[t] = ((answers Q K e n).take (t + 1))[t]'(by simp; omega) := by
    rw [List.getElem_take]
  have h3 := List.getElem_of_eq h1 (show t < (List.take (t + 1) (answers Q K e n)).length by
    simp; omega)
  rw [h2, h3]
  simp

/-- The reconstructed queries are the queries actually asked. -/
theorem queriesOf_answers (Q : QueryFeedbackGenerator X) (K : Set X) (e : ℕ → X) (n : ℕ) :
    queriesOf Q (textPrefix e n) (answers Q K e n) =
      (List.range n).map fun t => Q.query (textPrefix e (t + 1)) (answers Q K e t) := by
  unfold queriesOf
  rw [answers_length]
  apply List.map_congr_left
  intro t ht
  have ht' : t < n := List.mem_range.1 ht
  have hp : textPrefix e (t + 1) <+: textPrefix e n := textPrefix_prefix e ht'
  have : (textPrefix e n).take (t + 1) = textPrefix e (t + 1) := by
    have := List.prefix_iff_eq_take.1 hp
    simpa using this.symm
  rw [this, answers_take Q K e ht'.le]

/-- Every recorded answer is the truthful membership answer for its query. -/
theorem answer_eq_membership_of_mem_zip (Q : QueryFeedbackGenerator X) (K : Set X)
    (e : ℕ → X) (n : ℕ) {y : X} {b : Bool}
    (h : (y, b) ∈ (queriesOf Q (textPrefix e n) (answers Q K e n)).zip (answers Q K e n)) :
    b = FeedbackQueries.membershipAnswer K y := by
  obtain ⟨i, hi, hieq⟩ := List.getElem_of_mem h
  rw [List.getElem_zip] at hieq
  simp only [Prod.mk.injEq] at hieq
  obtain ⟨hy, hb⟩ := hieq
  have hin : i < n := by simp [queriesOf] at hi; omega
  rw [← hb, answers_getElem Q K e hin, ← hy]
  simp [queriesOf_answers]

theorem positiveInfo_subset (Q : QueryFeedbackGenerator X) {K : Set X} {e : ℕ → X}
    {n : ℕ} (hpre : supp (textPrefix e n) ⊆ K) :
    positiveInfo Q (textPrefix e n) (answers Q K e n) ⊆ K := by
  rintro x (hx | hx)
  · exact hpre hx
  · have := answer_eq_membership_of_mem_zip Q K e n hx
    exact (FeedbackQueries.membershipAnswer_eq_true_iff K x).1 this.symm

theorem negativeInfo_disjoint (Q : QueryFeedbackGenerator X) (K : Set X) (e : ℕ → X)
    (n : ℕ) : Disjoint (negativeInfo Q (textPrefix e n) (answers Q K e n)) K := by
  rw [Set.disjoint_left]
  intro x hx hxK
  have := answer_eq_membership_of_mem_zip Q K e n hx
  have h2 := (FeedbackQueries.membershipAnswer_eq_true_iff K x).2 hxK
  rw [h2] at this
  exact Bool.false_ne_true this

theorem positiveInfo_finite (Q : QueryFeedbackGenerator X) (σ : List X) (α : List Bool) :
    (positiveInfo Q σ α).Finite := by
  refine (supp_finite σ).union ((List.finite_toSet (queriesOf Q σ α)).subset ?_)
  intro y hy
  exact (List.of_mem_zip hy).1

theorem negativeInfo_finite (Q : QueryFeedbackGenerator X) (σ : List X) (α : List Bool) :
    (negativeInfo Q σ α).Finite := by
  refine ((List.finite_toSet (queriesOf Q σ α)).subset ?_)
  intro y hy
  exact (List.of_mem_zip hy).1

/-- A query asked in round `t + 1 ≤ n` is recorded in the positive or the
negative information at round `n`, according to its membership in `K`. -/
theorem query_mem_info (Q : QueryFeedbackGenerator X) (K : Set X) (e : ℕ → X)
    {t n : ℕ} (htn : t < n) :
    let y := Q.query (textPrefix e (t + 1)) (answers Q K e t)
    (y ∈ K → y ∈ positiveInfo Q (textPrefix e n) (answers Q K e n)) ∧
      (y ∉ K → y ∈ negativeInfo Q (textPrefix e n) (answers Q K e n)) := by
  intro y
  have hmem : (y, FeedbackQueries.membershipAnswer K y) ∈
      (queriesOf Q (textPrefix e n) (answers Q K e n)).zip (answers Q K e n) := by
    rw [List.mem_iff_getElem]
    refine ⟨t, by simp [queriesOf]; exact htn, ?_⟩
    rw [List.getElem_zip, answers_getElem Q K e htn]
    simp [queriesOf_answers, y]
  constructor
  · intro hy
    right
    rwa [(FeedbackQueries.membershipAnswer_eq_true_iff K y).2 hy] at hmem
  · intro hy
    have : FeedbackQueries.membershipAnswer K y = false := by
      by_contra h
      exact hy ((FeedbackQueries.membershipAnswer_eq_true_iff K y).1 (by simpa using h))
    rwa [this] at hmem

/-! ## The fixed query schedule -/

/-- The generator that queries `u |α|` in each round (the `(t+1)`-st query is
`u t`) and outputs `out α`. -/
def scheduledQueryGenerator (u : ℕ → X) (out : List X → List Bool → Set X)
    (hout : ∀ σ α, (out σ α).Infinite) : QueryFeedbackGenerator X where
  query _ α := u α.length
  output := out
  output_infinite := hout

theorem scheduled_answers_get (u : ℕ → X) (out : List X → List Bool → Set X)
    (hout : ∀ σ α, (out σ α).Infinite) (K : Set X) (e : ℕ → X) (n : ℕ) :
    answers (scheduledQueryGenerator u out hout) K e n =
      (List.range n).map fun t => FeedbackQueries.membershipAnswer K (u t) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [answers_succ, ih, List.range_succ, List.map_append]
    simp [scheduledQueryGenerator]

/-! ## Theorem 4.5 -/

theorem limitQ_of_stableQ {H : Set (Set X)} (h : StablyGeneratableWithQueries H) :
    LimitGeneratableWithQueries H := by
  obtain ⟨Q, hQ⟩ := h
  refine ⟨Q, fun K hK e he => ?_⟩
  obtain ⟨n₀, hn₀⟩ := hQ K hK e he
  exact ⟨n₀, fun n hn => by rw [(hn₀ n hn).1]; exact (hn₀ n hn).2⟩

/-- (ii) ⇒ (iii): all outputs of a successful query-feedback generator form a
countable inner cover. -/
theorem innerCover_of_limitQ [Countable X] {H : Set (Set X)} (hH : Generic.UUS H)
    (h : LimitGeneratableWithQueries H) : FeedbackQueries.HasCountableInnerCover H := by
  obtain ⟨Q, hQ⟩ := h
  letI : Nonempty (List X × List Bool) := ⟨([], [])⟩
  refine ⟨FeedbackQueries.CountableInnerCover.ofCountableFamily
    (fun p : List X × List Bool => Q.output p.1 p.2) (fun p => Q.output_infinite _ _)
    (fun K hK => ?_)⟩
  obtain ⟨e, he⟩ := exists_enumeration (hH K hK)
  obtain ⟨n₀, hn₀⟩ := hQ K hK e he
  exact ⟨(textPrefix e n₀, answers Q K e n₀), hn₀ n₀ le_rfl⟩

/-- The output of the cover search: the first cover element that avoids every
negatively answered query point (or `univ` if there is none). -/
noncomputable def coverSearchOut {H : Set (Set X)} (C : FeedbackQueries.CountableInnerCover H)
    (u : ℕ → X) (_σ : List X) (α : List Bool) : Set X := by
  classical
  exact if h : ∃ i, ∀ t (ht : t < α.length), α[t] = false → u t ∉ C.cover i then
    C.cover (Nat.find h) else Set.univ

theorem coverSearchOut_infinite [Infinite X] {H : Set (Set X)}
    (C : FeedbackQueries.CountableInnerCover H) (u : ℕ → X) (σ : List X) (α : List Bool) :
    (coverSearchOut C u σ α).Infinite := by
  classical
  unfold coverSearchOut
  split_ifs
  · exact C.infinite_cover _
  · exact Set.infinite_univ

theorem scheduled_good_iff {H : Set (Set X)} (C : FeedbackQueries.CountableInnerCover H)
    (u : ℕ → X) (out : List X → List Bool → Set X) (hout : ∀ σ α, (out σ α).Infinite)
    (K : Set X) (e : ℕ → X) (n i : ℕ) :
    (∀ t (ht : t < (answers (scheduledQueryGenerator u out hout) K e n).length),
        (answers (scheduledQueryGenerator u out hout) K e n)[t] = false → u t ∉ C.cover i) ↔
      ∀ t < n, u t ∈ C.cover i → u t ∈ K := by
  have hq : ∀ t (htn : t < n) (h : t < (answers (scheduledQueryGenerator u out hout) K e n).length),
      (answers (scheduledQueryGenerator u out hout) K e n)[t] =
        FeedbackQueries.membershipAnswer K (u t) := by
    intro t htn h
    rw [answers_getElem _ K e htn h]
    simp [scheduledQueryGenerator]
  constructor
  · intro h t htn hu
    by_contra hK
    have hf : FeedbackQueries.membershipAnswer K (u t) = false := by
      by_contra hne
      exact hK ((FeedbackQueries.membershipAnswer_eq_true_iff K _).1 (by simpa using hne))
    exact h t (by simpa using htn) (by rw [hq t htn]; exact hf) hu
  · intro h t ht hf hu
    have htn : t < n := by simpa using ht
    rw [hq t htn] at hf
    have := (FeedbackQueries.membershipAnswer_eq_true_iff K _).2 (h t htn hu)
    rw [this] at hf
    exact Bool.noConfusion hf

/-- (iii) ⇒ (i): query `u t` in round `t + 1`; output the first cover element
that avoids every negatively answered point. -/
theorem stableQ_of_innerCover [Countable X] [Infinite X] {H : Set (Set X)}
    (h : FeedbackQueries.HasCountableInnerCover H) : StablyGeneratableWithQueries H := by
  classical
  obtain ⟨C⟩ := h
  obtain ⟨u, hu⟩ := exists_surjective_nat X
  let Q := scheduledQueryGenerator u (coverSearchOut C u) (coverSearchOut_infinite C u)
  refine ⟨Q, fun K hK e he => ?_⟩
  -- P n i : index i has not been refuted by round n
  let P : ℕ → ℕ → Prop := fun n i => ∀ t < n, u t ∈ C.cover i → u t ∈ K
  have hout : ∀ n, roundOutput Q K e n =
      if h : ∃ i, P n i then C.cover (Nat.find h) else Set.univ := by
    intro n
    have hiff : ∀ i, (∀ t (ht : t < (answers Q K e n).length),
        (answers Q K e n)[t] = false → u t ∉ C.cover i) ↔ P n i :=
      fun i => scheduled_good_iff C u _ _ K e n i
    have hex : (∃ i, ∀ t (ht : t < (answers Q K e n).length),
        (answers Q K e n)[t] = false → u t ∉ C.cover i) ↔ ∃ i, P n i :=
      exists_congr hiff
    show coverSearchOut C u (textPrefix e n) (answers Q K e n) = _
    unfold coverSearchOut
    by_cases hP : ∃ i, P n i
    · rw [dif_pos (hex.2 hP), dif_pos hP]
      congr 1
      apply le_antisymm
      · apply Nat.find_min'
        exact (hiff _).2 (Nat.find_spec hP)
      · apply Nat.find_min'
        exact (hiff _).1 (Nat.find_spec (hex.2 hP))
    · rw [dif_neg (fun h' => hP (hex.1 h')), dif_neg hP]
  have hex : ∃ i, C.cover i ⊆ K := C.contained K hK
  let istar := Nat.find hex
  have hstar : C.cover istar ⊆ K := Nat.find_spec hex
  have hPstar : ∀ n, P n istar := fun n t _ hut => hstar hut
  have hmin : ∀ i < istar, ∃ t, ∀ n, t < n → ¬ P n i := by
    intro i hi
    have hnot : ¬ C.cover i ⊆ K := Nat.find_min hex hi
    rw [Set.not_subset] at hnot
    obtain ⟨z, hz, hzK⟩ := hnot
    obtain ⟨t, rfl⟩ := hu z
    exact ⟨t, fun n hn hPn => hzK (hPn t hn hz)⟩
  have hthr : ∀ m, m ≤ istar → ∃ N, ∀ n, N ≤ n → ∀ i < m, ¬ P n i := by
    intro m
    induction m with
    | zero => intro _; exact ⟨0, fun _ _ i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hm
      obtain ⟨N, hN⟩ := ih (by omega)
      obtain ⟨t, ht⟩ := hmin m (by omega)
      refine ⟨max N (t + 1), fun n hn i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact hN n (le_trans (le_max_left _ _) hn) i hi
      · exact ht n (by have := le_trans (le_max_right _ _) hn; omega)
  obtain ⟨N, hN⟩ := hthr istar le_rfl
  have hval : ∀ n, N ≤ n → roundOutput Q K e n = C.cover istar := by
    intro n hn
    rw [hout n]
    have hex' : ∃ i, P n i := ⟨istar, hPstar n⟩
    rw [dif_pos hex']
    congr 1
    apply le_antisymm
    · exact Nat.find_min' hex' (hPstar n)
    · by_contra hlt
      exact hN n hn _ (not_le.1 hlt) (Nat.find_spec hex')
  refine ⟨N, fun n hn => ?_⟩
  rw [hval n hn, hval N le_rfl]
  exact ⟨rfl, hstar⟩

/-! ## Theorem 4.6 -/

theorem signedWitnesses_of_certQ [Countable X] {H : Set (Set X)} (hH : Generic.UUS H)
    (h : CertifiablyGeneratableWithQueries H) : HasSignedCertifyingWitnesses H := by
  obtain ⟨Q, c, hsound, hcert⟩ := h
  intro K hK
  obtain ⟨e, he⟩ := exists_enumeration (hH K hK)
  obtain ⟨n, hn⟩ := hcert K hK e he
  have hpos := positiveInfo_finite Q (textPrefix e n) (answers Q K e n)
  have hneg := negativeInfo_finite Q (textPrefix e n) (answers Q K e n)
  refine ⟨hpos.toFinset, hneg.toFinset, ?_, ?_, ?_⟩
  · rw [Set.Finite.coe_toFinset]
    exact positiveInfo_subset Q (he.supp_textPrefix_subset n)
  · rw [Set.Finite.coe_toFinset]
    exact negativeInfo_disjoint Q K e n
  · rw [Set.Finite.coe_toFinset, Set.Finite.coe_toFinset]
    exact (Q.output_infinite _ _).mono (hsound K hK e he n hn)

/-! ## Helpers for Theorem 4.6 -/

/-- The core output of the signed-version-space generator. -/
noncomputable def signedCoreOut (H : Set (Set X)) (Q₀ : QueryFeedbackGenerator X)
    (σ : List X) (α : List Bool) : Set X := by
  classical
  exact if (Generic.subclassCore
      (signedVersionSpace H (positiveInfo Q₀ σ α) (negativeInfo Q₀ σ α))).Infinite then
    Generic.subclassCore
      (signedVersionSpace H (positiveInfo Q₀ σ α) (negativeInfo Q₀ σ α)) else Set.univ

theorem signedCoreOut_infinite [Infinite X] (H : Set (Set X)) (Q₀ : QueryFeedbackGenerator X)
    (σ : List X) (α : List Bool) : (signedCoreOut H Q₀ σ α).Infinite := by
  classical
  unfold signedCoreOut
  split_ifs with h
  · exact h
  · exact Set.infinite_univ

theorem subclassCore_mono {V W : Set (Set X)} (h : V ⊆ W) :
    Generic.subclassCore W ⊆ Generic.subclassCore V :=
  fun _ hx L hL => hx L (h hL)

theorem certQ_of_signedWitnesses [Countable X] [Infinite X] {H : Set (Set X)}
    (h : HasSignedCertifyingWitnesses H) : CertifiablyGeneratableWithQueries H := by
  classical
  obtain ⟨u, hu⟩ := exists_surjective_nat X
  let Q₀ := scheduledQueryGenerator u (fun _ _ => (Set.univ : Set X)) (fun _ _ => Set.infinite_univ)
  let Q := scheduledQueryGenerator u (signedCoreOut H Q₀) (signedCoreOut_infinite H Q₀)
  let c : List X → List Bool → Bool := fun σ α =>
    decide ((Generic.subclassCore
      (signedVersionSpace H (positiveInfo Q₀ σ α) (negativeInfo Q₀ σ α))).Infinite)
  refine ⟨Q, c, ?_, ?_⟩
  · intro K hK e he n hc
    have hinf : (Generic.subclassCore (signedVersionSpace H
        (positiveInfo Q₀ (textPrefix e n) (answers Q K e n))
        (negativeInfo Q₀ (textPrefix e n) (answers Q K e n)))).Infinite := by
      simpa [c] using hc
    show signedCoreOut H Q₀ (textPrefix e n) (answers Q K e n) ⊆ _
    unfold signedCoreOut
    rw [if_pos hinf]
    exact Set.Subset.rfl
  · intro K hK e he
    obtain ⟨P, N, hPK, hNK, hcore⟩ := h K hK
    have hmem : K ∈ signedVersionSpace H (↑P : Set X) ↑N := ⟨hK, hPK, hNK.symm⟩
    let t : X → ℕ := fun x => Classical.choose (hu x)
    have ht : ∀ x, u (t x) = x := fun x => Classical.choose_spec (hu x)
    refine ⟨(P ∪ N).sup t + 1, ?_⟩
    have hlt : ∀ x ∈ P ∪ N, t x < (P ∪ N).sup t + 1 := fun x hx =>
      Nat.lt_succ_of_le (Finset.le_sup (f := t) hx)
    have hq : ∀ x, t x < (P ∪ N).sup t + 1 → u (t x) =
        Q.query (textPrefix e (t x + 1)) (answers Q K e (t x)) := by
      intro x _
      simp [Q, scheduledQueryGenerator]
    set n := (P ∪ N).sup t + 1
    have hsub : signedVersionSpace H (positiveInfo Q (textPrefix e n) (answers Q K e n))
        (negativeInfo Q (textPrefix e n) (answers Q K e n)) ⊆
        signedVersionSpace H (↑P : Set X) ↑N := by
      rintro L ⟨hLH, hPL, hLN⟩
      refine ⟨hLH, fun x hx => hPL ?_, ?_⟩
      · have hxK : x ∈ K := hPK hx
        have := (query_mem_info Q K e (t := t x) (n := n)
          (hlt x (Finset.mem_union_left _ hx))).1
        simp only at this
        rw [← hq x (hlt x (Finset.mem_union_left _ hx)), ht] at this
        exact this hxK
      · rw [Set.disjoint_left]
        intro x hxL hxN
        have hxN' : x ∈ N := hxN
        have hxK : x ∉ K := fun hxK => (Set.disjoint_left.1 hNK) hxN' hxK
        have := (query_mem_info Q K e (t := t x) (n := n)
          (hlt x (Finset.mem_union_right _ hxN'))).2
        simp only at this
        rw [← hq x (hlt x (Finset.mem_union_right _ hxN')), ht] at this
        exact Set.disjoint_left.1 hLN hxL (this hxK)
    have hinf := hcore.mono (subclassCore_mono hsub)
    exact decide_eq_true hinf

/-! ## Proposition B.1 and the arrows into and out of the query notions -/

/-- Proposition B.1 (core): signed certifying witnesses give a stable
generator without feedback. -/
theorem stable_of_signedWitnesses [Countable X] [Infinite X] {H : Set (Set X)}
    (h : HasSignedCertifyingWitnesses H) : StablyGeneratable H := by
  classical
  obtain ⟨s, hs⟩ := exists_surjective_nat (Finset X × Finset X)
  let Good : List X → ℕ → Prop := fun σ k =>
    (↑(s k).1 : Set X) ⊆ supp σ ∧ Disjoint (↑(s k).2 : Set X) (supp σ) ∧
      (Generic.subclassCore (signedVersionSpace H ↑(s k).1 ↑(s k).2)).Infinite
  let F : ℕ → Set X := fun k => Generic.subclassCore (signedVersionSpace H ↑(s k).1 ↑(s k).2)
  let G : List X → Set X := fun σ => if h : ∃ k, Good σ k then F (Nat.find h) else Set.univ
  have Ginf : ∀ σ, (G σ).Infinite := by
    intro σ
    by_cases hσ : ∃ k, Good σ k
    · simp only [G, dif_pos hσ]
      exact (Nat.find_spec hσ).2.2
    · simp only [G, dif_neg hσ]
      exact Set.infinite_univ
  refine ⟨⟨G, Ginf⟩, fun K hK e he => ?_⟩
  let Gk : ℕ → Prop := fun k =>
    (↑(s k).1 : Set X) ⊆ K ∧ Disjoint (↑(s k).2 : Set X) K ∧ (F k).Infinite
  have hev : ∀ k, ∃ n₀, ∀ n, n₀ ≤ n → (Good (textPrefix e n) k ↔ Gk k) := by
    intro k
    by_cases hG : Gk k
    · obtain ⟨n₀, hn₀⟩ := he.eventually_subset (s k).1 hG.1
      exact ⟨n₀, fun n hn => ⟨fun _ => hG, fun _ =>
        ⟨hn₀ n hn, hG.2.1.mono_right (he.supp_textPrefix_subset n), hG.2.2⟩⟩⟩
    · have : ∃ n₀, ∀ n, n₀ ≤ n → ¬ Good (textPrefix e n) k := by
        by_cases hP : (↑(s k).1 : Set X) ⊆ K
        · by_cases hD : Disjoint (↑(s k).2 : Set X) K
          · exact ⟨0, fun n _ hg => hG ⟨hP, hD, hg.2.2⟩⟩
          · rw [Set.not_disjoint_iff] at hD
            obtain ⟨x, hxN, hxK⟩ := hD
            obtain ⟨n₀, hn₀⟩ := he.eventually_mem hxK
            exact ⟨n₀, fun n hn hg => Set.disjoint_left.1 hg.2.1 hxN (hn₀ n hn)⟩
        · exact ⟨0, fun n _ hg => hP (hg.1.trans (he.supp_textPrefix_subset n))⟩
      obtain ⟨n₀, hn₀⟩ := this
      exact ⟨n₀, fun n hn => iff_of_false (hn₀ n hn) hG⟩
  have hthr : ∀ m, ∃ N, ∀ n, N ≤ n → ∀ k < m, (Good (textPrefix e n) k ↔ Gk k) := by
    intro m
    induction m with
    | zero => exact ⟨0, fun _ _ k hk => absurd hk (Nat.not_lt_zero _)⟩
    | succ m ih =>
      obtain ⟨N, hN⟩ := ih
      obtain ⟨N', hN'⟩ := hev m
      refine ⟨max N N', fun n hn k hk => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · exact hN n (le_trans (le_max_left _ _) hn) k hk
      · exact hN' n (le_trans (le_max_right _ _) hn)
  obtain ⟨P, N, hPK, hNK, hcore⟩ := h K hK
  obtain ⟨k₀, hk₀⟩ := hs (P, N)
  have hGk₀ : Gk k₀ := by
    simp only [Gk, F, hk₀]
    exact ⟨hPK, hNK, hcore⟩
  have hex : ∃ k, Gk k := ⟨k₀, hGk₀⟩
  have hkle : Nat.find hex ≤ k₀ := Nat.find_min' hex hGk₀
  obtain ⟨N₀, hN₀⟩ := hthr (k₀ + 1)
  have hval : ∀ n, N₀ ≤ n → G (textPrefix e n) = F (Nat.find hex) := by
    intro n hn
    have hexn : ∃ k, Good (textPrefix e n) k :=
      ⟨k₀, (hN₀ n hn k₀ (Nat.lt_succ_self _)).2 hGk₀⟩
    have hfind : Nat.find hexn = Nat.find hex := by
      apply le_antisymm
      · exact Nat.find_min' hexn ((hN₀ n hn _ (by omega)).2 (Nat.find_spec hex))
      · have hm : Nat.find hexn ≤ k₀ :=
          Nat.find_min' hexn ((hN₀ n hn k₀ (Nat.lt_succ_self _)).2 hGk₀)
        exact Nat.find_min' hex ((hN₀ n hn _ (by omega)).1 (Nat.find_spec hexn))
    simp only [G, dif_pos hexn, hfind]
  refine ⟨N₀, fun n hn => ⟨?_, ?_⟩⟩
  · show G (textPrefix e n) = G (textPrefix e N₀)
    rw [hval n hn, hval N₀ le_rfl]
  show G (textPrefix e N₀) ⊆ K
  rw [hval N₀ le_rfl]
  obtain ⟨hP', hD', _⟩ := Nat.find_spec hex
  exact fun x hx => hx K ⟨hK, hP', hD'.symm⟩

/-- Certifiable generation gives certifiable generation with query feedback
(ignore the answers). -/
theorem certQ_of_certifiable [Nonempty X] {H : Set (Set X)}
    (h : CertifiablyGeneratable H) : CertifiablyGeneratableWithQueries H := by
  obtain ⟨G, c, hsound, hcert⟩ := h
  let Q : QueryFeedbackGenerator X :=
    ⟨fun _ _ => Classical.arbitrary X, fun σ _ => G σ, fun σ _ => G.infinite_toFun σ⟩
  refine ⟨Q, fun σ _ => c σ, ?_, ?_⟩
  · intro K hK e he n hc x hx L hL
    obtain ⟨hLH, hPL, _⟩ := hL
    have hsupp : supp (textPrefix e n) ⊆ L := fun y hy => hPL (Or.inl hy)
    exact hsound _ hc L hLH hsupp hx
  · intro K hK e he
    obtain ⟨n, hn⟩ := hcert K hK e he
    exact ⟨n, hn⟩

/-- Generation in the limit gives generation in the limit with query feedback
(ignore the answers). -/
theorem limitQ_of_limit [Nonempty X] {H : Set (Set X)} (h : LimitGeneratable H) :
    LimitGeneratableWithQueries H := by
  obtain ⟨G, hG⟩ := h
  let Q : QueryFeedbackGenerator X :=
    ⟨fun _ _ => Classical.arbitrary X, fun σ _ => G σ, fun σ _ => G.infinite_toFun σ⟩
  exact ⟨Q, fun K hK e he => hG K hK e he⟩

/-- Theorem 4.5. -/
theorem stableQ_iff_limitQ_iff_innerCover [Countable X] [Infinite X] {H : Set (Set X)}
    (hH : Generic.UUS H) :
    (StablyGeneratableWithQueries H ↔ LimitGeneratableWithQueries H) ∧
      (LimitGeneratableWithQueries H ↔ FeedbackQueries.HasCountableInnerCover H) :=
  ⟨⟨limitQ_of_stableQ, fun h => stableQ_of_innerCover (innerCover_of_limitQ hH h)⟩,
    ⟨innerCover_of_limitQ hH, fun h => limitQ_of_stableQ (stableQ_of_innerCover h)⟩⟩

/-- Theorem 4.6. -/
theorem certQ_iff_signedWitnesses [Countable X] [Infinite X] {H : Set (Set X)}
    (hH : Generic.UUS H) :
    CertifiablyGeneratableWithQueries H ↔ HasSignedCertifyingWitnesses H :=
  ⟨signedWitnesses_of_certQ hH, certQ_of_signedWitnesses⟩

/-- Proposition B.1. -/
theorem stablyGeneratable_of_certQ [Countable X] [Infinite X] {H : Set (Set X)}
    (hH : Generic.UUS H) (h : CertifiablyGeneratableWithQueries H) : StablyGeneratable H :=
  stable_of_signedWitnesses (signedWitnesses_of_certQ hH h)

end GenLimit.StableCertifiableGeneration
