import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Proofs.Common

/-!
# Paper 47 proofs: feedback (Section 8, Appendix F)

Blueprint ids F1–F4.
-/

namespace GenLimit.SampleComplexityNPF.Proofs

open GenLimit.Generic GenLimit.ComplexityBarriers GenLimit.SampleComplexityNPF
open scoped Classical

variable {α : Type*}

/-- F1: with budget `0` nothing is ever asked. -/
theorem transcript_budget_zero (G : FeedbackGenerator α) (L : Set α) (stream : Generic.Stream α)
    (t : ℕ) : transcript G 0 L stream t = [] := by
  induction t with
  | zero => simp [transcript, queryPhase]
  | succ t ih => simp [transcript, ih, queryPhase]

/-- F2: a generator that never asks has an empty transcript. -/
theorem transcript_of_never_asks (G : FeedbackGenerator α)
    (hG : ∀ t xs tr, G.query t xs tr = none) (f : ℕ) (L : Set α) (stream : Generic.Stream α)
    (t : ℕ) : transcript G f L stream t = [] := by
  have hq : ∀ t (xs : Fin t → α) n tr, queryPhase G L t xs n tr = tr := by
    intro t xs n tr
    cases n with
    | zero => rfl
    | succ n => simp [queryPhase, hG]
  induction t with
  | zero => simp [transcript, hq]
  | succ t ih => simp [transcript, hq, ih]

/-- The query phase adds at most its budget (copy of the `Probes` fact). -/
theorem queryPhase_length_le' (G : FeedbackGenerator α) (L : Set α) (t : ℕ) (xs : Fin t → α) :
    ∀ (n : ℕ) (tr : List (QueryRecord α)), (queryPhase G L t xs n tr).length ≤ tr.length + n
  | 0, tr => by simp [queryPhase]
  | n + 1, tr => by
    unfold queryPhase
    cases G.query t xs tr with
    | none => simp
    | some q =>
      have := queryPhase_length_le' G L t xs n
        (tr ++ [⟨t, q, NoiseLossFeedback.membershipAnswer L q⟩])
      simp only [List.length_append, List.length_singleton] at this
      simp only
      omega

/-- At most `f` queries are answered (copy of the `Probes` fact). -/
theorem transcript_length_le' (G : FeedbackGenerator α) (f : ℕ) (L : Set α)
    (stream : Generic.Stream α) : ∀ t, (transcript G f L stream t).length ≤ f
  | 0 => by
    have := queryPhase_length_le' G L 0 (fun i => stream i) f []
    simpa [transcript] using this
  | t + 1 => by
    have ih := transcript_length_le' G f L stream t
    have := queryPhase_length_le' G L (t + 1) (fun i => stream i)
      (f - (transcript G f L stream t).length) (transcript G f L stream t)
    simp only [transcript]
    omega

/-- F3: truncating a generator at `f` queries and running it under a larger
budget `f'` reproduces its budget-`f` run. -/
theorem exists_truncated_feedbackGenerator (G : FeedbackGenerator α) {f f' : ℕ}
    (h : f ≤ f') :
    ∃ G' : FeedbackGenerator α, ∀ L stream t,
      transcript G' f' L stream t = transcript G f L stream t ∧
        feedbackOutput G' f' L stream t = feedbackOutput G f L stream t := by
  let G' : FeedbackGenerator α :=
    ⟨fun t xs tr => if tr.length < f then G.query t xs tr else none, G.output⟩
  have hphase : ∀ (L : Set α) t (xs : Fin t → α) (k : ℕ) (tr : List (QueryRecord α))
      (n' : ℕ), tr.length + k = f → k ≤ n' →
      queryPhase G' L t xs n' tr = queryPhase G L t xs k tr := by
    intro L t xs k
    induction k with
    | zero =>
      intro tr n' hk _
      cases n' with
      | zero => rfl
      | succ n' =>
        have : ¬ tr.length < f := by omega
        simp [queryPhase, G', this]
    | succ k ih =>
      intro tr n' hk hn'
      obtain ⟨m, rfl⟩ : ∃ m, n' = m + 1 := ⟨n' - 1, by omega⟩
      have hlt : tr.length < f := by omega
      simp only [queryPhase, G', hlt, if_true]
      cases G.query t xs tr with
      | none => rfl
      | some q => exact ih _ m (by simp; omega) (by omega)
  refine ⟨G', fun L stream t => ?_⟩
  have htr : transcript G' f' L stream t = transcript G f L stream t := by
    induction t with
    | zero => exact hphase L 0 _ f [] f' (by simp) h
    | succ t ih =>
      simp only [transcript]
      rw [ih]
      have := transcript_length_le' G f L stream t
      exact hphase L (t + 1) _ _ _ _ (by omega) (by omega)
  refine ⟨htr, ?_⟩
  simp only [feedbackOutput, htr]
  rfl

/-- F4: the separating-query strategy (proof of Theorem 5). If every
subcollection with `|F| - f` languages has threshold `m`, then `f`
queries at time `0` reduce to such a subcollection. -/
theorem feedbackMGeneratable_of_subfamilies [Nonempty α] (F : Finset (Set α))
    (hF : ∀ L ∈ F, L.Infinite) (f m : ℕ)
    (hsub : ∀ C' ⊆ F, C'.card = F.card - f → MGeneratable (C' : Set (Set α)) m) :
    FeedbackMGeneratable (F : Set (Set α)) f m := by
  let alive : List (QueryRecord α) → Finset (Set α) := fun tr =>
    F.filter fun L => ∀ r ∈ tr, (r.answer = true ↔ r.query ∈ L)
  have halive_sub : ∀ tr, alive tr ⊆ F := fun tr => Finset.filter_subset _ _
  have hsep : ∀ tr : List (QueryRecord α), 2 ≤ (alive tr).card →
      ∃ x : α, ∃ L₁ ∈ alive tr, ∃ L₂ ∈ alive tr, (x ∈ L₁ ↔ x ∉ L₂) := by
    intro tr h
    obtain ⟨L₁, h₁, L₂, h₂, hne⟩ := Finset.one_lt_card.mp h
    have : ∃ x, ¬ (x ∈ L₁ ↔ x ∈ L₂) := by
      by_contra hc
      push_neg at hc
      exact hne (Set.ext hc)
    obtain ⟨x, hx⟩ := this
    exact ⟨x, L₁, h₁, L₂, h₂, by tauto⟩
  let sepQ : List (QueryRecord α) → Option α := fun tr =>
    if h : 2 ≤ (alive tr).card then some (hsep tr h).choose else none
  have hGsub : ∀ C' : Finset (Set α), ∃ G : Finset α → α, C' ⊆ F → C'.card = F.card - f →
      ∀ L ∈ (C' : Set (Set α)), ∀ X : Finset α, (X : Set α) ⊆ L → m ≤ X.card →
        G X ∈ L \ (X : Set α) := by
    intro C'
    by_cases h : C' ⊆ F ∧ C'.card = F.card - f
    · obtain ⟨G, hG⟩ := hsub C' h.1 h.2
      exact ⟨G, fun _ _ => hG⟩
    · exact ⟨fun _ => Classical.arbitrary α, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose Gs hGs using hGsub
  have hsup : ∀ A : Finset (Set α), ∃ C' : Finset (Set α), A ⊆ F → A.card ≤ F.card - f →
      A ⊆ C' ∧ C' ⊆ F ∧ C'.card = F.card - f := by
    intro A
    by_cases h : A ⊆ F ∧ A.card ≤ F.card - f
    · obtain ⟨u, h1, h2, h3⟩ := Finset.exists_subsuperset_card_eq h.1 h.2 (Nat.sub_le _ _)
      exact ⟨u, fun _ _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨F, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose sup hsupspec using hsup
  let pick : Finset (Set α) → Finset α → α := fun A X =>
    if h : (Support.classIntersection (A : Set (Set α)) \ (X : Set α)).Nonempty then h.some
    else Classical.arbitrary α
  let G : FeedbackGenerator α :=
    { query := fun t _ tr => if t = 0 then sepQ tr else none
      output := fun t xs tr =>
        if 1 ≤ F.card - f then Gs (sup (alive tr)) (Generic.sequenceSample xs)
        else pick (alive tr) (Generic.sequenceSample xs) }
  refine ⟨G, fun K hK stream hs t ht s hts => ?_⟩
  have htruth : ∀ t' (xs : Fin t' → α) n tr, (∀ r ∈ tr, (r.answer = true ↔ r.query ∈ K)) →
      ∀ r ∈ queryPhase G K t' xs n tr, (r.answer = true ↔ r.query ∈ K) := by
    intro t' xs n
    induction n with
    | zero => intro tr h; simpa [queryPhase] using h
    | succ n ih =>
      intro tr h
      simp only [queryPhase]
      cases G.query t' xs tr with
      | none => exact h
      | some q =>
        apply ih
        intro r hr
        rcases List.mem_append.mp hr with hr | hr
        · exact h r hr
        · rw [List.mem_singleton] at hr
          subst hr
          simp [NoiseLossFeedback.membershipAnswer]
  have hcount : ∀ xs : Fin 0 → α, ∀ n tr,
      (alive (queryPhase G K 0 xs n tr)).card ≤ 1 ∨
        (alive (queryPhase G K 0 xs n tr)).card + n ≤ (alive tr).card := by
    intro xs n
    induction n with
    | zero => intro tr; right; simp [queryPhase]
    | succ n ih =>
      intro tr
      by_cases h2 : 2 ≤ (alive tr).card
      · have hq : G.query 0 xs tr = some (hsep tr h2).choose := by simp [G, sepQ, h2]
        simp only [queryPhase, hq]
        obtain ⟨L₁, h₁, L₂, h₂, hx⟩ := (hsep tr h2).choose_spec
        have hsub' : alive (tr ++ [⟨0, (hsep tr h2).choose,
            NoiseLossFeedback.membershipAnswer K (hsep tr h2).choose⟩]) ⊆ alive tr := by
          intro L hL
          simp only [alive, Finset.mem_filter] at hL ⊢
          exact ⟨hL.1, fun r hr => hL.2 r (List.mem_append_left _ hr)⟩
        have hlt : (alive (tr ++ [⟨0, (hsep tr h2).choose,
            NoiseLossFeedback.membershipAnswer K (hsep tr h2).choose⟩])).card <
            (alive tr).card := by
          apply Finset.card_lt_card
          refine ⟨hsub', fun hsup' => ?_⟩
          have hrec : ∀ L ∈ alive tr, (NoiseLossFeedback.membershipAnswer K
              (hsep tr h2).choose = true ↔ (hsep tr h2).choose ∈ L) := by
            intro L hL
            have hL' := (Finset.mem_filter.mp (hsup' hL)).2
            exact hL' _ (List.mem_append_right _ (List.mem_singleton_self _))
          have e1 := hrec L₁ h₁
          have e2 := hrec L₂ h₂
          tauto
        have := ih (tr ++ [⟨0, (hsep tr h2).choose,
            NoiseLossFeedback.membershipAnswer K (hsep tr h2).choose⟩])
        omega
      · have hq : G.query 0 xs tr = none := by simp [G, sepQ, h2]
        simp only [queryPhase, hq]
        left
        omega
  have hconst : ∀ s', transcript G f K stream s' = transcript G f K stream 0 := by
    intro s'
    induction s' with
    | zero => rfl
    | succ s' ih =>
      rw [← ih]
      simp only [transcript]
      generalize f - (transcript G f K stream s').length = n
      cases n with
      | zero => rfl
      | succ n => simp [queryPhase, G]
  set tr := transcript G f K stream s with htr
  have htr0 : tr = queryPhase G K 0 (fun i => stream i) f [] := by
    rw [htr, hconst s]
    rfl
  have hKalive : K ∈ alive tr := by
    simp only [alive, Finset.mem_filter]
    refine ⟨hK, ?_⟩
    rw [htr0]
    exact htruth 0 _ f [] (by simp)
  have hcnt : (alive tr).card ≤ 1 ∨ (alive tr).card + f ≤ F.card := by
    have h := hcount (fun i => stream i) f []
    have hF0 : alive [] = F := by
      simp [alive]
    rw [hF0] at h
    rw [htr0]
    exact h
  have hsamp : (Generic.sample stream s : Set α) ⊆ K :=
    fun x hx => Generic.mem_language_of_mem_sample_of_presents hs hx
  have hc : m ≤ (Generic.sample stream s).card :=
    ht ▸ Finset.card_le_card (Generic.sample_mono hts)
  have hout : feedbackOutput G f K stream s =
      if 1 ≤ F.card - f then Gs (sup (alive tr)) (Generic.sample stream s)
      else pick (alive tr) (Generic.sample stream s) := by
    simp only [feedbackOutput, G, Generic.sequenceSample_prefix, htr]
  rw [hout]
  split_ifs with h1
  · have hle : (alive tr).card ≤ F.card - f := by omega
    obtain ⟨hAC, hCF, hCc⟩ := hsupspec (alive tr) (halive_sub tr) hle
    exact hGs _ hCF hCc K (hAC hKalive) _ hsamp hc
  · have hle1 : (alive tr).card ≤ 1 := by
      rcases hcnt with h | h
      · exact h
      · have := Finset.card_pos.mpr ⟨K, hKalive⟩
        omega
    have hsingle : alive tr = {K} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨hKalive, fun L hL => ?_⟩
      exact Finset.card_le_one.mp hle1 L hL K hKalive
    have hI : Support.classIntersection ((alive tr : Finset (Set α)) : Set (Set α)) = K := by
      rw [hsingle]
      ext x
      simp [Support.classIntersection]
    have hne : (Support.classIntersection ((alive tr : Finset (Set α)) : Set (Set α)) \
        (Generic.sample stream s : Set α)).Nonempty := by
      rw [hI]
      exact ((hF K hK).diff (Generic.sample stream s).finite_toSet).nonempty
    have hpick : pick (alive tr) (Generic.sample stream s) = hne.some := by
      simp only [pick, dif_pos hne]
    rw [hpick]
    have hm := hne.some_mem
    exact ⟨hm.1 K hKalive, hm.2⟩

/-- F5: with no queries the feedback closure core is the positive common core. -/
theorem feedbackClosureCore_nil (C : Generic.LanguageClass α) (S : Finset α) :
    feedbackClosureCore C S [] = Generic.commonCore C S := by
  ext x
  simp [feedbackClosureCore, CharikarPabbaraju.feedbackCommonCore,
    CharikarPabbaraju.feedbackVersionSpace, Generic.commonCore, Generic.versionSpace,
    positiveQueries, negativeQueries]

/-- F6: a finite closure witness `S` gives a budget-0 feedback closure
witness of size `|S|` (present its common core first). -/
theorem isFeedbackClosureWitness_zero_of_closureWitness [Countable α]
    {C : Generic.LanguageClass α} (hC : Generic.UUS C) {S : Finset α}
    (hS : Generic.IsClosureWitness C S) : IsFeedbackClosureWitness C 0 S.card := by
  obtain ⟨⟨K, hKC, hSK⟩, hfin⟩ := hS
  set T := hfin.toFinset with hT
  have hST : (S : Set α) ⊆ T := by
    intro x hx
    rw [hT, Set.Finite.coe_toFinset]
    intro L hL
    exact hL.2 hx
  have hV : ∀ L, L ∈ Generic.versionSpace C T ↔ L ∈ Generic.versionSpace C S := by
    intro L
    constructor
    · rintro ⟨hLC, hTL⟩
      exact ⟨hLC, hST.trans hTL⟩
    · rintro hL
      refine ⟨hL.1, ?_⟩
      intro x hx
      rw [hT, Set.Finite.coe_toFinset] at hx
      exact hx L hL
  have hcore : Generic.commonCore C T = T := by
    ext x
    simp only [Generic.commonCore, Set.mem_setOf_eq, hV]
    rw [hT, Set.Finite.coe_toFinset]
    rfl
  have hTK : ∀ x ∈ T.toList, x ∈ K := by
    intro x hx
    rw [Finset.mem_toList, ← Finset.mem_coe, hT, Set.Finite.coe_toFinset] at hx
    exact hx K ⟨hKC, hSK⟩
  intro G
  obtain ⟨stream, hs, -, hsam⟩ := exists_presents_list T.toList hTK (hC K hKC).nonempty
  have hsamT : Generic.sample stream T.toList.length = T := by
    ext x
    rw [hsam]
    simp
  refine ⟨K, hKC, stream, hs, T.toList.length, ?_, ?_⟩
  · rw [hsamT]
    exact Finset.card_le_card (fun x hx => by exact_mod_cast hST hx)
  · rw [transcript_budget_zero, feedbackClosureCore_nil, hsamT, hcore]

/-- F7: a budget-0 feedback closure witness against any generator yields a
consistent sample of size at least `d` whose common core is inside it. -/
theorem exists_sample_of_isFeedbackClosureWitness_zero [Nonempty α]
    {C : Generic.LanguageClass α} {d : ℕ} (h : IsFeedbackClosureWitness C 0 d) :
    ∃ S : Finset α, d ≤ S.card ∧ (Generic.versionSpace C S).Nonempty ∧
      Generic.commonCore C S ⊆ S := by
  let G : FeedbackGenerator α := ⟨fun _ _ _ => none, fun _ _ _ => Classical.arbitrary α⟩
  obtain ⟨K, hK, stream, hs, t, ht, hcore⟩ := h G
  refine ⟨Generic.sample stream t, ht, ⟨K, hK, fun x hx =>
    Generic.mem_language_of_mem_sample_of_presents hs hx⟩, ?_⟩
  rwa [transcript_budget_zero, feedbackClosureCore_nil] at hcore

/-- F8a: a query phase only appends to the transcript. -/
theorem queryPhase_prefix (G : FeedbackGenerator α) (L : Set α) (t : ℕ) (xs : Fin t → α) :
    ∀ n tr, tr <+: queryPhase G L t xs n tr := by
  intro n
  induction n with
  | zero => intro tr; exact List.prefix_refl _
  | succ n ih =>
    intro tr
    simp only [queryPhase]
    cases G.query t xs tr with
    | none => exact List.prefix_refl _
    | some q => exact (List.prefix_append _ _).trans (ih _)

/-- F8b: the transcript only grows. -/
theorem transcript_prefix_succ (G : FeedbackGenerator α) (f : ℕ) (L : Set α)
    (stream : Generic.Stream α) (t : ℕ) :
    transcript G f L stream t <+: transcript G f L stream (t + 1) := by
  simp only [transcript]
  exact queryPhase_prefix _ _ _ _ _ _

/-- F8c: every recorded answer is truthful for the target. -/
theorem queryPhase_truthful (G : FeedbackGenerator α) (L : Set α) (t : ℕ) (xs : Fin t → α) :
    ∀ n tr, (∀ r ∈ tr, (r.answer = true ↔ r.query ∈ L)) →
      ∀ r ∈ queryPhase G L t xs n tr, (r.answer = true ↔ r.query ∈ L) := by
  intro n
  induction n with
  | zero => intro tr h; simpa [queryPhase] using h
  | succ n ih =>
    intro tr h
    simp only [queryPhase]
    cases G.query t xs tr with
    | none => exact h
    | some q =>
      apply ih
      intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact h r hr
      · rw [List.mem_singleton] at hr
        subst hr
        simp [NoiseLossFeedback.membershipAnswer]

theorem transcript_truthful (G : FeedbackGenerator α) (f : ℕ) (L : Set α)
    (stream : Generic.Stream α) (t : ℕ) :
    ∀ r ∈ transcript G f L stream t, (r.answer = true ↔ r.query ∈ L) := by
  induction t with
  | zero => exact queryPhase_truthful _ _ _ _ _ _ (by simp)
  | succ t ih =>
    simp only [transcript]
    exact queryPhase_truthful _ _ _ _ _ _ ih

/-- F8d: the transcript depends only on the target's answers to the queries
actually asked. -/
theorem queryPhase_congr (G : FeedbackGenerator α) {L L' : Set α} (t : ℕ) (xs : Fin t → α) :
    ∀ n tr, (∀ r ∈ queryPhase G L t xs n tr, (r.query ∈ L ↔ r.query ∈ L')) →
      queryPhase G L' t xs n tr = queryPhase G L t xs n tr := by
  intro n
  induction n with
  | zero => intro tr _; rfl
  | succ n ih =>
    intro tr h
    simp only [queryPhase] at h ⊢
    cases hq : G.query t xs tr with
    | none => rfl
    | some q =>
      rw [hq] at h
      simp only at h ⊢
      have hmem : (⟨t, q, NoiseLossFeedback.membershipAnswer L q⟩ : QueryRecord α) ∈
          queryPhase G L t xs n (tr ++ [⟨t, q, NoiseLossFeedback.membershipAnswer L q⟩]) :=
        (queryPhase_prefix G L t xs n _).subset
          (List.mem_append_right _ (List.mem_singleton_self _))
      have hans : NoiseLossFeedback.membershipAnswer L' q =
          NoiseLossFeedback.membershipAnswer L q := by
        have := h _ hmem
        simp only [NoiseLossFeedback.membershipAnswer]
        exact decide_eq_decide.mpr this.symm
      rw [hans]
      exact ih _ h

theorem transcript_congr (G : FeedbackGenerator α) (f : ℕ) {L L' : Set α}
    {stream stream' : Generic.Stream α} (t : ℕ)
    (hpre : ∀ i, i < t → stream' i = stream i)
    (hagree : ∀ r ∈ transcript G f L stream t, (r.query ∈ L ↔ r.query ∈ L')) :
    transcript G f L' stream' t = transcript G f L stream t := by
  induction t with
  | zero =>
    simp only [transcript] at hagree ⊢
    have hxs : (fun i : Fin 0 => stream' i) = (fun i : Fin 0 => stream i) :=
      funext fun i => Fin.elim0 i
    rw [hxs]
    exact queryPhase_congr G 0 _ _ _ hagree
  | succ t ih =>
    have ih' := ih (fun i hi => hpre i (by omega))
      (fun r hr => hagree r ((transcript_prefix_succ G f L stream t).subset hr))
    simp only [transcript] at hagree ⊢
    rw [ih']
    have hxs : (fun i : Fin (t + 1) => stream' i) = (fun i : Fin (t + 1) => stream i) :=
      funext fun i => hpre i i.isLt
    rw [hxs]
    exact queryPhase_congr G (t + 1) _ _ _ hagree

/-- F8e: the target belongs to the feedback-consistent class. -/
theorem mem_feedbackConsistent (G : FeedbackGenerator α) (f : ℕ) {C : Generic.LanguageClass α}
    {K : Set α} (hK : K ∈ C) {stream : Generic.Stream α} (hs : Generic.Presents stream K)
    (t : ℕ) :
    K ∈ feedbackConsistent C (Generic.sample stream t) (transcript G f K stream t) := by
  have htr := transcript_truthful G f K stream t
  refine ⟨hK, fun x hx => Generic.mem_language_of_mem_sample_of_presents hs hx, ?_, ?_⟩
  · intro x hx
    simp only [positiveQueries, Finset.mem_coe, List.mem_toFinset, List.mem_map,
      List.mem_filter] at hx
    obtain ⟨r, ⟨hr, hra⟩, rfl⟩ := hx
    exact (htr r hr).mp hra
  · intro x hx hxK
    simp only [negativeQueries, List.mem_toFinset, List.mem_map, List.mem_filter] at hx
    obtain ⟨r, ⟨hr, hra⟩, rfl⟩ := hx
    have := (htr r hr).mpr hxK
    simp [this] at hra

/-- F8: a feedback generator with threshold `m` cannot face a sample of
size at least `m` whose feedback closure is inside the sample. -/
theorem not_core_subset_of_generator [Countable α] {C : Generic.LanguageClass α}
    (hC : ∀ L ∈ C, L.Nonempty) {G : FeedbackGenerator α} {f m : ℕ}
    (hG : IsFeedbackUniformGeneratorAt G f C m) {K : Set α} (hK : K ∈ C)
    {stream : Generic.Stream α} (hs : Generic.Presents stream K) {t : ℕ}
    (ht : m ≤ (Generic.sample stream t).card)
    (hcore : feedbackClosureCore C (Generic.sample stream t) (transcript G f K stream t) ⊆
      ↑(Generic.sample stream t)) : False := by
  obtain ⟨t₀, ht₀, hcard⟩ := Generic.exists_sample_card_eq_of_le ht
  set x := feedbackOutput G f K stream t with hx
  have hxS : x ∉ Generic.sample stream t := (hG K hK stream hs t₀ hcard t ht₀).2
  have hxcore : x ∉ feedbackClosureCore C (Generic.sample stream t)
      (transcript G f K stream t) := fun h => hxS (hcore h)
  simp only [feedbackClosureCore, CharikarPabbaraju.feedbackCommonCore, Set.mem_setOf_eq,
    not_forall] at hxcore
  obtain ⟨L', hL', hxL'⟩ := hxcore
  obtain ⟨hL'C, hSL', hpos, hneg⟩ := hL'
  let xs : Fin t → α := fun i => stream i
  have hxs : ∀ i, xs i ∈ L' := fun i =>
    hSL' (Generic.mem_sample_iff.mpr ⟨i, i.isLt, rfl⟩)
  let stream' := Support.prefixThenPresentation xs L' hxs (hC L' hL'C)
  have hs' : Generic.Presents stream' L' := Support.prefixThenPresentation_presents _ _ _ _
  have hpre : ∀ i, i < t → stream' i = stream i := fun i hi =>
    Support.prefixThenPresentation_apply_of_lt _ _ _ _ hi
  have htruth := transcript_truthful G f K stream t
  have hagree : ∀ r ∈ transcript G f K stream t, (r.query ∈ K ↔ r.query ∈ L') := by
    intro r hr
    by_cases ha : r.answer = true
    · have h1 : r.query ∈ K := (htruth r hr).mp ha
      have h2 : r.query ∈ L' := hpos (by
        simp only [positiveQueries, Finset.mem_coe, List.mem_toFinset, List.mem_map,
          List.mem_filter]
        exact ⟨r, ⟨hr, ha⟩, rfl⟩)
      exact ⟨fun _ => h2, fun _ => h1⟩
    · have h1 : r.query ∉ K := fun h => ha ((htruth r hr).mpr h)
      have h2 : r.query ∉ L' := hneg _ (by
        simp only [negativeQueries, List.mem_toFinset, List.mem_map, List.mem_filter]
        exact ⟨r, ⟨hr, by simpa using ha⟩, rfl⟩)
      exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
  have htr' := transcript_congr G f t hpre hagree
  have hsam : ∀ r, r ≤ t → Generic.sample stream' r = Generic.sample stream r := fun r hr =>
    Generic.sample_eq_of_eq_on_prefix fun n hn => hpre n (by omega)
  have hout : feedbackOutput G f L' stream' t = x := by
    simp only [hx, feedbackOutput, htr']
    congr 1
    funext i
    exact hpre i i.isLt
  have := (hG L' hL'C stream' hs' t₀ (by rw [hsam t₀ ht₀]; exact hcard) t ht₀).1
  rw [hout] at this
  exact hxL' this

/-- F9: if some generator's queries always leave a fresh string in the
feedback closure once `m` strings are observed, outputting such a string
gives threshold `m`. -/
theorem feedbackMGeneratable_of_core_not_subset [Nonempty α] (C : Generic.LanguageClass α)
    (f m : ℕ) (G : FeedbackGenerator α)
    (h : ∀ K ∈ C, ∀ stream : Generic.Stream α, Generic.Presents stream K → ∀ t,
      m ≤ (Generic.sample stream t).card →
        ¬ feedbackClosureCore C (Generic.sample stream t) (transcript G f K stream t) ⊆
          ↑(Generic.sample stream t)) :
    FeedbackMGeneratable C f m := by
  let out : (t : ℕ) → (Fin t → α) → List (QueryRecord α) → α := fun t xs tr =>
    if hne : (feedbackClosureCore C (Generic.sequenceSample xs) tr \
        ↑(Generic.sequenceSample xs)).Nonempty then hne.some else Classical.arbitrary α
  let G' : FeedbackGenerator α := ⟨G.query, out⟩
  have hph : ∀ (L : Set α) t (xs : Fin t → α) n tr,
      queryPhase G' L t xs n tr = queryPhase G L t xs n tr := by
    intro L t xs n
    induction n with
    | zero => intro tr; rfl
    | succ n ih =>
      intro tr
      simp only [queryPhase]
      cases G.query t xs tr with
      | none => rfl
      | some q => exact ih _
  have htr : ∀ L stream t, transcript G' f L stream t = transcript G f L stream t := by
    intro L stream t
    induction t with
    | zero => exact hph _ _ _ _ _
    | succ t ih =>
      simp only [transcript]
      rw [ih]
      exact hph _ _ _ _ _
  refine ⟨G', fun K hK stream hs t ht s hts => ?_⟩
  have hc : m ≤ (Generic.sample stream s).card :=
    ht ▸ Finset.card_le_card (Generic.sample_mono hts)
  have hne : (feedbackClosureCore C (Generic.sample stream s) (transcript G f K stream s) \
      ↑(Generic.sample stream s)).Nonempty := Set.diff_nonempty.mpr (h K hK stream hs s hc)
  have hout : feedbackOutput G' f K stream s = hne.some := by
    simp only [feedbackOutput, htr]
    show out s (fun i => stream i) (transcript G f K stream s) = hne.some
    simp only [out, Generic.sequenceSample_prefix, dif_pos hne]
  rw [hout]
  exact ⟨hne.some_mem.1 K (mem_feedbackConsistent G f hK hs s), hne.some_mem.2⟩

end GenLimit.SampleComplexityNPF.Proofs
