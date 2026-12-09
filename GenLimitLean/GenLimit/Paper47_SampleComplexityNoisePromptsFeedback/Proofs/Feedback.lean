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

end GenLimit.SampleComplexityNPF.Proofs
