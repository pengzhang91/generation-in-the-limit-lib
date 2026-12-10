import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Results.Overview

/-!
# Paper 47: non-vacuity probes

Small facts, proved outright, checking that the paper-local definitions are
neither vacuous nor trivially satisfied: partial order is a real restriction
on NFAs, each of the three generation notions holds for a trivial collection
and fails for a collection containing a finite language, noise changes the
answer, the query budget is enforced, and answers are truthful.
-/

namespace GenLimit.SampleComplexityNPF.Probes

open GenLimit.SampleComplexityNPF

/-! ## Partially-ordered automata (Definition 7) -/

/-- An NFA with at most one state is partially ordered. -/
theorem isPartiallyOrdered_of_subsingleton {σ Q : Type*} [Subsingleton Q] (M : NFA σ Q) :
    IsPartiallyOrdered M :=
  fun q q' _ _ => Subsingleton.elim q q'

/-- The two-state automaton that changes state on every letter. -/
def swapNFA : NFA Bool (Fin 2) where
  step q _ := {r | r ≠ q}
  start := {0}
  accept := {0}

/-- The state-changing automaton is not partially ordered. -/
theorem swapNFA_not_isPartiallyOrdered : ¬ IsPartiallyOrdered swapNFA := by
  intro h
  have h01 : Reaches swapNFA 0 1 := ⟨[true], by simp [swapNFA]⟩
  have h10 : Reaches swapNFA 1 0 := ⟨[true], by simp [swapNFA]⟩
  exact absurd (h 0 1 h01 h10) (by decide)

/-- Every state reachable in Theorem 7's counting automaton has a larger index. -/
theorem countNFA_le_of_mem_evalFrom (b : Bool) (s : ℕ) (q : Fin s) (w : List Bool) :
    ∀ q' ∈ (countNFA b s).evalFrom {q} w, q.val ≤ q'.val := by
  induction w using List.reverseRecOn with
  | nil => intro q' hq'; simp at hq'; rw [hq']
  | append_singleton w c ih =>
    intro q' hq'
    rw [NFA.evalFrom_append_singleton, NFA.mem_stepSet] at hq'
    obtain ⟨r, hr, hstep⟩ := hq'
    have := ih r hr
    by_cases hc : c = b
    · simp only [countNFA, hc, if_true, Set.mem_setOf_eq] at hstep
      omega
    · simp only [countNFA, hc, if_false, Set.mem_singleton_iff] at hstep
      rw [hstep]
      exact this

/-- Theorem 7's counting automaton is partially ordered. -/
theorem countNFA_isPartiallyOrdered (b : Bool) (s : ℕ) :
    IsPartiallyOrdered (countNFA b s) := by
  rintro q q' ⟨w, hw⟩ ⟨w', hw'⟩
  exact Fin.ext (le_antisymm (countNFA_le_of_mem_evalFrom b s q w q' hw)
    (countNFA_le_of_mem_evalFrom b s q' w' q hw'))

/-- Theorem 7's language is infinite (all words with no occurrence of `b`). -/
theorem countAtMost_infinite (b : Bool) (s : ℕ) : (countAtMost b s).Infinite := by
  have hinj : Function.Injective fun n : ℕ => List.replicate n (!b) := by
    intro m n h
    simpa using congrArg List.length h
  refine Set.infinite_of_injective_forall_mem hinj fun n => ?_
  simp [countAtMost, List.count_replicate]

/-! ## Noisy generation (Definition 13) -/

/-- Output one more than the largest observation. -/
def succMaxGenerator : Generic.Generator ℕ :=
  fun t xs => Finset.univ.sup (fun i : Fin t => xs i) + 1

theorem succMax_not_mem_sample (stream : Generic.Stream ℕ) (t : ℕ) :
    Generic.output succMaxGenerator stream t ∉ Generic.sample stream t := by
  intro h
  obtain ⟨s, hs, hseq⟩ := Generic.mem_sample_iff.mp h
  have hle : stream s ≤ Finset.univ.sup (fun i : Fin t => stream i) :=
    Finset.le_sup (f := fun i : Fin t => stream i) (Finset.mem_univ ⟨s, hs⟩)
  simp only [Generic.output, succMaxGenerator] at hseq
  omega

/-- `{ℕ}` is uniformly `m`-generatable at every noise level `k`. -/
theorem noisy_univ (k m : ℕ) : NoisyMGeneratable ({Set.univ} : Set (Set ℕ)) k m :=
  ⟨succMaxGenerator, fun L hL stream _ _ _ s _ => by
    rw [Set.mem_singleton_iff.mp hL]
    exact ⟨trivial, succMax_not_mem_sample stream s⟩⟩

/-- Definition 13 is not trivial: a finite target defeats every generator. -/
theorem not_noisy_singleton_zero (k : ℕ) :
    ¬ NoisyMGeneratable ({{0}} : Set (Set ℕ)) k 1 := by
  rintro ⟨G, hG⟩
  have hpres : Generic.OccurrenceContaminatedPresentationAtMost (fun _ => 0) {0} k := by
    refine ⟨?_, ?_, ?_⟩
    · simp [Generic.ViolationIndices]
    · simp [Generic.ViolationIndices]
    · intro x hx
      exact ⟨0, (Set.mem_singleton_iff.mp hx).symm⟩
  have hsample : Generic.sample (fun _ : ℕ => (0 : ℕ)) 1 = {0} := by
    ext x
    simp [Generic.mem_sample_iff, eq_comm]
  obtain ⟨hin, hout⟩ := hG {0} rfl (fun _ => 0) hpres 1 (by rw [hsample]; rfl) 1 le_rfl
  rw [hsample] at hout
  exact hout (by simpa using hin)

/-- The even numbers. -/
def evens : Set ℕ := {n | n % 2 = 0}

/-- The odd numbers. -/
def odds : Set ℕ := {n | n % 2 = 1}

/-- Noise matters: `{evens, odds}` is not `1`-generatable at noise level `1`
(the first observation may be the noisy one). -/
theorem not_noisy_evens_odds : ¬ NoisyMGeneratable ({evens, odds} : Set (Set ℕ)) 1 1 := by
  rintro ⟨G, hG⟩
  let se : Generic.Stream ℕ := fun n => match n with
    | 0 => 1
    | n + 1 => 2 * n
  let so : Generic.Stream ℕ := fun n => 2 * n + 1
  have hviol : Generic.ViolationIndices se (fun x => x ∈ evens) = {0} := by
    ext t
    cases t with
    | zero => simp [Generic.ViolationIndices, se, evens]
    | succ n => simp [Generic.ViolationIndices, se, evens]
  have hse : Generic.OccurrenceContaminatedPresentationAtMost se evens 1 := by
    refine ⟨by rw [hviol]; exact Set.finite_singleton 0, by rw [hviol]; simp, ?_⟩
    intro x hx
    refine ⟨x / 2 + 1, ?_⟩
    simp only [se, evens, Set.mem_setOf_eq] at hx ⊢
    omega
  have hso : Generic.OccurrenceContaminatedPresentationAtMost so odds 1 := by
    have hv : Generic.ViolationIndices so (fun x => x ∈ odds) = ∅ := by
      ext t
      simp [Generic.ViolationIndices, so, odds, Nat.add_mod]
    refine ⟨by rw [hv]; exact Set.finite_empty, by rw [hv]; simp, ?_⟩
    intro x hx
    refine ⟨x / 2, ?_⟩
    simp only [so, odds, Set.mem_setOf_eq] at hx ⊢
    omega
  have hcard (st : Generic.Stream ℕ) : (Generic.sample st 1).card = 1 := by
    have : Generic.sample st 1 = {st 0} := by
      ext x
      simp [Generic.mem_sample_iff, eq_comm]
    rw [this]
    rfl
  have he := (hG evens (by simp) se hse 1 (hcard se) 1 le_rfl).1
  have ho := (hG odds (by simp) so hso 1 (hcard so) 1 le_rfl).1
  have hsame : Generic.output G se 1 = Generic.output G so 1 := by
    simp only [Generic.output]
    congr 1
    funext i
    fin_cases i
    rfl
  rw [hsame] at he
  simp only [evens, odds, Set.mem_setOf_eq] at he ho
  omega

/-! ## Prompted generation (Definitions 9 and 14) -/

/-- The empty prompt does not change a language. -/
theorem quotient_nil {σ : Type*} (L : Set (List σ)) : quotient L [] = L := rfl

/-- The empty prompt keeps every observation as a continuation. -/
theorem observedContinuations_nil {σ : Type*} (S : Finset (List σ)) :
    observedContinuations S [] = S := by
  classical
  ext w
  simp [observedContinuations]

/-- A continuation longer than every observation. -/
def longerGenerator : PromptedGenerator Bool :=
  fun t xs _ => List.replicate (Finset.univ.sup (fun i : Fin t => (xs i).length) + 1) true

/-- `{Σ*}` is `m`-prompted uniformly generatable for every prompt domain. -/
theorem prompted_univ (P : Set (List Bool)) (m : ℕ) :
    PromptedMGeneratable ({Set.univ} : Set (Set (List Bool))) P m := by
  refine ⟨longerGenerator, fun p _ K hK stream _ _ _ s _ => ?_⟩
  rw [Set.mem_singleton_iff.mp hK]
  refine ⟨trivial, fun h => ?_⟩
  obtain ⟨r, hr, hreq⟩ := Generic.mem_sample_iff.mp h
  have hle : (stream r).length ≤ Finset.univ.sup (fun i : Fin s => (stream i).length) :=
    Finset.le_sup (f := fun i : Fin s => (stream i).length) (Finset.mem_univ ⟨r, hr⟩)
  have hlen := congrArg List.length hreq
  simp only [promptedOutput, longerGenerator, List.length_append, List.length_replicate]
    at hlen
  omega

/-- Definition 14 is not trivial: a finite target defeats every generator. -/
theorem not_prompted_singleton :
    ¬ PromptedMGeneratable ({{[true]}} : Set (Set (List Bool))) {[]} 1 := by
  rintro ⟨G, hG⟩
  have hsample : Generic.sample (fun _ : ℕ => [true]) 1 = {[true]} := by
    ext x
    simp [Generic.mem_sample_iff, eq_comm]
  have hpres : Generic.Presents (fun _ : ℕ => [true]) {[true]} := Set.range_const
  obtain ⟨hin, hout⟩ := hG [] rfl {[true]} rfl (fun _ => [true]) hpres 1
    (by rw [hsample, observedContinuations_nil]; rfl) 1 le_rfl
  rw [hsample] at hout
  exact hout (by simpa using hin)

/-! ## Feedback (Definitions 10, 16 and 17) -/

section Feedback

variable {α : Type*}

theorem queryPhase_length_le (G : FeedbackGenerator α) (L : Set α) (t : ℕ) (xs : Fin t → α) :
    ∀ (n : ℕ) (tr : List (QueryRecord α)), (queryPhase G L t xs n tr).length ≤ tr.length + n
  | 0, tr => by simp [queryPhase]
  | n + 1, tr => by
    unfold queryPhase
    cases G.query t xs tr with
    | none => simp
    | some q =>
      have := queryPhase_length_le G L t xs n (tr ++ [⟨t, q, NoiseLossFeedback.membershipAnswer L q⟩])
      simp only [List.length_append, List.length_singleton] at this
      simp only
      omega

/-- The budget is enforced: at most `f` queries are ever answered. -/
theorem transcript_length_le (G : FeedbackGenerator α) (f : ℕ) (L : Set α)
    (stream : Generic.Stream α) : ∀ t, (transcript G f L stream t).length ≤ f
  | 0 => by
    have := queryPhase_length_le G L 0 (fun i => stream i) f []
    simpa [transcript] using this
  | t + 1 => by
    have ih := transcript_length_le G f L stream t
    have := queryPhase_length_le G L (t + 1) (fun i => stream i)
      (f - (transcript G f L stream t).length) (transcript G f L stream t)
    simp only [transcript]
    omega

/-- A generator that never asks has an empty transcript. -/
theorem transcript_silent (out : (t : ℕ) → (Fin t → α) → List (QueryRecord α) → α)
    (f : ℕ) (L : Set α) (stream : Generic.Stream α) :
    ∀ t, transcript ⟨fun _ _ _ => none, out⟩ f L stream t = []
  | 0 => by cases f <;> simp [transcript, queryPhase]
  | t + 1 => by
    have ih := transcript_silent out f L stream t
    simp only [transcript, ih]
    cases f <;> simp [queryPhase]

/-- Answers are truthful and the budget binds: a generator that asks about
`5` at time `0` records the true answer when `f = 1` and nothing when `f = 0`. -/
theorem transcript_ask_five (L : Set ℕ) (stream : Generic.Stream ℕ) :
    let G : FeedbackGenerator ℕ :=
      ⟨fun t _ tr => match t, tr with
        | 0, [] => some 5
        | _, _ => none, fun _ _ _ => 0⟩
    transcript G 1 L stream 0 = [⟨0, 5, NoiseLossFeedback.membershipAnswer L 5⟩] ∧
      transcript G 0 L stream 0 = [] := by
  simp [transcript, queryPhase]

/-- A feedback generator outputting one more than the largest observation. -/
def succMaxFeedback : FeedbackGenerator ℕ :=
  ⟨fun _ _ _ => none, fun t xs _ => Finset.univ.sup (fun i : Fin t => xs i) + 1⟩

/-- `{ℕ}` is `m`-generatable with any budget. -/
theorem feedback_univ (f m : ℕ) : FeedbackMGeneratable ({Set.univ} : Set (Set ℕ)) f m := by
  refine ⟨succMaxFeedback, fun L hL stream _ _ _ s _ => ?_⟩
  rw [Set.mem_singleton_iff.mp hL]
  exact ⟨trivial, succMax_not_mem_sample stream s⟩

/-- Definition 16 is not trivial: a finite target defeats every generator,
whatever the budget. -/
theorem not_feedback_singleton_zero (f : ℕ) :
    ¬ FeedbackMGeneratable ({{0}} : Set (Set ℕ)) f 1 := by
  rintro ⟨G, hG⟩
  have hsample : Generic.sample (fun _ : ℕ => (0 : ℕ)) 1 = {0} := by
    ext x
    simp [Generic.mem_sample_iff, eq_comm]
  have hpres : Generic.Presents (fun _ : ℕ => (0 : ℕ)) {0} := Set.range_const
  obtain ⟨hin, hout⟩ := hG {0} rfl (fun _ => 0) hpres 1 (by rw [hsample]; rfl) 1 le_rfl
  rw [hsample] at hout
  exact hout (by simpa using hin)

end Feedback

/-! ## Example profiles -/

/-- Theorem 9's profiles have size exactly `7(n+1)` in P16's measure. -/
theorem parityProfile_size (n : ℕ) (b : Bool) : (parityProfile n b).size = 7 * (n + 1) := by
  have key : ∀ l : List (Fin n),
      ((l.map fun i => if ((i.val + 1) % 2 = 1) = b then
          (⟨[i], .le, 1⟩ : ComplexityBarriers.LTT.Constraint (Fin n)) else ⟨[i], .ge, 1⟩).map
        (fun c => 5 + c.word.length + c.bound)).sum = 7 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
      rw [ih]
      split_ifs <;> simp <;> ring
  simp only [ComplexityBarriers.LTT.Profile.size, parityProfile, List.length_nil, key,
    List.length_finRange]
  ring

/-! ## Audit probes (step 5)

Adopted from the independent audit; see the PaperMap's Probes section. -/

section AuditProbes

open scoped Classical
open GenLimit.ComplexityBarriers

/-! ## Probe 1: time 0 for outputs -/

section TimeZero

variable {α : Type*}

/-- Definition 13 read with paper times `t* ≥ 1` only (no output on the
empty history is ever checked). -/
def NoisyMGeneratableFromOne (C : Generic.LanguageClass α) (k m : ℕ) : Prop :=
  ∃ G : Generic.Generator α, ∀ L ∈ C, ∀ stream : Generic.Stream α,
    Generic.OccurrenceContaminatedPresentationAtMost stream L k →
      ∀ t, 1 ≤ t → (Generic.sample stream t).card = m →
        ∀ s, t ≤ s → Generic.CorrectAt G L stream s

theorem sample_card_pos (stream : Generic.Stream α) {t : ℕ} (ht : 1 ≤ t) :
    0 < (Generic.sample stream t).card :=
  Finset.card_pos.mpr ⟨stream 0, Generic.mem_sample_iff.mpr ⟨0, by omega, rfl⟩⟩

theorem sample_card_zero (stream : Generic.Stream α) :
    (Generic.sample stream 0).card = 0 := by
  rw [Finset.card_eq_zero]
  ext x
  simp [Generic.mem_sample_iff]

/-- Probe 1a: for `m ≥ 1` the two readings coincide. -/
theorem noisy_fromOne_iff {C : Generic.LanguageClass α} {k m : ℕ} (hm : 1 ≤ m) :
    NoisyMGeneratable C k m ↔ NoisyMGeneratableFromOne C k m := by
  constructor
  · rintro ⟨G, hG⟩
    exact ⟨G, fun L hL stream hs t _ ht s hts => hG L hL stream hs t ht s hts⟩
  · rintro ⟨G, hG⟩
    refine ⟨G, fun L hL stream hs t ht s hts => hG L hL stream hs t ?_ ht s hts⟩
    by_contra h0
    have : t = 0 := by omega
    subst this
    rw [sample_card_zero] at ht
    omega

/-- Probe 1b: with paper times `t* ≥ 1` only, every collection is
`0`-generatable at every noise level. -/
theorem noisy_fromOne_zero [Nonempty α] (C : Generic.LanguageClass α) (k : ℕ) :
    NoisyMGeneratableFromOne C k 0 := by
  refine ⟨fun _ _ => Classical.arbitrary α, fun L _ stream _ t ht hc s _ => ?_⟩
  have := sample_card_pos stream ht
  omega

/-- Probe 1c: so under the `t* ≥ 1` reading Corollary 3 is false: the
constant algorithm `0` is a valid threshold procedure. -/
theorem corollary_3_false_fromOne (k : ℕ) :
    ∃ A : CFG.Description × CFG.Description →. ℕ, Partrec A ∧
      ∀ g h : CFG.Description, (CFG.language g).Infinite → (CFG.language h).Infinite →
        ∃ m ∈ A (g, h), NoisyMGeneratableFromOne {CFG.language g, CFG.language h} k m := by
  refine ⟨fun _ => Part.some 0, (Computable.const 0 :
    Computable fun _ : CFG.Description × CFG.Description => (0 : ℕ)), fun g h _ _ => ?_⟩
  exact ⟨0, Part.mem_some 0, noisy_fromOne_zero _ k⟩

/-- Definition 16 read with paper times `t* ≥ 1` only. -/
def FeedbackMGeneratableFromOne (C : Generic.LanguageClass α) (f m : ℕ) : Prop :=
  ∃ G : FeedbackGenerator α, ∀ L ∈ C, ∀ stream : Generic.Stream α, Generic.Presents stream L →
    ∀ t, 1 ≤ t → (Generic.sample stream t).card = m → ∀ s, t ≤ s →
      feedbackOutput G f L stream s ∈ L ∧ feedbackOutput G f L stream s ∉ Generic.sample stream s

/-- Probe 1e: under the `t* ≥ 1` reading Theorem 13 (every budget) and its
fixed-budget form are false as well: the constant algorithm `0` works. -/
theorem theorem_13_false_fromOne :
    ∃ A : List CFG.Description × ℕ →. ℕ, Partrec A ∧
      ∀ (gs : List CFG.Description) (f : ℕ), (∀ g ∈ gs, (CFG.language g).Infinite) →
        ∃ m ∈ A (gs, f), FeedbackMGeneratableFromOne {L | ∃ g ∈ gs, L = CFG.language g} f m := by
  refine ⟨fun _ => Part.some 0, (Computable.const 0 :
    Computable fun _ : List CFG.Description × ℕ => (0 : ℕ)), fun gs f _ => ?_⟩
  refine ⟨0, Part.mem_some 0, ⟨⟨fun _ _ _ => none, fun _ _ _ => []⟩,
    fun L _ stream _ t ht hc s _ => ?_⟩⟩
  have := sample_card_pos stream ht
  omega

end TimeZero

/-! ## Streams for `evens` and `odds` (defined above) -/

/-- The stream `0, 2, 4, …`. -/
def evenStream : Generic.Stream ℕ := fun n => 2 * n

/-- The stream `1, 3, 5, …`. -/
def oddStream : Generic.Stream ℕ := fun n => 2 * n + 1

theorem evenStream_presents : Generic.Presents evenStream evens := by
  ext x
  simp only [Set.mem_range, evenStream, evens, Set.mem_setOf_eq]
  constructor
  · rintro ⟨n, rfl⟩
    omega
  · intro hx
    exact ⟨x / 2, by omega⟩

theorem oddStream_presents : Generic.Presents oddStream odds := by
  ext x
  simp only [Set.mem_range, oddStream, odds, Set.mem_setOf_eq]
  constructor
  · rintro ⟨n, rfl⟩
    omega
  · intro hx
    exact ⟨x / 2, by omega⟩

theorem clean_of_presents {stream : Generic.Stream ℕ} {L : Set ℕ}
    (h : Generic.Presents stream L) (k : ℕ) :
    Generic.OccurrenceContaminatedPresentationAtMost stream L k := by
  have hv : Generic.ViolationIndices stream (fun x => x ∈ L) = ∅ := by
    ext t
    simp only [Generic.ViolationIndices, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false,
      not_not]
    rw [← h]
    exact ⟨t, rfl⟩
  refine ⟨by rw [hv]; exact Set.finite_empty, by rw [hv]; simp, ?_⟩
  rw [h]

/-- Probe 1d: Lean's `m = 0` is a real condition: `{evens, odds}` is not
`0`-generatable at any noise level (the output on the empty history cannot
lie in both languages). -/
theorem not_noisy_zero_evens_odds (k : ℕ) :
    ¬ NoisyMGeneratable ({evens, odds} : Set (Set ℕ)) k 0 := by
  rintro ⟨G, hG⟩
  have he := (hG evens (by simp) evenStream (clean_of_presents evenStream_presents k) 0
    (sample_card_zero _) 0 le_rfl).1
  have ho := (hG odds (by simp) oddStream (clean_of_presents oddStream_presents k) 0
    (sample_card_zero _) 0 le_rfl).1
  have hsame : Generic.output G evenStream 0 = Generic.output G oddStream 0 := by
    simp only [Generic.output]
    congr 1
    funext i
    exact i.elim0
  rw [hsame] at he
  simp only [evens, odds, Set.mem_setOf_eq] at he ho
  omega

theorem evens_infinite : evens.Infinite := by
  rw [← evenStream_presents]
  exact Set.infinite_range_of_injective fun a b h => by simp only [evenStream] at h; omega

theorem odds_infinite : odds.Infinite := by
  rw [← oddStream_presents]
  exact Set.infinite_range_of_injective fun a b h => by simp only [oddStream] at h; omega

/-! ## Probe 2: time 0 for queries -/

/-- Probe 2: a feedback generator that asks nothing at time 0 (the paper's
first round is `t = 1`) cannot `0`-generate `{evens, odds}` with one query. -/
theorem no_time_zero_query_fails (G : FeedbackGenerator ℕ)
    (hG : ∀ xs tr, G.query 0 xs tr = none) :
    ¬ IsFeedbackUniformGeneratorAt G 1 ({evens, odds} : Set (Set ℕ)) 0 := by
  intro h
  have htr : ∀ (L : Set ℕ) (stream : Generic.Stream ℕ), transcript G 1 L stream 0 = [] := by
    intro L stream
    simp [transcript, queryPhase, hG]
  have he := (h evens (by simp) evenStream evenStream_presents 0 (sample_card_zero _) 0 le_rfl).1
  have ho := (h odds (by simp) oddStream oddStream_presents 0 (sample_card_zero _) 0 le_rfl).1
  have hsame : feedbackOutput G 1 evens evenStream 0 = feedbackOutput G 1 odds oddStream 0 := by
    simp only [feedbackOutput, htr]
    congr 1
    funext i
    exact i.elim0
  rw [hsame] at he
  simp only [evens, odds, Set.mem_setOf_eq] at he ho
  omega

/-! ## Probe 3: Theorem 5 at a large budget -/

/-- Probe 3a: with `f + 1 ≥ |F|` queries a finite collection of infinite
languages is `0`-generatable (Lean's Theorem 5 with `B = 0`; the queries
are asked at time 0). -/
theorem large_budget_zero {α : Type*} [Nonempty α] (F : Finset (Set α))
    (hF : ∀ L ∈ F, L.Infinite) (f : ℕ) (hf : F.card ≤ f + 1) :
    FeedbackMGeneratable (F : Set (Set α)) f 0 := by
  have key := Results.theorem_5 F hF f (fun _ => 0) (fun C' hC' hcard => by
    apply mGeneratable_of_small_intersections
    intro S hS hne hfin
    exfalso
    obtain ⟨L, hL⟩ := hne
    have hLC : L ∈ C' := hS hL
    have hle : C'.card ≤ 1 := by omega
    apply hF L (hC' hLC)
    apply hfin.subset
    intro x hx L' hL'
    have : L' = L := Finset.card_le_one.mp hle L' (hS hL') L hLC
    rw [this]
    exact hx)
  exact Results.feedbackMGeneratable_mono (Finset.sup_le fun _ _ => le_rfl) key

/-- Probe 3b: so `{evens, odds}` is `0`-generatable with one query in Lean's
model, while Probe 2 shows no generator without a time-0 query does it. -/
theorem evens_odds_one_query : FeedbackMGeneratable ({evens, odds} : Set (Set ℕ)) 1 0 := by
  have h := large_budget_zero ({evens, odds} : Finset (Set ℕ))
    (by
      intro L hL
      simp only [Finset.mem_insert, Finset.mem_singleton] at hL
      rcases hL with rfl | rfl
      · exact evens_infinite
      · exact odds_infinite) 1
    (by
      refine (Finset.card_insert_le _ _).trans ?_
      simp)
  simpa using h

/-! ## Probe 4: Proposition 2's size conjunct is automatic -/

/-- Probe 4a: every observed set `S` with a finite noisy closure satisfies
`|S| ≤ |⟨S, k⟩| + k|C|`; this is the paper's "Size" step, and it needs no
other hypothesis. -/
theorem proposition_2_size_automatic {α : Type*} (F : Finset (Set α)) (S : Finset α) (k : ℕ)
    (hfin : (NoisyExamples.noisyCommonCore (F : Set (Set α)) S k).Finite) :
    S.card ≤ (NoisyExamples.noisyCommonCore (F : Set (Set α)) S k).ncard + k * F.card := by
  have h4 := Proofs.card_le_card_filter_noisyCommonCore F S k
  have hcard : (S.filter (· ∈ NoisyExamples.noisyCommonCore (F : Set (Set α)) S k)).card ≤
      (NoisyExamples.noisyCommonCore (F : Set (Set α)) S k).ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun x hx => (Finset.mem_filter.mp hx).2) hfin
  omega

/-- Probe 4b: Proposition 2 without the size conjunct. -/
theorem proposition_2_without_size {α : Type*} [Countable α] [Nonempty α]
    (F : Finset (Set α)) (hF : ∀ L ∈ F, L.Infinite) (k m : ℕ) :
    ¬ NoisyMGeneratable (F : Set (Set α)) k m ↔
      ∃ S : Finset α, S.card = m ∧
        (NoisyExamples.noisyVersionSpace (F : Set (Set α)) S k).Nonempty ∧
        (NoisyExamples.noisyCommonCore (F : Set (Set α)) S k).Finite := by
  rw [Results.proposition_2 F hF k m]
  constructor
  · rintro ⟨S, h1, h2, h3, -⟩
    exact ⟨S, h1, h2, h3⟩
  · rintro ⟨S, h1, h2, h3⟩
    exact ⟨S, h1, h2, h3, h1 ▸ proposition_2_size_automatic F S k h3⟩

/-! ## Probe 5: Proposition 4's finiteness and size conjuncts are automatic -/

/-- Probe 5: Proposition 4 with only "at least `m` observations" and "the
closure contains only observed strings". -/
theorem proposition_4_simplified {α : Type*} [Countable α] [Nonempty α]
    (F : Finset (Set α)) (hF : ∀ L ∈ F, L.Infinite) (f m : ℕ) :
    ¬ FeedbackMGeneratable (F : Set (Set α)) f m ↔
      ∀ G : FeedbackGenerator α, ∃ K ∈ (F : Set (Set α)), ∃ stream : Generic.Stream α,
        Generic.Presents stream K ∧ ∃ t, m ≤ (Generic.sample stream t).card ∧
          feedbackClosureCore (F : Set (Set α)) (Generic.sample stream t)
            (transcript G f K stream t) ⊆ ↑(Generic.sample stream t) := by
  rw [Results.proposition_4 F hF f m]
  constructor
  · intro h G
    obtain ⟨K, hK, stream, hs, t, ht, -, -, hc⟩ := h G
    exact ⟨K, hK, stream, hs, t, ht, hc⟩
  · intro h G
    obtain ⟨K, hK, stream, hs, t, ht, hc⟩ := h G
    have heq := Set.Subset.antisymm hc
      (CharikarPabbaraju.sample_subset_feedbackCommonCore _ _ _ _)
    refine ⟨K, hK, stream, hs, t, ht, ?_, ?_, hc⟩
    · rw [heq]
      exact Finset.finite_toSet _
    · rw [heq, Set.ncard_coe_finset]
      exact ht

/-! ## Probe 6: Theorem 4 in the printed form -/

/-- Probe 6: the printed Theorem 4, `m = sup_{p ∈ P} B({L^p})` with
`m < ∞` (here: `BddAbove`), follows from Lean's arbitrary-bound form. -/
theorem theorem_4_sup {σ : Type*} (F : Finset (Set (List σ))) (P : Set (List σ))
    (hF : ∀ L ∈ F, L.Infinite) (hA : PromptRobust (F : Set (Set (List σ))) P)
    (b : List σ → ℕ)
    (hb : ∀ p ∈ P, MGeneratable (quotientClass (F : Set (Set (List σ))) p) (b p))
    (hbdd : BddAbove (b '' P)) :
    PromptedMGeneratable (F : Set (Set (List σ))) P (sSup (b '' P)) :=
  Results.theorem_4 F P hF hA _ fun p hp =>
    Proofs.mGeneratable_mono (le_csSup hbdd ⟨p, hp, rfl⟩) (hb p hp)

/-! ## Probe 7: the fixed-budget Theorem 13 implies the printed one -/

/-- Probe 7: `theorem_13_budget_one` implies `theorem_13` (restrict any
algorithm for all budgets to `f = 1`). -/
theorem theorem_13_of_budget_one :
    ¬ ∃ A : List CFG.Description × ℕ →. ℕ, Partrec A ∧
      ∀ (gs : List CFG.Description) (f : ℕ), (∀ g ∈ gs, (CFG.language g).Infinite) →
        ∃ m ∈ A (gs, f), FeedbackMGeneratable {L | ∃ g ∈ gs, L = CFG.language g} f m := by
  rintro ⟨A, hA, hgood⟩
  exact Results.theorem_13_budget_one ⟨fun gs => A (gs, 1),
    hA.comp (Computable.id.pair (Computable.const 1)), fun gs hgs => hgood gs 1 hgs⟩

/-! ## Probe 8: Theorem 9 with the printed profiles -/

/-- Probe 8: the printed profiles (10)–(11) themselves are not
`(2ⁿ + 2k)`-generatable at noise level `k` (Lean's `theorem_9` uses P16's
witness profiles instead). -/
theorem theorem_9_printed (n : ℕ) (hn : 4 ≤ n) (k : ℕ) :
    ¬ NoisyMGeneratable {(parityProfile n true).language, (parityProfile n false).language} k
      (2 ^ n + 2 * k) := by
  obtain ⟨-, -, h1, h2, -, hcard⟩ := Results.theorem_9_paper_profiles n hn
  have hfin : ((parityProfile n true).language ∩ (parityProfile n false).language).Finite :=
    Set.finite_of_ncard_ne_zero (by rw [hcard]; exact (Nat.factorial_pos n).ne')
  exact Results.pair_noisy_obstruction h1 h2 hfin
    (by rw [hcard]; exact Support.two_pow_le_factorial hn) k

/-! ## Probe 9: Theorem 8 at noise level 0 -/

/-- Probe 9: Theorem 8 at `k = 0` is the noiseless lower bound of P16's
Theorem 4.1 (DFA part). -/
theorem theorem_8_noiseless :
    ∃ c : ℕ, ∀ ℓ n : ℕ, 0 < ℓ → 0 < n → ∃ F : Finset (Set (List Bool)),
      F.card = 2 ^ ℓ ∧ (∀ L ∈ F, L.Infinite ∧ Blocks.DFAAtMost (c * ℓ * n) L) ∧
        ¬ MGeneratable (F : Set (Set (List Bool))) (2 ^ (n ^ F.card)) := by
  obtain ⟨c, hc⟩ := Results.theorem_8
  refine ⟨c, fun ℓ n hl hn => ?_⟩
  obtain ⟨F, hF, hL, hnot⟩ := hc 0 ℓ n hl hn
  refine ⟨F, hF, hL, fun hgen => hnot ?_⟩
  simpa using (noisyMGeneratable_zero_iff (fun L hL' => (hL L hL').1) _).mpr hgen

/-! ## Probe 10: the four-language card claims one example too many -/

section FourLanguages

variable {τ : Type*}

theorem four_pair_sub_hBlocks {A B : Set (List τ)} :
    ∀ L ∈ fourLanguages A B, ∀ L' ∈ fourLanguages A B, L ≠ L' →
      L ∩ L' ⊆ Proofs.hBlocks A B := by
  intro L hL L' hL' hne
  simp only [fourLanguages, Set.mem_insert_iff, Set.mem_singleton_iff] at hL hL'
  rcases hL with rfl | rfl | rfl | rfl <;> rcases hL' with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hne
    | exact Proofs.inter12 A B | exact fun x hx => Proofs.inter12 A B ⟨hx.2, hx.1⟩
    | exact Proofs.inter13 A B | exact fun x hx => Proofs.inter13 A B ⟨hx.2, hx.1⟩
    | exact Proofs.inter14 A B | exact fun x hx => Proofs.inter14 A B ⟨hx.2, hx.1⟩
    | exact Proofs.inter23 A B | exact fun x hx => Proofs.inter23 A B ⟨hx.2, hx.1⟩
    | exact Proofs.inter24 A B | exact fun x hx => Proofs.inter24 A B ⟨hx.2, hx.1⟩
    | exact Proofs.inter34 A B | exact fun x hx => Proofs.inter34 A B ⟨hx.2, hx.1⟩

/-- Probe 10a: if `A ∩ B = ∅`, the four languages are `1`-generatable with
one query (even with none): every two of them are disjoint. -/
theorem four_one_generatable_of_disjoint {A B : Set (List τ)} (hA : A.Infinite)
    (hB : B.Infinite) (hAB : A ∩ B = ∅) :
    FeedbackMGeneratable (fourLanguages A B) 1 ((A ∩ B).ncard + 1) := by
  have hfacts := Results.fourLanguages_facts hA hB (by rw [hAB]; exact Set.finite_empty)
  rw [hAB, Set.ncard_empty]
  apply mGeneratable_toFeedback
  apply mGeneratable_of_small_intersections
  intro S hS hne hfin
  obtain ⟨L, hL⟩ := hne
  by_cases hall : ∀ L' ∈ S, L' = L
  · exfalso
    apply hfacts.2.1 L (hS hL)
    apply hfin.subset
    intro x hx L' hL'
    rw [hall L' hL']
    exact hx
  · push_neg at hall
    obtain ⟨L', hL', hne'⟩ := hall
    have hsub : Support.classIntersection S ⊆ Proofs.hBlocks A B := fun x hx =>
      four_pair_sub_hBlocks L (hS hL) L' (hS hL') (Ne.symm hne') ⟨hx L hL, hx L' hL'⟩
    have hempty : Proofs.hBlocks A B = ∅ := by
      ext u
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨w₁, -, -, -, -, h1, -⟩
      rw [hAB] at h1
      exact h1
    rw [hempty, Set.subset_empty_iff] at hsub
    rw [hsub, Set.ncard_empty]
    exact Nat.one_pos

end FourLanguages

/-- Probe 10b: a concrete instance. The P47.json card "Theorem 13, proof:
the four languages and the one-query adversary" says the collection is
"not (|H| + 1)-generatable with one query" for every infinite `A`, `B` with
finite `H = A ∩ B`; this fails here. Lean's `theorem_13_adversary` states
"not `|H|`-generatable", as the paper does. -/
theorem four_card_summary_false :
    ∃ A B : Set (List Bool), A.Infinite ∧ B.Infinite ∧ (A ∩ B).Finite ∧
      FeedbackMGeneratable (fourLanguages A B) 1 ((A ∩ B).ncard + 1) := by
  let A : Set (List Bool) := Set.range fun n : ℕ => List.replicate (n + 1) true
  let B : Set (List Bool) := Set.range fun n : ℕ => List.replicate (n + 1) false
  have hA : A.Infinite := Set.infinite_range_of_injective fun a b h => by
    simpa using congrArg List.length h
  have hB : B.Infinite := Set.infinite_range_of_injective fun a b h => by
    simpa using congrArg List.length h
  have hAB : A ∩ B = ∅ := by
    ext u
    simp only [A, B, Set.mem_inter_iff, Set.mem_range, Set.mem_empty_iff_false, iff_false,
      not_and, forall_exists_index]
    rintro a rfl ⟨b, h⟩
    have := congrArg List.head? h
    simp [List.replicate_succ] at this
  exact ⟨A, B, hA, hB, by rw [hAB]; exact Set.finite_empty,
    four_one_generatable_of_disjoint hA hB hAB⟩

end AuditProbes

end GenLimit.SampleComplexityNPF.Probes
