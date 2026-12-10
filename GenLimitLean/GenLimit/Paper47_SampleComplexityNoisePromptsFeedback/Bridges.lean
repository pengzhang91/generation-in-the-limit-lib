import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Examples
import GenLimit.Paper19_EffectOfNoise.Definitions
import GenLimit.Paper01_LanguageGeneration.Prompted.Strings
import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Proofs.Noise
import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Proofs.Prompts
import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Proofs.Feedback
import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Proofs.PartialOrder
import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Proofs.Witnesses
import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Proofs.ExactlyOnce
import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Proofs.Blocks
import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Proofs.Prefix
import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Proofs.LTTQuotient
import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Proofs.QuotientCounterexample
import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Proofs.ExampleThree
import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Proofs.FourLanguages
import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Proofs.OneQueryPerRound
import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Proofs.Dedup
import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Proofs.BudgetOne

/-!
# Bridges to the library's noiseless, noisy, prompted and feedback notions

* **P16** (Arenas, Barceló, Cofré, Kozachinskiy). Noise level `0`, budget
  `0` and the single empty prompt all reduce to P16's `MGeneratable`;
  noisy thresholds are noiseless thresholds; a noiseless generator is a
  feedback generator that never asks.
* **P06** (Raman–Raman). Definition 8 is reused verbatim. Definition 13
  requires the noisy stream to cover the target; P06's `HasNoiseAtMost`
  does not. For collections of infinite languages over a countable domain
  the two fixed-level requirements coincide.
* **P19** (Li–Zhang). P19's fixed-level uniform generation uses injective
  streams, distinct-value noise and a time threshold; the existence of a
  threshold is the same in both models.
* **P12** (Bai–Panigrahi–Zhang). P12's feedback generators ask at most one
  query per round; `ofOneQueryPerRound` runs one inside this paper's model
  with identical outputs (shifted by P12's inclusive time).
* **P04** (Charikar–Pabbaraju). Definition 10 is P04's `feedbackVersionSpace`;
  with no queries it is Core's `versionSpace`.
* **P01** (Kleinberg–Mullainathan). Assumption 1 is P01's prompt robustness
  over a finite alphabet.
-/

namespace GenLimit.SampleComplexityNPF

open GenLimit.Generic GenLimit.ComplexityBarriers

/-! ## P16: the noiseless threshold -/

section P16

variable {α : Type*}

/-- A threshold that works at noise level `k` works without noise. -/
theorem noisyMGeneratable_toMGeneratable [Countable α] {C : Generic.LanguageClass α}
    (hC : Generic.UUS C) {k m : ℕ} (h : NoisyMGeneratable C k m) :
    MGeneratable C m := by
  obtain ⟨G, hG⟩ := h
  refine ⟨fun X => G X.toList.length X.toList.get, fun L hL X hX hm => ?_⟩
  obtain ⟨stream, hpres, hpre, hsam⟩ := Proofs.exists_presents_list X.toList
    (fun x hx => hX (Finset.mem_toList.mp hx)) (hC L hL).nonempty
  have hsamX : Generic.sample stream X.toList.length = X := by
    ext x
    rw [hsam]
    simp
  have hocc : Generic.OccurrenceContaminatedPresentationAtMost stream L k := by
    have hv : Generic.ViolationIndices stream (fun x => x ∈ L) = ∅ := by
      ext n
      simp only [Generic.ViolationIndices, Set.mem_setOf_eq, Set.mem_empty_iff_false,
        iff_false, not_not]
      rw [← hpres]
      exact ⟨n, rfl⟩
    refine ⟨by rw [hv]; exact Set.finite_empty, by rw [hv]; simp, ?_⟩
    intro x hx
    rw [← hpres] at hx
    exact hx
  obtain ⟨r, hr, hrc⟩ := Generic.exists_sample_card_eq_of_le (stream := stream)
    (t := X.toList.length) (k := m) (by rw [hsamX]; exact hm)
  have hc := hG L hL stream hocc r hrc _ hr
  unfold Generic.CorrectAt Generic.output at hc
  rw [hpre, hsamX] at hc
  exact hc

/-- Noise level `0` is P16's noiseless threshold. -/
theorem noisyMGeneratable_zero_iff [Countable α] [Nonempty α] {C : Generic.LanguageClass α}
    (hC : Generic.UUS C) (m : ℕ) :
    NoisyMGeneratable C 0 m ↔ MGeneratable C m := by
  constructor
  · exact noisyMGeneratable_toMGeneratable hC
  · rintro ⟨G, hG⟩
    refine ⟨fun t xs => G (Generic.sequenceSample xs), fun L hL stream hs t ht s hts => ?_⟩
    obtain ⟨hfin, hcard, -⟩ := hs
    have hempty : Generic.ViolationIndices stream (fun x => x ∈ L) = ∅ :=
      (Set.ncard_eq_zero hfin).mp (Nat.le_zero.mp hcard)
    have hsub : (Generic.sample stream s : Set α) ⊆ L := by
      intro x hx
      obtain ⟨u, -, rfl⟩ := Generic.mem_sample_iff.mp hx
      by_contra hu
      have : u ∈ Generic.ViolationIndices stream (fun x => x ∈ L) := hu
      rw [hempty] at this
      exact this
    have hc : m ≤ (Generic.sample stream s).card :=
      ht ▸ Finset.card_le_card (Generic.sample_mono hts)
    have := hG L hL _ hsub hc
    unfold Generic.CorrectAt Generic.output
    simp only [Generic.sequenceSample_prefix]
    exact this

/-- A noiseless generator is a feedback generator that never asks. -/
theorem mGeneratable_toFeedback {C : Generic.LanguageClass α} {m : ℕ}
    (h : MGeneratable C m) (f : ℕ) : FeedbackMGeneratable C f m := by
  obtain ⟨G, hG⟩ := h
  refine ⟨⟨fun _ _ _ => none, fun t xs _ => G (Generic.sequenceSample xs)⟩,
    fun L hL stream hs t ht s hts => ?_⟩
  have hc : m ≤ (Generic.sample stream s).card :=
    ht ▸ Finset.card_le_card (Generic.sample_mono hts)
  have hsub : (Generic.sample stream s : Set α) ⊆ L :=
    fun x hx => Generic.mem_language_of_mem_sample_of_presents hs hx
  have := hG L hL _ hsub hc
  simp only [feedbackOutput, Generic.sequenceSample_prefix]
  exact this

/-- Budget `0` is P16's noiseless threshold. -/
theorem feedbackMGeneratable_zero_iff [Countable α] [Nonempty α] {C : Generic.LanguageClass α}
    (hC : Generic.UUS C) (m : ℕ) :
    FeedbackMGeneratable C 0 m ↔ MGeneratable C m := by
  constructor
  · rintro ⟨G, hG⟩
    refine ⟨fun X => G.output X.toList.length X.toList.get [], fun L hL X hX hm => ?_⟩
    obtain ⟨stream, hpres, hpre, hsam⟩ := Proofs.exists_presents_list X.toList
      (fun x hx => hX (Finset.mem_toList.mp hx)) (hC L hL).nonempty
    have hsamX : Generic.sample stream X.toList.length = X := by
      ext x
      rw [hsam]
      simp
    obtain ⟨r, hr, hrc⟩ := Generic.exists_sample_card_eq_of_le (stream := stream)
      (t := X.toList.length) (k := m) (by rw [hsamX]; exact hm)
    have hc := hG L hL stream hpres r hrc _ hr
    simp only [feedbackOutput, Proofs.transcript_budget_zero] at hc
    rw [hpre, hsamX] at hc
    exact hc
  · intro h
    exact mGeneratable_toFeedback h 0

/-- The single empty prompt is P16's noiseless threshold. -/
theorem promptedMGeneratable_nil_iff {σ : Type*} [Countable σ] {C : Set (Set (List σ))}
    (hC : Generic.UUS C) (m : ℕ) :
    PromptedMGeneratable C {[]} m ↔ MGeneratable C m := by
  have hq : quotientClass C [] = C := by
    ext L
    simp only [quotientClass, Set.mem_image]
    constructor
    · rintro ⟨L', hL', he⟩
      rw [← he]
      exact hL'
    · intro hL
      exact ⟨L, hL, rfl⟩
  constructor
  · intro h
    have := Proofs.mGeneratable_quotientClass_of_prompted h (Set.mem_singleton [])
      (fun L hL => (hC L hL).nonempty)
    rwa [hq] at this
  · intro h
    apply Proofs.promptedMGeneratable_of_quotient
    intro p hp
    rw [Set.mem_singleton_iff.mp hp, hq]
    exact h

end P16

/-! ## P06: occurrence-counted noise without the covering requirement -/

section P06

variable {α : Type*}

/-- For infinite languages over a countable domain, requiring the noisy
stream to cover the target (Definition 13) or not (P06's `HasNoiseAtMost`)
gives the same fixed-level generators. -/
theorem isNoisyUniformGeneratorAt_iff_hasNoiseAtMost [Countable α]
    {C : Generic.LanguageClass α} (hC : Generic.UUS C) (G : Generic.Generator α) (k m : ℕ) :
    IsNoisyUniformGeneratorAt G C k m ↔
      ∀ L, L ∈ C → ∀ stream : Generic.Stream α, NoisyExamples.HasNoiseAtMost stream L k →
        ∀ t, (Generic.sample stream t).card = m →
          ∀ s, t ≤ s → Generic.CorrectAt G L stream s := by
  constructor
  · intro hG L hL stream hs t ht s hts
    obtain ⟨hfin, hcard⟩ := hs
    set e := Support.exactPresentation L (hC L hL).nonempty
    have he : Generic.Presents e L := Support.exactPresentation_presents L (hC L hL).nonempty
    let st : Generic.Stream α := fun n => if n ≤ s then stream n else e (n - (s + 1))
    have hpre : ∀ n, n < s + 1 → st n = stream n := fun n hn => if_pos (by omega)
    have hsub : Generic.ViolationIndices st (fun x => x ∈ L) ⊆
        Generic.ViolationIndices stream (fun x => x ∈ L) := by
      intro n hn
      simp only [Generic.ViolationIndices, Set.mem_setOf_eq] at hn ⊢
      by_cases h : n ≤ s
      · rwa [hpre n (by omega)] at hn
      · exfalso
        apply hn
        simp only [st, if_neg h]
        rw [← he]
        exact ⟨_, rfl⟩
    have hocc : Generic.OccurrenceContaminatedPresentationAtMost st L k := by
      refine ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans hcard, ?_⟩
      intro x hx
      rw [← he] at hx
      obtain ⟨j, rfl⟩ := hx
      refine ⟨s + 1 + j, ?_⟩
      simp only [st, if_neg (by omega : ¬ s + 1 + j ≤ s)]
      congr 1
      omega
    have hsam : ∀ r, r ≤ s + 1 → Generic.sample st r = Generic.sample stream r := fun r hr =>
      Generic.sample_eq_of_eq_on_prefix fun n hn => hpre n (by omega)
    have := hG L hL st hocc t (by rw [hsam t (by omega)]; exact ht) s hts
    unfold Generic.CorrectAt Generic.output at this ⊢
    have hout : (fun i : Fin s => st i) = (fun i : Fin s => stream i) :=
      funext fun i => hpre i (by omega)
    rw [hout, hsam s (by omega)] at this
    exact this
  · intro h L hL stream hs t ht s hts
    exact h L hL stream ⟨hs.1, hs.2.1⟩ t ht s hts

/-- P06's uniform noise-dependent generation (one generator, a threshold
for each noise level) gives uniform generation at every fixed level. -/
theorem noisyUniformlyGeneratable_of_uniformNoiseDependent {C : Generic.LanguageClass α}
    (h : NoisyExamples.UniformNoiseDependentGeneratable C) (k : ℕ) :
    NoisyUniformlyGeneratable C k := by
  obtain ⟨gen, hgen⟩ := h
  obtain ⟨d, hd⟩ := hgen k
  exact ⟨d, gen, fun L hL stream hs t ht s hts => hd L hL stream ⟨hs.1, hs.2.1⟩ t ht s hts⟩

end P06

/-! ## P19: injective streams and distinct-value noise -/

/-- For collections of infinite languages, uniform generation at a fixed
noise level exists in this paper's model (repetitions, occurrence-counted
noise, distinct-count threshold) iff it exists in P19's model (injective
streams, distinct-value noise, time threshold). -/
theorem noisyUniformlyGeneratable_iff_uniformGeneratableAtNoiseLevel {α : Type*}
    {C : Generic.LanguageClass α} (hC : Generic.UUS C) (k : ℕ) :
    NoisyUniformlyGeneratable C k ↔ QuantifyingNoise.UniformGeneratableAtNoiseLevel C k :=
  Proofs.noisy_iff_atNoiseLevel hC k

/-! ## P12: one query per round -/

section P12

variable {α : Type*}

/-- The answer recorded for round `r`, if any. -/
def roundResponse (tr : List (QueryRecord α)) (r : ℕ) : Option Bool :=
  (tr.find? fun e => e.round == r).map QueryRecord.answer

/-- Run a P12 feedback generator (at most one query per round, inclusive
time) in this paper's model: P12's round `t` is Lean round `t + 1`; Lean
round `0` (empty history) asks nothing and outputs a default value. -/
def ofOneQueryPerRound [Inhabited α] (g : NoiseLossFeedback.FeedbackGenerator α) :
    FeedbackGenerator α where
  query t xs tr :=
    match t, xs with
    | 0, _ => none
    | t' + 1, xs =>
      if tr.any (fun e => e.round == t' + 1) then none
      else g.query t' xs (fun i => roundResponse tr (i.val + 1))
  output t xs tr :=
    match t, xs with
    | 0, _ => default
    | t' + 1, xs => g.output t' xs (fun i => roundResponse tr (i.val + 1))

/-- Under P12's budget, the embedded generator reproduces P12's outputs. -/
theorem ofOneQueryPerRound_output [Inhabited α] (g : NoiseLossFeedback.FeedbackGenerator α)
    (f : ℕ) (hg : NoiseLossFeedback.HasAtMostQueries g f) (L : Set α)
    (stream : Generic.Stream α) (t : ℕ) :
    feedbackOutput (ofOneQueryPerRound g) f L stream (t + 1) =
      NoiseLossFeedback.actualFeedbackOutput g L stream t := by
  obtain ⟨-, hb, -⟩ := Proofs.oneQuery_invariant (ofOneQueryPerRound g) g f L stream
    (fun _ _ => rfl) (fun _ _ _ => rfl) (Proofs.actual_queries_le hg L stream) (t + 1)
  show g.output t (fun i => stream i)
      (fun i => roundResponse (transcript (ofOneQueryPerRound g) f L stream (t + 1)) (i.val + 1)) =
    g.output t (fun i => stream i) (fun i => NoiseLossFeedback.actualFeedbackResponse g L stream i)
  congr 1
  funext i
  exact hb i i.isLt

end P12

/-! ## P04 and Core: the feedback-augmented consistent family -/

/-- With no queries, Definition 10's family is Core's version space. -/
theorem feedbackConsistent_nil {α : Type*} (C : Generic.LanguageClass α) (S : Finset α) :
    feedbackConsistent C S [] = Generic.versionSpace C S := by
  ext L
  simp [feedbackConsistent, CharikarPabbaraju.feedbackVersionSpace, positiveQueries,
    negativeQueries, Generic.versionSpace]

/-! ## P01: prompt robustness -/

/-- Over a finite alphabet, Assumption 1 for one prompt is P01's prompt
robustness (arbitrarily long continuations in every language). -/
theorem robustPrompt_iff_promptRobust {σ : Type*} [Finite σ]
    (O : KM.Transport.IndexedOracleFamily (List σ)) (p : List σ) :
    KM.Prompted.RobustPrompt O p ↔ PromptRobust (Set.range O.language) {p} := by
  constructor
  · rintro h _ ⟨i, rfl⟩ p' hp'
    rw [Set.mem_singleton_iff.mp hp']
    intro hfin
    obtain ⟨M, hM⟩ := (hfin.image List.length).bddAbove
    obtain ⟨c, hc, hmem⟩ := h i (M + 1)
    have := hM ⟨c, hmem, rfl⟩
    omega
  · intro h i n
    have hinf := h _ ⟨i, rfl⟩ p (Set.mem_singleton p)
    by_contra hno
    push_neg at hno
    apply hinf
    apply (List.finite_length_lt σ n).subset
    intro c hc
    by_contra hlt
    exact hno c (not_lt.mp hlt) hc

end GenLimit.SampleComplexityNPF
