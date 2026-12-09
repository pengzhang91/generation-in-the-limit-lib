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

end GenLimit.SampleComplexityNPF.Probes
