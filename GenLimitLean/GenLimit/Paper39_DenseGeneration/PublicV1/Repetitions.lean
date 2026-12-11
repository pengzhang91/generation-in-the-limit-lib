import GenLimit.Paper39_DenseGeneration.Results.Overview
import GenLimit.Paper12_NoiseLossAndFeedback.Repetitions

/-!
# Public v1, Theorem 5.2: presentations with repetitions

Public v1 lets the adaptive adversary repeat announcements (Section 2 only
requires that every element of `K` is announced at some time).  The v2
statement `Results.theorem_5_2` assumes a repetition-free presentation.

Here the v2 generator is wrapped with the first-occurrence adapter of #12
(`NoiseLossFeedback.repetitionAdapter`): at each round it runs the v2
generator on the list of distinct values seen so far.  The set of values that
the wrapped generator announces before the adversary is exactly the
corresponding set for the v2 generator on the repetition-free stream of first
occurrences.  Lower density depends only on that set, so the bound `1/2` in
every order carries over to every presentation.

On a repetition-free presentation the wrapper is the v2 generator itself, so
it also generates in the limit there.  On a presentation with repetitions the
wrapper repeats its previous output at each repeated adversary round; the
source statement of Theorem 5.2 concerns lower density only.
-/

namespace GenLimit.DenseGeneration.PublicV1

open GenLimit GenLimit.NoiseLossFeedback

section FirstOccurrence

variable (a : ℕ → ℕ)

/-- Shorthand for the first-occurrence times of `a`. -/
local notation "P" => IsFirstOccurrence a

theorem count_nth_succ_firstOccurrence (hfresh : {t | IsFirstOccurrence a t}.Infinite)
    (m : ℕ) :
    firstOccurrenceCount a (firstOccurrenceTime a m + 1) = m + 1 := by
  classical
  have hmem : IsFirstOccurrence a (Nat.nth P m) := Nat.nth_mem_of_infinite hfresh m
  simp only [firstOccurrenceCount, firstOccurrenceTime]
  rw [Nat.count_succ, Nat.count_nth_of_infinite hfresh, if_pos hmem]

/-- Every raw announcement up to the `m`-th first-occurrence time is one of
the first `m + 1` first occurrences. -/
theorem exists_firstOccurrence_index_le {m s : ℕ}
    (hs : s ≤ firstOccurrenceTime a m) :
    ∃ j, j ≤ m ∧ firstOccurrenceStream a j = a s := by
  classical
  have hexists : ∃ i, a i = a s := ⟨s, rfl⟩
  let t0 := Nat.find hexists
  have ht0 : a t0 = a s := Nat.find_spec hexists
  have ht0s : t0 ≤ s := Nat.find_min' hexists rfl
  have hfirst : IsFirstOccurrence a t0 := by
    intro i hi heq
    exact Nat.find_min hexists hi (heq.trans ht0)
  refine ⟨Nat.count P t0, ?_, ?_⟩
  · by_cases hfin : {t | IsFirstOccurrence a t}.Infinite
    · calc Nat.count P t0 ≤ Nat.count P (Nat.nth P m) :=
            Nat.count_monotone _ (le_trans ht0s hs)
        _ = m := Nat.count_nth_of_infinite hfin m
    · have hcnt : Nat.count P t0 < Nat.count P (t0 + 1) := by
        rw [Nat.count_succ, if_pos hfirst]
        omega
      by_contra hlt
      have hmlt : m < Nat.count P t0 := by omega
      have hnth : Nat.nth P m < t0 := Nat.nth_lt_of_lt_count hmlt
      exact absurd (lt_of_le_of_lt (le_trans ht0s hs) hnth) (lt_irrefl _)
  · simp only [firstOccurrenceStream, firstOccurrenceTime]
    rw [Nat.nth_count hfirst, ht0]

/-- Generator-first values are unchanged when the generator runs on the
first-occurrence stream and its outputs are replayed at raw times. -/
theorem generatorFirst_repetitionAdapter (G : Generic.Generator ℕ)
    (hrange : (Set.range a).Infinite) :
    GeneratorFirst a (fun t => Generic.historyOutput (repetitionAdapter G) a (t + 1)) =
      GeneratorFirst (firstOccurrenceStream a)
        (fun m => Generic.historyOutput G (firstOccurrenceStream a) (m + 1)) := by
  classical
  have hfresh := firstOccurrenceTimes_infinite hrange
  have hout : ∀ t, Generic.historyOutput (repetitionAdapter G) a (t + 1) =
      Generic.historyOutput G (firstOccurrenceStream a) (firstOccurrenceCount a (t + 1) - 1 + 1) :=
    fun t => repetitionAdapter_outputAt_eq_firstOccurrenceStream (gen := G) a t
  ext x
  constructor
  · rintro ⟨t, htx, hnot⟩
    refine ⟨firstOccurrenceCount a (t + 1) - 1, ?_, ?_⟩
    · show Generic.historyOutput G (firstOccurrenceStream a)
        (firstOccurrenceCount a (t + 1) - 1 + 1) = x
      rw [← hout t]
      exact htx
    intro j hj heq
    have hpos := firstOccurrenceCount_succ_pos a t
    have hjlt : j < Nat.count P (t + 1) := by
      simp only [firstOccurrenceCount] at hj hpos
      omega
    have htime : Nat.nth P j < t + 1 := Nat.nth_lt_of_lt_count hjlt
    exact hnot (Nat.nth P j) (Nat.le_of_lt_succ htime) heq
  · rintro ⟨m, hmx, hnot⟩
    refine ⟨firstOccurrenceTime a m, ?_, ?_⟩
    · show Generic.historyOutput (repetitionAdapter G) a (firstOccurrenceTime a m + 1) = x
      rw [hout, count_nth_succ_firstOccurrence a hfresh]
      exact hmx
    · intro s hs heq
      obtain ⟨j, hjm, hj⟩ := exists_firstOccurrence_index_le a hs
      exact hnot j hjm (hj.trans heq)

/-- On a repetition-free stream the adapter is the wrapped generator. -/
theorem historyOutput_repetitionAdapter_of_injective (G : Generic.Generator ℕ)
    (ha : Function.Injective a) (t : ℕ) :
    Generic.historyOutput (repetitionAdapter G) a (t + 1) = Generic.historyOutput G a (t + 1) := by
  classical
  have hP : IsFirstOccurrence a = fun _ => True := by
    funext s
    exact propext ⟨fun _ => trivial, fun _ i hi heq => (Nat.ne_of_lt hi) (ha heq)⟩
  have hstream : firstOccurrenceStream a = a := by
    funext k
    simp only [firstOccurrenceStream, firstOccurrenceTime, hP, Nat.nth_true]
  have hcount : firstOccurrenceCount a (t + 1) = t + 1 := by
    simp only [firstOccurrenceCount, hP, Nat.count_true]
  have h := repetitionAdapter_outputAt_eq_firstOccurrenceStream (gen := G) a t
  rw [hstream, hcount] at h
  simpa using h

end FirstOccurrence

/-- Public v1, Theorem 5.2: one deterministic finite-history generator attains
lower density at least `1/2` in each of the `k + 1` orders against every
presentation of every family member, repetitions allowed (so against every
adaptive adversary of Section 2).  On repetition-free presentations the same
generator also generates in the limit with novelty. -/
theorem theorem_5_2_with_repetitions (O : OracleFamily) {k : ℕ}
    (orders : Fin (k + 1) → Equiv.Perm ℕ) :
    ∃ G : Generic.Generator ℕ, ∀ (a : ℕ → ℕ) (z : ℕ), Presents a (O.language z) →
      (1 / 2 : ℝ) ≤ MultiOrder.lowerDensity orders
          (GeneratorFirst a (fun t => Generic.historyOutput G a (t + 1)))
          (O.language z) (O.infinite' z) ∧
        (Function.Injective a →
          MultiOrder.ValidRun (fun t => Generic.historyOutput G a (t + 1)) a (O.language z)) := by
  obtain ⟨G0, hG0⟩ := Results.theorem_5_2 O orders
  refine ⟨repetitionAdapter G0, fun a z hP => ⟨?_, fun ha => ?_⟩⟩
  · have hrange : (Set.range a).Infinite := by
      rw [hP]
      exact O.infinite' z
    have hfresh := firstOccurrenceTimes_infinite hrange
    have hPb : Presents (firstOccurrenceStream a) (O.language z) :=
      (firstOccurrenceStream_range hfresh).trans hP
    have hb := (hG0 (firstOccurrenceStream a) z hPb (firstOccurrenceStream_injective hfresh)).2
    rw [generatorFirst_repetitionAdapter a G0 hrange]
    exact hb
  · have hfun : (fun t => Generic.historyOutput (repetitionAdapter G0) a (t + 1)) =
        fun t => Generic.historyOutput G0 a (t + 1) :=
      funext (historyOutput_repetitionAdapter_of_injective a G0 ha)
    rw [hfun]
    exact (hG0 a z hP ha).1

end GenLimit.DenseGeneration.PublicV1
