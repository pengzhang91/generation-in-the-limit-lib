import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Noise
import GenLimit.Paper19_EffectOfNoise.Definitions
import Mathlib.Data.Nat.Nth

/-!
# Paper 47 proofs: removing repetitions from a noisy presentation

Blueprint ids DD1–DD9 (added in step 3), for the bridge to P19. A stream
with infinite range is turned into an injective one by keeping the first
occurrence of each value (`Nat.nth` of the first-occurrence indices). After
`s` steps of the original stream, the first `count s` steps of the new one
have seen the same set. A P19 generator is run on the de-duplicated history.
-/

namespace GenLimit.SampleComplexityNPF.Proofs

open GenLimit.Generic
open scoped Classical

variable {α : Type*}

/-- DD1: `n` is the first occurrence of its value. -/
def FirstOcc (stream : ℕ → α) (n : ℕ) : Prop := ∀ i < n, stream i ≠ stream n

theorem exists_firstOcc (stream : ℕ → α) (n : ℕ) :
    ∃ n₀ ≤ n, FirstOcc stream n₀ ∧ stream n₀ = stream n := by
  have h : ∃ k, stream k = stream n := ⟨n, rfl⟩
  refine ⟨Nat.find h, Nat.find_min' h rfl, ?_, Nat.find_spec h⟩
  intro i hi heq
  exact Nat.find_min h hi (heq.trans (Nat.find_spec h))

theorem firstOcc_infinite {stream : ℕ → α} (hinf : (Set.range stream).Infinite) :
    {n | FirstOcc stream n}.Infinite := by
  refine Set.infinite_of_not_bddAbove fun ⟨N, hN⟩ => ?_
  have hfin : (stream '' Set.Iic N).Finite := (Set.finite_Iic N).image _
  obtain ⟨_, ⟨n, rfl⟩, hv⟩ := (hinf.diff hfin).nonempty
  obtain ⟨n₀, -, h₀, he⟩ := exists_firstOcc stream n
  exact hv ⟨n₀, hN h₀, he⟩

/-- DD2: the de-duplicated stream. -/
noncomputable def dedup (stream : ℕ → α) (j : ℕ) : α := stream (Nat.nth (FirstOcc stream) j)

theorem dedup_injective {stream : ℕ → α} (hinf : (Set.range stream).Infinite) :
    Function.Injective (dedup stream) := by
  have hI := firstOcc_infinite hinf
  have hmono := Nat.nth_strictMono hI
  intro j j' h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact Nat.nth_mem_of_infinite hI j' _ (hmono hlt) h
  · exact Nat.nth_mem_of_infinite hI j _ (hmono hlt) h.symm

theorem range_dedup (stream : ℕ → α) : Set.range (dedup stream) = Set.range stream := by
  ext x
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨n₀, -, h₀, he⟩ := exists_firstOcc stream i
    exact ⟨Nat.count (FirstOcc stream) n₀, by simp only [dedup, Nat.nth_count h₀, he]⟩

/-- DD3: the de-duplicated stream sees the same set after `count s` steps. -/
theorem mem_sample_dedup (stream : ℕ → α) (s : ℕ) (x : α) :
    x ∈ Generic.sample (dedup stream) (Nat.count (FirstOcc stream) s) ↔
      x ∈ Generic.sample stream s := by
  rw [Generic.mem_sample_iff, Generic.mem_sample_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨_, Nat.nth_lt_of_lt_count hj, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨n₀, hn₀, h₀, he⟩ := exists_firstOcc stream i
    refine ⟨Nat.count (FirstOcc stream) n₀, Nat.count_strict_mono h₀ (by omega), ?_⟩
    simp only [dedup, Nat.nth_count h₀, he]

theorem sample_card_eq_count {stream : ℕ → α} (hinf : (Set.range stream).Infinite) (s : ℕ) :
    (Generic.sample stream s).card = Nat.count (FirstOcc stream) s := by
  have : Generic.sample stream s =
      Generic.sample (dedup stream) (Nat.count (FirstOcc stream) s) := by
    ext x
    exact (mem_sample_dedup stream s x).symm
  rw [this, Generic.sample_card_of_injective _ (dedup_injective hinf)]

/-- DD4: de-duplication turns occurrence-counted noise into value noise. -/
theorem dedup_enumeration {stream : ℕ → α} (hinf : (Set.range stream).Infinite)
    {L : Set α} {k : ℕ} (h : Generic.OccurrenceContaminatedPresentationAtMost stream L k) :
    QuantifyingNoise.EnumerationWithNoiseAtMost (dedup stream) L k := by
  refine ⟨dedup_injective hinf, (range_dedup stream).symm ▸ h.2.2, ?_⟩
  unfold Generic.ValuesOutsideAtMost
  rw [Generic.setDifferenceAtMost_iff_finite_ncard_le, range_dedup,
    Generic.valuesOutside_eq_image_violationIndices]
  exact ⟨h.1.image _, (Set.ncard_image_le h.1).trans h.2.1⟩

/-- DD5: predicates that agree below `n` have the same count there. -/
theorem count_congr_below {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] {n : ℕ}
    (h : ∀ i < n, (p i ↔ q i)) : Nat.count p n = Nat.count q n := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun ⟨hi, hp⟩ => ⟨hi, (h i hi).mp hp⟩, fun ⟨hi, hq⟩ => ⟨hi, (h i hi).mpr hq⟩⟩

/-- DD6: run a generator on the de-duplicated history. -/
noncomputable def dedupGen (gen : Generic.Generator α) : Generic.Generator α
  | 0, xs => gen 0 xs
  | s + 1, xs =>
    let ys : ℕ → α := fun n => if h : n < s + 1 then xs ⟨n, h⟩ else xs 0
    gen (Nat.count (FirstOcc ys) (s + 1)) (fun j => ys (Nat.nth (FirstOcc ys) j))

theorem generator_congr (gen : Generic.Generator α) {d d' : ℕ} (h : d = d')
    (f : Fin d → α) (f' : Fin d' → α) (hf : ∀ j : Fin d, f j = f' ⟨j, h ▸ j.isLt⟩) :
    gen d f = gen d' f' := by
  subst h
  congr 1
  funext j
  exact hf j

/-- DD7: on a stream with infinite range, the de-duplicating generator gives
the P19 output at the de-duplicated time. -/
theorem dedupGen_apply (gen : Generic.Generator α) {stream : ℕ → α}
    (hinf : (Set.range stream).Infinite) (s : ℕ) :
    dedupGen gen (s + 1) (fun i => stream i) =
      gen (Nat.count (FirstOcc stream) (s + 1)) (fun j => dedup stream j) := by
  set ys : ℕ → α := fun n => if h : n < s + 1 then stream n else stream 0 with hys
  have hy : ∀ n < s + 1, ys n = stream n := fun n hn => by simp [ys, hn]
  have hpq : ∀ n < s + 1, (FirstOcc ys n ↔ FirstOcc stream n) := by
    intro n hn
    unfold FirstOcc
    constructor
    · intro h i hi
      rw [← hy i (by omega), ← hy n hn]
      exact h i hi
    · intro h i hi
      rw [hy i (by omega), hy n hn]
      exact h i hi
  have hcount : Nat.count (FirstOcc ys) (s + 1) = Nat.count (FirstOcc stream) (s + 1) :=
    count_congr_below hpq
  show gen (Nat.count (FirstOcc ys) (s + 1)) (fun j => ys (Nat.nth (FirstOcc ys) j)) = _
  refine generator_congr gen hcount _ _ fun j => ?_
  have hI := firstOcc_infinite hinf
  have hj : (j : ℕ) < Nat.count (FirstOcc stream) (s + 1) := hcount ▸ j.isLt
  set a := Nat.nth (FirstOcc stream) j with ha
  have hlt : a < s + 1 := Nat.nth_lt_of_lt_count hj
  have hpa : FirstOcc ys a := (hpq a hlt).mpr (Nat.nth_mem_of_infinite hI j)
  have hca : Nat.count (FirstOcc ys) a = j := by
    rw [count_congr_below (fun i hi => hpq i (by omega)), ha, Nat.count_nth_of_infinite hI]
  have hnth : Nat.nth (FirstOcc ys) j = a := by
    conv_lhs => rw [← hca]
    exact Nat.nth_count hpa
  simp only [dedup]
  rw [hnth, hy a hlt]

/-- DD8: the two models of uniform generation at a fixed noise level agree
on collections of infinite languages. -/
theorem noisy_iff_atNoiseLevel {C : Generic.LanguageClass α} (hC : Generic.UUS C) (k : ℕ) :
    NoisyUniformlyGeneratable C k ↔ QuantifyingNoise.UniformGeneratableAtNoiseLevel C k := by
  constructor
  · rintro ⟨m, G, hG⟩
    refine ⟨G, m, fun L hL stream hs t ht => ?_⟩
    obtain ⟨hinj, hcov, hval⟩ := hs
    have hviol := (Generic.valuesOutsideAtMost_iff_violationsAtMost_of_injective hinj k).mp hval
    have hocc : Generic.OccurrenceContaminatedPresentationAtMost stream L k :=
      ⟨hviol.1, hviol.2, hcov⟩
    exact QuantifyingNoise.correctAt_iff_generic.mpr
      (hG L hL stream hocc m (Generic.sample_card_of_injective stream hinj m) (t + 1) (by omega))
  · rintro ⟨gen, T, hgen⟩
    refine ⟨T + 1, dedupGen gen, fun L hL stream hs t ht s hts => ?_⟩
    have hinf : (Set.range stream).Infinite := (hC L hL).mono hs.2.2
    have hcard : T + 1 ≤ Nat.count (FirstOcc stream) s := by
      rw [← sample_card_eq_count hinf, ← ht]
      exact Finset.card_le_card (Generic.sample_mono hts)
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by
      have : 1 ≤ Nat.count (FirstOcc stream) s := by omega
      rcases s with _ | s
      · simp at this
      · omega⟩
    obtain ⟨d, hd⟩ : ∃ d, Nat.count (FirstOcc stream) (s' + 1) = d + 1 :=
      ⟨Nat.count (FirstOcc stream) (s' + 1) - 1, by omega⟩
    have hc := hgen L hL (dedup stream) (dedup_enumeration hinf hs) d (by omega)
    unfold QuantifyingNoise.CorrectAt QuantifyingNoise.outputAt QuantifyingNoise.observed at hc
    unfold Generic.CorrectAt Generic.output
    rw [dedupGen_apply gen hinf s']
    have hsam : ∀ x, x ∈ Generic.sample (dedup stream) (d + 1) ↔
        x ∈ Generic.sample stream (s' + 1) := by
      intro x
      rw [← hd]
      exact mem_sample_dedup stream (s' + 1) x
    have heq : gen (Nat.count (FirstOcc stream) (s' + 1)) (fun j => dedup stream j) =
        gen (d + 1) (fun k => dedup stream k) :=
      generator_congr gen hd _ _ fun _ => rfl
    rw [heq]
    exact ⟨hc.1, fun hmem => hc.2 ((hsam _).mpr hmem)⟩

end GenLimit.SampleComplexityNPF.Proofs
