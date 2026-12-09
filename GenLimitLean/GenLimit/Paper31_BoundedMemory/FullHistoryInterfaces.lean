import GenLimit.Core.ClassGeneration
import GenLimit.Core.SetGeneration
import GenLimit.Paper31_BoundedMemory.Definitions

/-!
# Definition 5: full-history element, set and index generation

Source: Jon Kleinberg, Anay Mehrotra, Amin Saberi, and Grigoris Velegkas,
*On Language Generation in the Limit with Bounded Memory*,
arXiv:2605.30324v1, Section 2, Definition 5.

A full-history generator reads the whole finite history observed so far.
The output at time `t` is computed from `stream 0, ..., stream (t - 1)`, so it
is the source's `G_n(S_n)` with `n = t`.

* Element output must eventually be a target element outside the observed
  sample.
* Set output must eventually be an infinite subset of the target.
* Index output names a language of the collection; as a set-based output it
  must eventually be infinite and contained in the target.

The family-wide element notion is exactly the neutral Core predicate
`Generic.IsLimitGenerator`.  The set notion does not require freshness, but
over an infinite universe it is equivalent to the Core set generation, which
does.
-/

namespace GenLimit.BoundedMemory

open GenLimit.Generic

variable {α ι : Type*}

/-! ## Element-based generators -/

/-- Definition 5, item 1, for one target: on every exact presentation the
output is eventually a target element that has not been observed. -/
def FullHistoryElementGeneratesFrom (G : Generator α) (K : Set α) : Prop :=
  ∀ stream : Stream α, Presents stream K →
    ∃ T, ∀ t, T ≤ t → CorrectAt G K stream t

/-- Definition 5 for a collection: one full-history element generator
generates from every member. -/
def FullHistoryElementGenerable (H : Set (Set α)) : Prop :=
  ∃ G : Generator α, ∀ K, K ∈ H → FullHistoryElementGeneratesFrom G K

/-- The per-round element condition is the source's `G_n(S_n) ∈ K \ S_n`. -/
theorem correctAt_iff_mem_diff_observed
    (G : Generator α) (K : Set α) (stream : Stream α) (t : ℕ) :
    CorrectAt G K stream t ↔
      output G stream t ∈ K \ Set.range (fun i : Fin t => stream i) := by
  classical
  constructor
  · rintro ⟨hK, hfresh⟩
    refine ⟨hK, ?_⟩
    rintro ⟨i, hi⟩
    exact hfresh (mem_sample_iff.mpr ⟨i, i.isLt, hi⟩)
  · rintro ⟨hK, hfresh⟩
    refine ⟨hK, fun hs => hfresh ?_⟩
    obtain ⟨i, hi, hx⟩ := mem_sample_iff.mp hs
    exact ⟨⟨i, hi⟩, hx⟩

/-- The family-wide element quantifiers of Definition 5 are those of the
neutral Core generator predicate. -/
theorem fullHistoryElementGeneratesFrom_iff_isLimitGenerator
    (G : Generator α) (H : Set (Set α)) :
    (∀ K, K ∈ H → FullHistoryElementGeneratesFrom G K) ↔
      IsLimitGenerator G H :=
  Iff.rfl

theorem fullHistoryElementGenerable_iff_generatableInLimit
    (H : Set (Set α)) :
    FullHistoryElementGenerable H ↔ GeneratableInLimit H :=
  Iff.rfl

/-! ## Set-based generators -/

/-- Definition 5, item 2, for one target: on every exact presentation the
set output is eventually infinite and contained in the target. -/
def FullHistorySetGeneratesFrom (G : SetGenerator α) (K : Set α) : Prop :=
  ∀ stream : Stream α, Presents stream K →
    ∃ T, ∀ t, T ≤ t →
      (setOutput G stream t).Infinite ∧ setOutput G stream t ⊆ K

/-- Definition 5 for a collection, with set-based output. -/
def FullHistorySetGenerable (H : Set (Set α)) : Prop :=
  ∃ G : SetGenerator α, ∀ K, K ∈ H → FullHistorySetGeneratesFrom G K

/-- Remove the observed sample from an output and replace a finite output by
the whole universe.  Over an infinite universe every output is then
infinite. -/
noncomputable def freshInfiniteSetGenerator (G : SetGenerator α) :
    SetGenerator α := by
  classical
  exact fun t history =>
    if (G t history).Infinite then
      G t history \ ↑(sequenceSample history)
    else
      Set.univ \ ↑(sequenceSample history)

theorem freshInfiniteSetGenerator_infinite [Infinite α]
    (G : SetGenerator α) :
    IsInfiniteSetGenerator (freshInfiniteSetGenerator G) := by
  classical
  intro t history
  unfold freshInfiniteSetGenerator
  split_ifs with h
  · exact h.diff (sequenceSample history).finite_toSet
  · exact Set.infinite_univ.diff (sequenceSample history).finite_toSet

/-- Over an infinite universe, the set-based clause of Definition 5 is
equivalent to Core set generation, which also demands freshness and an
infinite output on every history. -/
theorem fullHistorySetGenerable_iff_setGeneratableInLimit [Infinite α]
    (H : Set (Set α)) :
    FullHistorySetGenerable H ↔ SetGeneratableInLimit H := by
  classical
  constructor
  · rintro ⟨G, hG⟩
    refine ⟨freshInfiniteSetGenerator G,
      freshInfiniteSetGenerator_infinite G, ?_⟩
    intro K hK stream hP
    obtain ⟨T, hT⟩ := hG K hK stream hP
    refine ⟨T, fun t ht => ?_⟩
    obtain ⟨hinf, hsub⟩ := hT t ht
    have hout : setOutput (freshInfiniteSetGenerator G) stream t =
        setOutput G stream t \ ↑(sample stream t) := by
      have hinf' : (G t fun i => stream i).Infinite := hinf
      simp only [setOutput, freshInfiniteSetGenerator]
      rw [if_pos hinf', sequenceSample_prefix]
    rw [SetCorrectAt, hout]
    exact ⟨Set.diff_subset.trans hsub, Set.disjoint_sdiff_left⟩
  · rintro ⟨G, hinf, hG⟩
    refine ⟨G, fun K hK stream hP => ?_⟩
    obtain ⟨T, hT⟩ := hG K hK stream hP
    exact ⟨T, fun t ht => ⟨hinf t _, (hT t ht).1⟩⟩

/-- A set-based generator yields an element-based one (Remark 2.1). -/
theorem fullHistorySetGenerable_elementGenerable [Infinite α]
    {H : Set (Set α)} (h : FullHistorySetGenerable H) :
    FullHistoryElementGenerable H :=
  setGeneratableInLimit_implies_generatableInLimit
    ((fullHistorySetGenerable_iff_setGeneratableInLimit H).mp h)

/-! ## Index-based generators -/

/-- An index-based generator returns an index of the collection after each
finite history; output `i` stands for the language `langs i`. -/
abbrev FullHistoryIndexGenerator (α ι : Type*) :=
  FiniteHistoryOperator α ι

/-- Definition 5, item 2, for index-based output: the named language is
eventually infinite and contained in the target. -/
def FullHistoryIndexGeneratesFrom
    (langs : ι → Set α) (G : FullHistoryIndexGenerator α ι)
    (K : Set α) : Prop :=
  ∀ stream : Stream α, Presents stream K →
    ∃ T, ∀ t, T ≤ t →
      (langs (historyOutput G stream t)).Infinite ∧
        langs (historyOutput G stream t) ⊆ K

/-- Definition 5 for an indexed collection, with index-based output. -/
def FullHistoryIndexGenerable (langs : ι → Set α) : Prop :=
  ∃ G : FullHistoryIndexGenerator α ι,
    ∀ i, FullHistoryIndexGeneratesFrom langs G (langs i)

/-- The set-based generator that outputs the language named by an
index-based generator. -/
def indexAsSetGenerator
    (langs : ι → Set α) (G : FullHistoryIndexGenerator α ι) :
    SetGenerator α :=
  fun t history => langs (G t history)

theorem FullHistoryIndexGeneratesFrom.setGeneratesFrom
    {langs : ι → Set α} {G : FullHistoryIndexGenerator α ι} {K : Set α}
    (h : FullHistoryIndexGeneratesFrom langs G K) :
    FullHistorySetGeneratesFrom (indexAsSetGenerator langs G) K :=
  h

/-- Index-based generators are set-based generators, as in the source. -/
theorem FullHistoryIndexGenerable.setGenerable
    {langs : ι → Set α} (h : FullHistoryIndexGenerable langs) :
    FullHistorySetGenerable (Set.range langs) := by
  obtain ⟨G, hG⟩ := h
  refine ⟨indexAsSetGenerator langs G, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact (hG i).setGeneratesFrom

/-! ## Memoryless generators are full-history generators -/

/-- Read only the newest example of a nonempty history.  The output at time
`t + 1` is the memoryless output on `stream t`. -/
def memorylessAsFullHistory (G : MemorylessSetGenerator α) :
    SetGenerator α :=
  fun t history =>
    if h : 0 < t then G (history ⟨t - 1, Nat.sub_lt h Nat.one_pos⟩) else ∅

theorem setOutput_memorylessAsFullHistory_succ
    (G : MemorylessSetGenerator α) (stream : Stream α) (t : ℕ) :
    setOutput (memorylessAsFullHistory G) stream (t + 1) = G (stream t) := by
  simp [setOutput, memorylessAsFullHistory]

/-- A memoryless set generator succeeding on all exact presentations
(Definition 3) is a full-history set generator (Definition 5). -/
theorem IsArbitraryPresentationMemorylessGenerator.fullHistorySetGenerable
    {G : MemorylessSetGenerator α} {H : Set (Set α)}
    (h : IsArbitraryPresentationMemorylessGenerator G H) :
    FullHistorySetGenerable H := by
  refine ⟨memorylessAsFullHistory G, fun K hK stream hP => ?_⟩
  obtain ⟨T, hT⟩ := h K hK stream hP
  refine ⟨T + 1, fun t ht => ?_⟩
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  rw [setOutput_memorylessAsFullHistory_succ]
  exact hT s (by omega)

end GenLimit.BoundedMemory
