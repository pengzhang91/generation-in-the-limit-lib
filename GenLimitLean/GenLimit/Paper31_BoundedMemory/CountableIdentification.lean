import GenLimit.Paper31_BoundedMemory.IncrementalElementCoding
import GenLimit.Support.FiniteTellTale
import GenLimit.Support.PredicateLock

/-!
# Approximate identification beyond finite collections (prose after Theorem 5.2)

Source: Jon Kleinberg, Anay Mehrotra, Amin Saberi, and Grigoris Velegkas,
*On Language Generation in the Limit with Bounded Memory*,
arXiv:2605.30324v1, Section 5, the paragraph after Theorem 5.2.

The paper states two boundaries for incremental approximate identification
of countable collections.

* **Positive.** The argument of Theorem 5.2 extends when strict
  almost-containment has a suitable topological ordering in which every
  target has finitely many predecessors.  We read "suitable" as an
  enumeration `rank : ι ≃ ℕ` (order type `ω`, so each index has finitely
  many predecessors) that extends strict almost-containment.  The learner of
  Theorem 5.2 then works unchanged, on the original indexing.
* **Negative.** A collection violating the weak Angluin condition of
  [CP25; KMV26] is not approximately identifiable even by a full-information
  learner, hence not by an incremental one.  The source cites this; it is
  proved here from the library's locking-sequence lemma, for nonempty
  languages over a countable universe.
-/

namespace GenLimit.BoundedMemory

open Set Function

variable {α ι : Type*}

/-! ## Indexed collections of any size -/

/-- Definition 15 for an indexed collection with an arbitrary index type: one
incremental learner eventually outputs indices of languages almost equivalent
to the target, on every exact presentation of every member. -/
def IncrementallyApproximatelyIdentifiableIndexed (langs : ι → Set α) : Prop :=
  ∃ learner : IncrementalLearner α ι, ∃ initial : ι,
    ∀ target (stream : ℕ → α), Generic.Presents stream (langs target) →
      ∃ T, ∀ t, T ≤ t →
        AlmostEquivalent (langs (incrementalRun learner initial stream t))
          (langs target)

/-- On a finite indexing this is the existing Definition 15. -/
theorem incrementallyApproximatelyIdentifiableIndexed_fin_iff {N : ℕ}
    (langs : Fin (N + 1) → Set α) :
    IncrementallyApproximatelyIdentifiableIndexed langs ↔
      IncrementallyApproximatelyIdentifiable langs :=
  Iff.rfl

/-! ## The finite-predecessor extension -/

/-- The update rule of Theorem 5.2 along an `ω`-type enumeration `rank`: keep
the current guess while it is consistent, otherwise move to the next index. -/
noncomputable def rankedIncrementalLearner (langs : ι → Set α) (rank : ι ≃ ℕ) :
    IncrementalLearner α ι := by
  classical
  exact fun i x => if x ∈ langs i then i else rank.symm (rank i + 1)

/-- The extension of Theorem 5.2 to countable collections: if an enumeration
`rank : ι ≃ ℕ` extends strict almost-containment, so that every target has
only finitely many predecessors, the collection is incrementally
approximately identifiable on its original indexing. -/
theorem countable_finite_predecessor_extension (langs : ι → Set α) (rank : ι ≃ ℕ)
    (hTopo : ∀ {i j}, StrictAlmostContained (langs i) (langs j) → rank i < rank j) :
    IncrementallyApproximatelyIdentifiableIndexed langs := by
  classical
  let learner := rankedIncrementalLearner langs rank
  refine ⟨learner, rank.symm 0, ?_⟩
  intro target stream hP
  let run := incrementalRun learner (rank.symm 0) stream
  have hin (t : ℕ) : stream t ∈ langs target := hP ▸ Set.mem_range_self t
  have hstep (t : ℕ) : run (t + 1) =
      if stream t ∈ langs (run t) then run t else rank.symm (rank (run t) + 1) := by
    simp [run, learner, rankedIncrementalLearner]
  have hmono (t : ℕ) : rank (run t) ≤ rank (run (t + 1)) := by
    rw [hstep t]
    split_ifs <;> simp
  have hbound (t : ℕ) : rank (run t) ≤ rank target := by
    induction t with
    | zero => simp [run]
    | succ t ih =>
        rcases Nat.lt_or_ge (rank (run t)) (rank target) with hlt | hge
        · rw [hstep t]
          split_ifs
          · exact ih
          · simpa using hlt
        · have heq : run t = target := rank.injective (le_antisymm ih hge)
          rw [hstep t, if_pos (heq ▸ hin t)]
          exact ih
  let f : ℕ → Fin (rank target + 1) := fun t => ⟨rank (run t), Nat.lt_succ_of_le (hbound t)⟩
  have hfmono : Monotone f := monotone_nat_of_le_succ fun t => hmono t
  obtain ⟨T, c, hc⟩ := monotone_fin_eventually_constant f hfmono
  let final := run T
  have hfinal (t : ℕ) (ht : T ≤ t) : run t = final := by
    apply rank.injective
    have h1 := congrArg Fin.val (hc t ht)
    have h2 := congrArg Fin.val (hc T le_rfl)
    simp only [f] at h1 h2
    rw [h1, h2]
  have htail (t : ℕ) (ht : T ≤ t) : stream t ∈ langs final := by
    by_contra hx
    have h := hstep t
    rw [hfinal t ht, if_neg hx, hfinal (t + 1) (by omega)] at h
    have := congrArg rank h
    simp at this
  have hTargetFinal : AlmostContained (langs target) (langs final) := by
    apply (Set.finite_range fun s : Fin T => stream s).subset
    intro x hx
    obtain ⟨s, hs⟩ := hP.symm ▸ hx.1
    have hsT : s < T := by
      by_contra hnot
      exact hx.2 (hs ▸ htail s (by omega))
    exact ⟨⟨s, hsT⟩, hs⟩
  have hFinalTarget : AlmostContained (langs final) (langs target) := by
    by_contra hnot
    have hlt := hTopo ⟨hTargetFinal, hnot⟩
    have hle : rank final ≤ rank target := hbound T
    omega
  exact ⟨T, fun t ht => by
    rw [show incrementalRun learner (rank.symm 0) stream t = final from hfinal t ht]
    exact ⟨hFinalTarget, hTargetFinal⟩⟩

/-! ## The weak Angluin obstruction -/

/-- The weak Angluin condition of [CP25; KMV26] for an indexed collection:
every member `L_i` has a finite `T ⊆ L_i` such that every member containing
`T` and strictly contained in `L_i` misses only finitely many points of
`L_i`. -/
def WeakAngluinCondition (langs : ι → Set α) : Prop :=
  ∀ i, ∃ T : Finset α, (↑T : Set α) ⊆ langs i ∧
    ∀ j, (↑T : Set α) ⊆ langs j → langs j ⊂ langs i → (langs i \ langs j).Finite

/-- For a natural-number indexing this is the library's weak tell-tale
condition. -/
theorem weakAngluinCondition_iff_weakTellTale (F : Generic.LanguageFamily α) :
    WeakAngluinCondition F ↔ ∀ i, ∃ T : Finset α, Generic.IsWeakTellTale F i T :=
  Iff.rfl

/-- Approximate identification (Definition 15) by an unrestricted
full-information learner that reads the whole history. -/
def FullInformationApproximatelyIdentifies (langs : ι → Set α) (M : List α → ι) :
    Prop :=
  ∀ target (stream : ℕ → α), Generic.Presents stream (langs target) →
    ∃ T, ∀ t, T ≤ t →
      AlmostEquivalent (langs (M (elementHistoryPrefix stream t))) (langs target)

def FullInformationApproximatelyIdentifiable (langs : ι → Set α) : Prop :=
  ∃ M : List α → ι, FullInformationApproximatelyIdentifies langs M

/-- Full-information approximate identification forces the weak Angluin
condition (nonempty languages, countable universe). -/
theorem weakAngluin_of_fullInformationApproximatelyIdentifiable [Countable α]
    (langs : ι → Set α) (hne : ∀ i, (langs i).Nonempty)
    (h : FullInformationApproximatelyIdentifiable langs) :
    WeakAngluinCondition langs := by
  obtain ⟨M, hM⟩ := h
  intro i
  let P : List α → Set α → Prop := fun xs K => AlmostEquivalent (langs (M xs)) K
  have hlearn : ∀ K ∈ Set.range langs, ∀ s, Generic.Presents s K →
      ∃ T, ∀ t ≥ T, P (textPrefix s t) K := by
    rintro _ ⟨j, rfl⟩ s hs
    obtain ⟨T, hT⟩ := hM j s hs
    refine ⟨T, fun t ht => ?_⟩
    have h := hT t ht
    rwa [elementHistoryPrefix, ← textPrefix_eq_ofFn] at h
  obtain ⟨T, hT, hw⟩ := GenLimit.Support.finite_witness_compatible (Set.range langs)
    (by rintro _ ⟨j, rfl⟩; exact hne j) P hlearn ⟨i, rfl⟩
  refine ⟨T, hT, fun j hTj hji => ?_⟩
  obtain ⟨xs, -, hK, hL⟩ := hw (langs j) ⟨j, rfl⟩ hTj hji.subset
  exact (almostEquivalent_trans (almostEquivalent_symm hK) hL).1

/-- An incremental learner is a full-information learner that replays the
history from its initial state. -/
theorem IncrementallyApproximatelyIdentifiableIndexed.fullInformation
    {langs : ι → Set α} (h : IncrementallyApproximatelyIdentifiableIndexed langs) :
    FullInformationApproximatelyIdentifiable langs := by
  obtain ⟨learner, initial, hl⟩ := h
  refine ⟨incrementalLearnerOnHistory learner initial, fun target stream hP => ?_⟩
  obtain ⟨T, hT⟩ := hl target stream hP
  refine ⟨T, fun t ht => ?_⟩
  rw [elementHistoryPrefix, incrementalLearnerOnHistory_prefix]
  exact hT t ht

/-- The weak Angluin boundary: a collection of nonempty languages over a
countable universe that violates the weak Angluin condition is approximately
identifiable neither by a full-information learner nor by an incremental
one. -/
theorem weak_angluin_obstruction [Countable α]
    (langs : ι → Set α) (hne : ∀ i, (langs i).Nonempty)
    (hviolate : ¬WeakAngluinCondition langs) :
    ¬FullInformationApproximatelyIdentifiable langs ∧
      ¬IncrementallyApproximatelyIdentifiableIndexed langs := by
  have hfull : ¬FullInformationApproximatelyIdentifiable langs :=
    fun h => hviolate (weakAngluin_of_fullInformationApproximatelyIdentifiable langs hne h)
  exact ⟨hfull, fun h => hfull h.fullInformation⟩

end GenLimit.BoundedMemory
