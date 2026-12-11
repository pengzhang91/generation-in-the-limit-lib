import GenLimit.Paper39_DenseGeneration.PublicV1.Validity
import GenLimit.Paper39_DenseGeneration.Partial.Critical

/-!
# Public v1: Lemma 3.18 (validity over the intersection closure)

Public v1 runs its KM-critical patient-scope machine on the family of
finite intersections, with finite intersections discarded.  This is the same
family as `PartialEnumeration.closure`.

The printed proof picks the highest critical index in a block and argues that
it eventually stops changing and lies in the next block.  With KM criticality
the second step can fail (the registry records this).  The statement is still
true, with a different witness: the intersection of all original languages of
index at most `z` that contain the presented set `E`.  This intersection
contains `E`, lies inside the true language `L z`, and is contained in every
closure language of smaller binary code that eventually stays consistent, since
such a code only uses original indices at most `z` whose languages contain `E`.
So it is KM-critical at all late times, and `PublicV1.Validity` applies.
-/

namespace GenLimit.DenseGeneration.PublicV1

open GenLimit GenLimit.PartialEnumeration

theorem codeSupport_twoPowSum (s : Finset ℕ) : codeSupport (∑ i ∈ s, 2 ^ i) = s := by
  simp [codeSupport, Finset.equivBitIndices_apply]

/-- Original indices up to `z` whose languages contain `E`. -/
noncomputable def containingIndices (O : OracleFamily) (E : Language) (z : ℕ) :
    Finset ℕ := by
  classical
  exact (Finset.range (z + 1)).filter fun i => E ⊆ O.language i

theorem mem_containingIndices {O : OracleFamily} {E : Language} {z i : ℕ} :
    i ∈ containingIndices O E z ↔ i ≤ z ∧ E ⊆ O.language i := by
  classical
  simp [containingIndices, Nat.lt_succ_iff]

/-- Binary code of `containingIndices`. -/
noncomputable def containingCode (O : OracleFamily) (E : Language) (z : ℕ) : ℕ :=
  ∑ i ∈ containingIndices O E z, 2 ^ i

theorem codeSupport_containingCode (O : OracleFamily) (E : Language) (z : ℕ) :
    codeSupport (containingCode O E z) = containingIndices O E z :=
  codeSupport_twoPowSum _

theorem containingCode_lt (O : OracleFamily) (E : Language) (z : ℕ) :
    containingCode O E z < 2 ^ (z + 1) :=
  Nat.geomSum_lt le_rfl fun _ hi => Nat.lt_succ_of_le (mem_containingIndices.mp hi).1

theorem subset_codedIntersection_containingCode (O : OracleFamily) (E : Language) (z : ℕ) :
    E ⊆ codedIntersection O.language (containingCode O E z) := by
  intro x hx i hi
  rw [codeSupport_containingCode] at hi
  exact (mem_containingIndices.mp hi).2 hx

theorem codedIntersection_containingCode_subset
    {O : OracleFamily} {E : Language} {z : ℕ} (hz : E ⊆ O.language z) :
    codedIntersection O.language (containingCode O E z) ⊆ O.language z := by
  apply codedIntersection_subset_original
  rw [codeSupport_containingCode]
  exact mem_containingIndices.mpr ⟨le_rfl, hz⟩

theorem goodCode_containingCode
    {O : OracleFamily} {E : Language} {z : ℕ}
    (hE : E.Infinite) (hz : E ⊆ O.language z) :
    GoodCode O (containingCode O E z) := by
  refine ⟨?_, hE.mono (subset_codedIntersection_containingCode O E z)⟩
  intro h0
  have hmem : z ∈ codeSupport (containingCode O E z) := by
    rw [codeSupport_containingCode]
    exact mem_containingIndices.mpr ⟨le_rfl, hz⟩
  rw [h0] at hmem
  simp [codeSupport] at hmem

/-- Every code below `2 ^ (z + 1)` whose intersection contains `E` uses only
indices in `containingIndices`, so its intersection contains the
`containingCode` intersection. -/
theorem codedIntersection_containingCode_subset_of_lt
    {O : OracleFamily} {E : Language} {z q : ℕ}
    (hq : q < 2 ^ (z + 1)) (hEq : E ⊆ codedIntersection O.language q) :
    codedIntersection O.language (containingCode O E z) ⊆
      codedIntersection O.language q := by
  intro x hx i hi
  apply hx i
  rw [codeSupport_containingCode, mem_containingIndices]
  exact ⟨Nat.le_of_lt_succ (mem_codeSupport_lt_of_lt_two_pow hq hi),
    fun y hy => hEq hy i hi⟩

/-- The closure index of the containing intersection. -/
noncomputable def containingIndex (O : OracleFamily) (E : Language) (z : ℕ) : ℕ :=
  closureIndex O (containingCode O E z)

/-- The containing intersection is KM-critical in the closure family at all
late times. -/
theorem containingIndex_eventually_critical
    (O : OracleFamily) {stream : ℕ → ℕ} {E : Language} {z : ℕ}
    (hP : Presents stream E) (hE : E.Infinite) (hz : E ⊆ O.language z) :
    ∃ T, ∀ t, T ≤ t → Critical (closure O).language stream t (containingIndex O E z) := by
  have hgood := goodCode_containingCode hE hz
  have hlang : (closure O).language (containingIndex O E z) =
      codedIntersection O.language (containingCode O E z) :=
    closure_language_closureIndex O hgood
  obtain ⟨T, hT⟩ := finite_scope_eventually_consistent_iff_presented_subset
    (C := (closure O).language) hP (containingIndex O E z + 1)
  refine ⟨T, fun t ht => ⟨?_, ?_⟩⟩
  · apply consistent_of_presented_subset hP
    rw [hlang]
    exact subset_codedIntersection_containingCode O E z
  · intro j hj hcon
    have hEj : E ⊆ (closure O).language j := (hT t ht j (Nat.lt_succ_of_le hj)).1 hcon
    have hcode : closureCode O j ≤ containingCode O E z := by
      rw [← closureCode_closureIndex O hgood]
      exact (closureCode_strictMono O).monotone hj
    rw [hlang]
    exact codedIntersection_containingCode_subset_of_lt
      (lt_of_le_of_lt hcode (containingCode_lt O E z)) hEj

/-- Public v1, Lemma 3.18: on a presentation of an infinite subset of a family
member (repetitions allowed), the public-v1 machine run on the intersection
closure eventually outputs only elements of that member, with the usual
novelty guarantees. -/
theorem lemma_3_18
    (O : OracleFamily) {stream : ℕ → ℕ} {E : Language} {z : ℕ}
    (hP : Presents stream E) (hE : E.Infinite) (hz : E ⊆ O.language z) :
    ∃ T, ∀ t, T ≤ t →
      output (closure O) stream t ∈ O.language z ∧
      (∀ s, s ≤ t → stream s ≠ output (closure O) stream t) ∧
      (∀ s, s < t → output (closure O) stream s ≠ output (closure O) stream t) := by
  obtain ⟨Tc, hcrit⟩ := containingIndex_eventually_critical O hP hE hz
  obtain ⟨T, hT⟩ := output_eventually_mem_of_critical_witness (closure O) hP
    (closure_onModel O hP hz) hcrit
  refine ⟨T, fun t ht => ⟨?_, fun s hs => stream_ne_output _ stream hs,
    fun s hs => output_ne_of_lt _ stream hs⟩⟩
  have hmem := hT t ht
  rw [containingIndex, closure_language_closureIndex O (goodCode_containingCode hE hz)] at hmem
  exact codedIntersection_containingCode_subset hz hmem

end GenLimit.DenseGeneration.PublicV1
