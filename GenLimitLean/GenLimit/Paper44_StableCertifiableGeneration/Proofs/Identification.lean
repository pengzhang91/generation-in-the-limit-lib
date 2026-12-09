import GenLimit.Paper44_StableCertifiableGeneration.Proofs.Certifiable

/-!
# Identification: Theorem 2.5 and the arrow identification → stable

* Identification gives stable generation (output the hypothesis when it is
  infinite).
* Identifiability gives a tell-tale assignment (Angluin), via the locking
  sequences of `exists_assignment_of_stable` applied to the identifier.
* For countable collections, tell-tales give an identifier (Angluin's
  learner) and a non-clashing assignment; non-clashing assignments are
  tell-tale assignments, so `ITD ≤ NCTD⁺`.
-/

namespace GenLimit.StableCertifiableGeneration

universe u

variable {X : Type u}

/-- Identification implies stable generation (Figure 1, identification →
stable). -/
theorem stablyGeneratable_of_identifiable [Infinite X] {H : Set (Set X)}
    (hH : Generic.UUS H) (h : IdentifiableInLimit H) : StablyGeneratable H := by
  sorry

/-- Angluin: an identifiable collection of infinite languages has a tell-tale
assignment (no countability of the collection is needed). -/
theorem tellTaleAssignment_of_identifiable [Countable X] {H : Set (Set X)}
    (hH : Generic.UUS H) (h : IdentifiableInLimit H) :
    ∃ T : Set X → Finset X, IsTellTaleAssignment H T := by
  sorry

/-- Angluin: a countable collection with a tell-tale assignment is
identifiable in the limit. -/
theorem identifiable_of_tellTaleAssignment {H : Set (Set X)} (hC : H.Countable)
    (h : ∃ T : Set X → Finset X, IsTellTaleAssignment H T) : IdentifiableInLimit H := by
  sorry

/-- A non-clashing assignment is a tell-tale assignment. -/
theorem isTellTaleAssignment_of_nonClashing {H : Set (Set X)}
    {T : Set X → Finset X} (h : IsNonClashingAssignment H T) :
    IsTellTaleAssignment H T := by
  sorry

/-- A countable collection with a tell-tale assignment has a non-clashing
assignment (add, for each earlier language not containing `L`, one point of
`L` outside it). -/
theorem nonClashing_of_tellTaleAssignment {H : Set (Set X)} (hC : H.Countable)
    (h : ∃ T : Set X → Finset X, IsTellTaleAssignment H T) :
    ∃ T : Set X → Finset X, IsNonClashingAssignment H T := by
  sorry

theorem itd_le_nctdPlus (H : Set (Set X)) : ITD H ≤ NCTDPlus H := by
  sorry

/-- Theorem 2.5. -/
theorem identifiable_iff_tellTale_iff_nonClashing [Countable X] {H : Set (Set X)}
    (hH : Generic.UUS H) (hC : H.Countable) :
    (IdentifiableInLimit H ↔ ∃ T : Set X → Finset X, IsTellTaleAssignment H T) ∧
      ((∃ T : Set X → Finset X, IsTellTaleAssignment H T) ↔
        ∃ T : Set X → Finset X, IsNonClashingAssignment H T) :=
  ⟨⟨tellTaleAssignment_of_identifiable hH, identifiable_of_tellTaleAssignment hC⟩,
    ⟨nonClashing_of_tellTaleAssignment hC,
      fun ⟨T, hT⟩ => ⟨T, isTellTaleAssignment_of_nonClashing hT⟩⟩⟩

end GenLimit.StableCertifiableGeneration
