import GenLimit.FiniteWitness.Width.CoverConditions

/-!
# Observable covers

The finite-witness condition restated as a cover indexed by observed samples: a monotone
assignment of subclasses `G S ⊆ H` to finite samples `S`, such that every member enters `G S` at
some sample `S` it contains, and whenever some member of `G S` contains `S`, the members of `G S`
containing `S` have infinite positive closure. From a witness assignment, `G S` is the set of
members whose witnesses have been observed in `S`; its members containing `S` form the active
family, so the closure is the active core.
-/

namespace GenLimit.FiniteWitness

variable {α : Type*}

/-- Finite witnesses are exactly monotone covers indexed by observed samples, with infinite
closure at the index sample. -/
theorem finiteWitnesses_iff_observableCover (H : Set (Set α)) :
    HasFiniteWitnesses H ↔
      ∃ G : Finset α → Set (Set α), Monotone G ∧ (∀ S, G S ⊆ H) ∧
        (∀ L ∈ H, ∃ S : Finset α, (↑S : Set α) ⊆ L ∧ L ∈ G S) ∧
        ∀ S : Finset α, (∃ L ∈ G S, (↑S : Set α) ⊆ L) → (positiveClosure (G S) S).Infinite := by
  classical
  constructor
  · rintro ⟨T, hpos, hcore⟩
    refine ⟨fun S => {L | L ∈ H ∧ T L ⊆ S}, ?_, fun S L hL => hL.1, ?_, ?_⟩
    · intro S S' hSS' L hL
      exact ⟨hL.1, hL.2.trans hSS'⟩
    · intro L hL
      exact ⟨T L, hpos L hL, hL, Finset.Subset.refl _⟩
    · rintro S ⟨L, hL, hSL⟩
      apply (hcore S ⟨L, hL.1, hL.2, hSL⟩).mono
      intro x hx M hM hSM
      exact hx M ⟨hM.1, hM.2, hSM⟩
  · rintro ⟨G, hmono, hGH, hcov, hcl⟩
    let T : Set α → Finset α := fun L =>
      if h : ∃ S : Finset α, (↑S : Set α) ⊆ L ∧ L ∈ G S then h.choose else ∅
    have hT : ∀ L ∈ H, (↑(T L) : Set α) ⊆ L ∧ L ∈ G (T L) := by
      intro L hL
      have h := hcov L hL
      simp only [T, dif_pos h]
      exact h.choose_spec
    refine ⟨T, fun L hL => (hT L hL).1, ?_⟩
    rintro S ⟨L, hL, hTS, hSL⟩
    apply (hcl S ⟨L, hmono hTS (hT L hL).2, hSL⟩).mono
    intro x hx M hM
    exact hx M (hmono hM.2.1 (hT M hM.1).2) hM.2.2

end GenLimit.FiniteWitness
