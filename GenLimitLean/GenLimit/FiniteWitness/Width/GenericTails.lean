import GenLimit.FiniteWitness.Width.CoverConditions

/-!
# Generic tails

Fix a head `P` and a disjoint tail region `Y`, and consider the full type of sets `P ∪ D` with
`D ⊆ Y`. At each sample the active members of this type have a common tail inside `Y`, their
type core. A valid assignment has only countably many type cores, one per finite sample. A tail
`D` that contains no infinite type core is generic: the target `P ∪ D` is never active together
with a target that meets the head in a finite set, because the joint active core would then be
finite.
-/

namespace GenLimit.FiniteWitness

variable {α : Type*}

/-- The common tail of the active members of a full type `{P ∪ D : D ⊆ Y}` at a sample. -/
def typeCore (H : Set (Set α)) (T : Set α → Finset α) (P Y : Set α) (S : Finset α) : Set α :=
  {y | y ∈ Y ∧ ∀ D ⊆ Y, P ∪ D ∈ active H T S → y ∈ D}

/-- There are only countably many type cores, one for each finite sample. -/
theorem typeCore_countable [Countable α] (H : Set (Set α)) (T : Set α → Finset α)
    (P Y : Set α) : (Set.range (typeCore H T P Y)).Countable :=
  Set.countable_range _

/-- Generic tails: a tail that contains no infinite type core is never active together with a
target meeting the head `P` in a finite set. -/
theorem generic_tail_not_coactive {H : Set (Set α)} {T : Set α → Finset α} (hT : Valid H T)
    {P Y D K : Set α} (hPY : Disjoint P Y) (hDY : D ⊆ Y)
    (hgen : ∀ S : Finset α, (typeCore H T P Y S).Infinite → ¬ typeCore H T P Y S ⊆ D)
    (hK : (K ∩ P).Finite) {S : Finset α}
    (hL : P ∪ D ∈ active H T S) (hKa : K ∈ active H T S) : False := by
  have hJ : (activeCore H T S).Infinite := hT.2 S ⟨_, hL⟩
  have htype : typeCore H T P Y S ⊆ D := fun y hy => hy.2 D hDY hL
  have htfin : (typeCore H T P Y S).Finite := by
    by_contra hinf
    exact hgen S hinf htype
  apply hJ
  apply (hK.union htfin).subset
  intro x hx
  rcases hx _ hL with hxP | hxD
  · exact Or.inl ⟨hx K hKa, hxP⟩
  · refine Or.inr ⟨hDY hxD, fun D' _ hD' => ?_⟩
    rcases hx _ hD' with hxP | hxD'
    · exact absurd (hDY hxD) (Set.disjoint_left.mp hPY hxP)
    · exact hxD'

end GenLimit.FiniteWitness
