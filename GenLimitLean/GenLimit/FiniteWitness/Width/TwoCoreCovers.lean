import GenLimit.FiniteWitness.Width.TwoCore
import GenLimit.FiniteWitness.Width.CoverConditions

/-!
# The two-core class satisfies both earlier cover conditions

The two-core class consists of the supersets of either block. It is the union of two classes
with infinite common intersections, and it also has an increasing EUC cover: layer `n` keeps
the one-sided targets that miss one of the first `n + 1` points of the other block, so the
first `n + 1` points of a target's own block exclude every one-sided target of the other kind.
The anchored classes are subfamilies, so both conditions pass to them.
-/

namespace GenLimit.FiniteWitness.TwoCore

open GenLimit.FiniteWitness

theorem range_inl_infinite : (Set.range (Sum.inl : ℕ → Point)).Infinite :=
  Set.infinite_range_of_injective Sum.inl_injective

theorem range_inr_infinite : (Set.range (Sum.inr : ℕ → Point)).Infinite :=
  Set.infinite_range_of_injective Sum.inr_injective

/-- The supersets of either block form an EUC class. -/
theorem left_side_euc : EventuallyUnboundedClosure {L : Set Point | HasLeft L} := by
  apply euc_of_core_infinite
  apply range_inl_infinite.mono
  rintro _ ⟨a, rfl⟩ M hM
  exact hM a

theorem right_side_euc : EventuallyUnboundedClosure {L : Set Point | HasRight L} := by
  apply euc_of_core_infinite
  apply range_inr_infinite.mono
  rintro _ ⟨b, rfl⟩ M hM
  exact hM b

/-- The two-core class is a union of two EUC classes (Corollary 14 of Li--Raman--Tewari). -/
theorem isFiniteEUCUnion : IsFiniteEUCUnion family := by
  refine ⟨2, ![{L | HasLeft L}, {L | HasRight L}], ?_, ?_⟩
  · ext L
    simp only [family, Set.mem_setOf_eq, Set.mem_iUnion, Fin.exists_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  · intro i
    fin_cases i
    · exact left_side_euc
    · exact right_side_euc

/-- Layer `n` of the increasing cover. -/
def layer (n : ℕ) : Set (Set Point) :=
  {L | L ∈ family ∧ (HasLeft L ∨ ∃ i ≤ n, Sum.inl i ∉ L) ∧
    (HasRight L ∨ ∃ i ≤ n, Sum.inr i ∉ L)}

theorem layer_mono : Monotone layer := by
  intro m n hmn L ⟨hL, hleft, hright⟩
  refine ⟨hL, ?_, ?_⟩
  · rcases hleft with h | ⟨i, hi, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨i, hi.trans hmn, h⟩
  · rcases hright with h | ⟨i, hi, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨i, hi.trans hmn, h⟩

theorem family_eq_iUnion_layer : family = ⋃ n, layer n := by
  ext L
  constructor
  · intro hL
    have hleft : ∃ n, HasLeft L ∨ ∃ i ≤ n, Sum.inl i ∉ L := by
      by_cases h : HasLeft L
      · exact ⟨0, Or.inl h⟩
      · obtain ⟨i, hi⟩ := not_forall.mp h
        exact ⟨i, Or.inr ⟨i, le_rfl, hi⟩⟩
    have hright : ∃ n, HasRight L ∨ ∃ i ≤ n, Sum.inr i ∉ L := by
      by_cases h : HasRight L
      · exact ⟨0, Or.inl h⟩
      · obtain ⟨i, hi⟩ := not_forall.mp h
        exact ⟨i, Or.inr ⟨i, le_rfl, hi⟩⟩
    obtain ⟨m, hm⟩ := hleft
    obtain ⟨n, hn⟩ := hright
    refine Set.mem_iUnion.mpr ⟨max m n, hL, ?_, ?_⟩
    · rcases hm with h | ⟨i, hi, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨i, hi.trans (le_max_left m n), h⟩
    · rcases hn with h | ⟨i, hi, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨i, hi.trans (le_max_right m n), h⟩
  · intro hL
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hL
    exact hn.1

/-- In a layer, the first `n + 1` points of the left block exclude every target lacking the
left block, so every target containing it has closure containing the whole left block. -/
theorem layer_euc (n : ℕ) : EventuallyUnboundedClosure (layer n) := by
  intro L ⟨hL, _, _⟩
  rcases hL with hL | hR
  · refine ⟨(Finset.range (n + 1)).map Function.Embedding.inl, ?_, ?_⟩
    · intro x hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
      exact hL a
    · apply range_inl_infinite.mono
      rintro _ ⟨a, rfl⟩ M ⟨_, hMleft, _⟩ hFM
      rcases hMleft with h | ⟨i, hi, h⟩
      · exact h a
      · exact absurd (hFM (Finset.mem_map_of_mem _ (Finset.mem_range.mpr (by omega)))) h
  · refine ⟨(Finset.range (n + 1)).map Function.Embedding.inr, ?_, ?_⟩
    · intro x hx
      obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hx
      exact hR b
    · apply range_inr_infinite.mono
      rintro _ ⟨b, rfl⟩ M ⟨_, _, hMright⟩ hFM
      rcases hMright with h | ⟨i, hi, h⟩
      · exact h b
      · exact absurd (hFM (Finset.mem_map_of_mem _ (Finset.mem_range.mpr (by omega)))) h

/-- The two-core class has an increasing EUC cover. -/
theorem hasIncreasingEUCCover : HasIncreasingEUCCover family :=
  ⟨layer, layer_mono, family_eq_iUnion_layer, layer_euc⟩

/-- Every anchored class satisfies both earlier cover conditions. -/
theorem anchored_covered (k : ℕ) :
    IsFiniteEUCUnion (Anchored.family k) ∧ HasIncreasingEUCCover (Anchored.family k) :=
  ⟨isFiniteEUCUnion.mono (anchored_subset k), hasIncreasingEUCCover.mono (anchored_subset k)⟩

end GenLimit.FiniteWitness.TwoCore
