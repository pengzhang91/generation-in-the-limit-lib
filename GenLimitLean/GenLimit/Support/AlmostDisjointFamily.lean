import Mathlib.Data.Nat.Nth
import Mathlib.Logic.Equiv.List

/-!
# Almost-disjoint families of size continuum

Every infinite `L ⊆ ℕ` contains a family of infinite subsets, indexed
injectively by the infinite bit strings `ℕ → Bool`, any two of which meet in a
finite set.

For a bit string `r`, `branchSet r = {code(r_{≤i}) : i ≥ 0}` is the set of
codes of its finite prefixes. Two different branches share only the codes of
their common prefixes. Moving these sets into `L` along the increasing
enumeration of `L` gives the family.
-/

namespace GenLimit.Support.AlmostDisjoint

/-- The codes of the finite prefixes `r_{≤i}` of a bit string `r`. -/
def branchSet (r : ℕ → Bool) : Set ℕ :=
  Set.range fun i => Encodable.encode ((List.range (i + 1)).map r)

theorem branchSet_infinite (r : ℕ → Bool) : (branchSet r).Infinite := by
  refine Set.infinite_range_of_injective fun i j h => ?_
  have h' := congrArg List.length (Encodable.encode_injective h)
  simpa using h'

/-- Two different branches share only the codes of finitely many common
prefixes. -/
theorem branchSet_inter_finite {r s : ℕ → Bool} (h : r ≠ s) :
    (branchSet r ∩ branchSet s).Finite := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  refine ((Set.finite_Iio i).image fun j => Encodable.encode ((List.range (j + 1)).map r)).subset ?_
  rintro _ ⟨⟨j, rfl⟩, ⟨k, hk⟩⟩
  have hlist := Encodable.encode_injective hk
  have hlen := congrArg List.length hlist
  have hjk : j = k := (by simpa using hlen : k = j).symm
  subst hjk
  refine ⟨j, ?_, rfl⟩
  by_contra hji
  apply hi
  have hmem : i < j + 1 := by simp only [Set.mem_Iio, not_lt] at hji; omega
  have := congrArg (fun l : List Bool => l[i]?) hlist
  simpa [List.getElem?_map, List.getElem?_range hmem] using this.symm

/-- Every infinite `L ⊆ ℕ` contains continuum many infinite subsets, indexed
injectively by `ℕ → Bool`, with pairwise finite intersections. -/
theorem exists_family (L : Set ℕ) (hL : L.Infinite) :
    ∃ M : (ℕ → Bool) → Set ℕ, Function.Injective M ∧ (∀ r, M r ⊆ L ∧ (M r).Infinite) ∧
      ∀ r s, r ≠ s → (M r ∩ M s).Finite := by
  have hinj : Function.Injective (Nat.nth (· ∈ L)) := Nat.nth_injective hL
  have hfin : ∀ r s, r ≠ s → (Nat.nth (· ∈ L) '' branchSet r ∩ Nat.nth (· ∈ L) '' branchSet s).Finite :=
    fun r s h => by
      rw [← Set.image_inter hinj]
      exact (branchSet_inter_finite h).image _
  have hinf : ∀ r, (Nat.nth (· ∈ L) '' branchSet r).Infinite := fun r =>
    (branchSet_infinite r).image hinj.injOn
  refine ⟨fun r => Nat.nth (· ∈ L) '' branchSet r, fun r s h => ?_, fun r => ⟨?_, hinf r⟩, hfin⟩
  · by_contra hrs
    have := hfin r s hrs
    have h' : Nat.nth (· ∈ L) '' branchSet r = Nat.nth (· ∈ L) '' branchSet s := h
    rw [h', Set.inter_self] at this
    exact hinf s this
  · rintro _ ⟨n, -, rfl⟩
    exact Nat.nth_mem_of_infinite hL n

end GenLimit.Support.AlmostDisjoint
