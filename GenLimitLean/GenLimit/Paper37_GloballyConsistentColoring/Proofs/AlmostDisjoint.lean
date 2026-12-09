import GenLimit.Paper37_GloballyConsistentColoring.Definitions

/-!
# Paper 37 proofs: the almost-disjoint families of Theorem 5 (equation (2))

`M_r = {b(r_{≤i}) : i ≥ 0}` for an infinite bit string `r`, with `b` the
`Encodable` code of lists. Two different branches share only the codes of their
common prefixes, so `{M_r}` is almost disjoint; moving it into `L` along the
increasing enumeration of `L` gives the family `M_L` (p. 12).
-/

namespace GenLimit.GloballyConsistentColoring

/-- `M_r` of equation (2): the codes of the finite prefixes `r_{≤i}`. -/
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

/-- Equation (2) and the families `M_α` (pp. 11–12). -/
theorem exists_almostDisjoint_family' (L : Set ℕ) (hL : L.Infinite) :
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

end GenLimit.GloballyConsistentColoring
