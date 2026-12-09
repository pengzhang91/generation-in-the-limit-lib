import GenLimit.Paper37_GloballyConsistentColoring.Results.Supporting

/-!
# Paper 37 proofs: the prefix code witnesses the existence form of Theorem 10

`J(L)_i = code({x₀, …, x_i})` is Borel, because its `i`-th coordinate depends
only on the first `i + 1` entries of the enumeration, so each coordinate fibre
is a countable union of cylinders (9). As a terminal coloring it is the
finite-prefix coloring with palette `ℕ` of `Examples.prefixCodeScheme`, which
distinguishes every proper inclusion of infinite sets. So the printed existence
statement of Theorem 10 holds trivially, with no use of the [CKP26] coloring.
-/

namespace GenLimit.GloballyConsistentColoring

/-- The prefix code `J(L)_i = code({x₀, …, x_i})`. -/
noncomputable def prefixCodeMap : InfSet → ℕ → ℕ :=
  fun X i => Encodable.encode ((Finset.range (i + 1)).image X.enum)

theorem prefixCodeMap_eq_vec (X : InfSet) (i : ℕ) :
    prefixCodeMap X i =
      Encodable.encode (Finset.univ.image fun k : Fin (i + 1) => X.enum k) := by
  classical
  unfold prefixCodeMap
  congr 1
  ext y
  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, k.2, rfl⟩

theorem borelMap_prefixCodeMap : BorelMap prefixCodeMap := by
  classical
  refine borelMap_of_coord fun i p => ?_
  have hg : Measurable fun v : Fin (i + 1) → ℕ => Encodable.encode (Finset.univ.image v) :=
    Measurable.of_discrete
  have h := (hg.comp (InfSet.measurable_prefixVec (i + 1))) (measurableSet_singleton p)
  convert h using 1
  ext X
  simp only [Set.mem_setOf_eq, Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff,
    prefixCodeMap_eq_vec]

/-- On a member `x` of an infinite `L`, the Borel coloring of the prefix code is
the finite-prefix coloring `prefixCodeScheme`. -/
theorem borelScheme_prefixCodeMap {L : Set ℕ} (hL : L.Infinite) {x : ℕ} (hx : x ∈ L) :
    borelScheme prefixCodeMap L x = prefixCodeScheme L x := by
  classical
  have hx' : (⟨L, hL⟩ : InfSet).enum (Nat.count (· ∈ L) x) = x := InfSet.enum_count (X := ⟨L, hL⟩) hx
  rw [← hx']
  have h1 := borelScheme_enum prefixCodeMap ⟨L, hL⟩ (Nat.count (· ∈ L) x)
  have h2 := prefixScheme_enum (fun S : Finset ℕ => Encodable.encode S) ⟨L, hL⟩ (Nat.count (· ∈ L) x)
  exact h1.trans h2.symm

/-- The prefix code is distinguishing on all infinite subsets of `ℕ`. -/
theorem prefixCodeMap_distinguishable :
    DistinguishableColoring infiniteLanguages (borelScheme prefixCodeMap) := by
  classical
  intro L hL L' hL' hss
  obtain ⟨y, hyL, hyL'⟩ := Set.exists_of_ssubset hss
  obtain ⟨x, hxL', hyx⟩ := Set.Infinite.exists_gt hL' y
  refine ⟨x, hxL', fun he => ?_⟩
  rw [borelScheme_prefixCodeMap hL' hxL', borelScheme_prefixCodeMap hL (hss.1 hxL')] at he
  have he' : prefixSet L' x = prefixSet L x := Encodable.encode_injective he
  have hy : y ∈ prefixSet L x := by
    simp only [prefixSet, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hyL⟩
  rw [← he'] at hy
  simp only [prefixSet, Finset.mem_filter] at hy
  exact hyL' hy.2

end GenLimit.GloballyConsistentColoring
