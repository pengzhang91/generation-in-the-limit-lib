import GenLimit.Paper37_GloballyConsistentColoring.Proofs.GalvinPrikry
import GenLimit.Support.Asymptotics.NthDensity

/-!
# Paper 37 proofs: the canonicalization lemma (Lemma 5.3) and equation (12)

* `exists_constant_color`: the inner loop (⋆⋆) of Lemma 5.3. For one finite
  `S` and one index `m`, Galvin–Prikry applied once per color shrinks any
  reservoir `Q` to a `Y` on which `J(S ∪ T)_m` does not depend on `T ⊆ Y`.
* `exists_constant_colors`: the outer loop (⋆), for a finite family of sets.
* `canonical_sequence`: the inductive construction of `x₀ < x₁ < ⋯` and of the
  reservoirs `Z_n`.
* `lemma_5_3'`: Lemma 5.3.
* `canonical_prefix_eq'`: equation (12).
-/

namespace GenLimit.GloballyConsistentColoring

variable {P : Type}

namespace InfSet

/-- `Q_{>m}`, the members of `Q` above `m`. -/
def above (Q : InfSet) (m : ℕ) : InfSet :=
  ⟨Q.carrier ∩ {y | m < y},
    (Q.infinite.diff (Set.finite_Iic m)).mono fun _ hy => ⟨hy.1, by
      have h := hy.2
      simp only [Set.mem_Iic, not_le] at h
      exact h⟩⟩

theorem above_subset (Q : InfSet) (m : ℕ) : (Q.above m).carrier ⊆ Q.carrier :=
  fun _ h => h.1

end InfSet

/-! ## Lemma 5.3 -/

/-- The inner loop (⋆⋆) of Lemma 5.3: for a finite palette, any reservoir `Q`
has an infinite `Y ⊆ Q` on which `T ↦ J(S ∪ T)_m` is constant. -/
theorem exists_constant_color (hGP : GalvinPrikry) [Finite P] (J : InfSet → ℕ → P)
    (hJ : BorelMap J) (S : Finset ℕ) (m : ℕ) (Q : InfSet) :
    ∃ Y : InfSet, Y.carrier ⊆ Q.carrier ∧ ∃ p : P,
      ∀ T : InfSet, T.carrier ⊆ Y.carrier → J (InfSet.unionFinset S T) m = p := by
  classical
  haveI : Countable P := Finite.to_countable
  -- induction on a finite set of colors that contains every value on `[Q]^ω`
  suffices H : ∀ C : Finset P, ∀ Q : InfSet,
      (∀ T : InfSet, T.carrier ⊆ Q.carrier → J (InfSet.unionFinset S T) m ∈ C) →
      ∃ Y : InfSet, Y.carrier ⊆ Q.carrier ∧ ∃ p : P,
        ∀ T : InfSet, T.carrier ⊆ Y.carrier → J (InfSet.unionFinset S T) m = p by
    haveI : Fintype P := Fintype.ofFinite P
    exact H Finset.univ Q fun _ _ => Finset.mem_univ _
  intro C
  induction C using Finset.induction_on with
  | empty =>
    intro Q hQ
    exact absurd (hQ Q subset_rfl) (Finset.notMem_empty _)
  | insert c C hc ih =>
    intro Q hQ
    obtain ⟨Y, hYQ, hdich⟩ := theorem_8' hGP Q {T | J (InfSet.unionFinset S T) m = c}
      (claim_5_4' J hJ S m c)
    rcases hdich with hin | hout
    · exact ⟨Y, hYQ, c, fun T hT => hin T hT⟩
    · obtain ⟨Y', hY'Y, p, hp⟩ := ih Y fun T hT => by
        have h1 := hQ T (hT.trans hYQ)
        rcases Finset.mem_insert.1 h1 with h | h
        · exact absurd h (hout T hT)
        · exact h
      exact ⟨Y', hY'Y.trans hYQ, p, hp⟩

/-- The outer loop (⋆) of Lemma 5.3: one infinite `Y ⊆ Q` works for every set
of a finite family `𝒮` at once. -/
theorem exists_constant_colors (hGP : GalvinPrikry) [Finite P] (J : InfSet → ℕ → P)
    (hJ : BorelMap J) (𝒮 : Finset (Finset ℕ)) (Q : InfSet) :
    ∃ Y : InfSet, Y.carrier ⊆ Q.carrier ∧ ∃ g : Finset ℕ → P,
      ∀ S ∈ 𝒮, ∀ T : InfSet, T.carrier ⊆ Y.carrier →
        J (InfSet.unionFinset S T) (S.card - 1) = g S := by
  classical
  induction 𝒮 using Finset.induction_on generalizing Q with
  | empty => exact ⟨Q, subset_rfl, fun _ => J Q 0, fun S hS => absurd hS (Finset.notMem_empty _)⟩
  | insert S₀ 𝒮 _ ih =>
    obtain ⟨Y₁, hY₁, g₁, hg₁⟩ := ih Q
    obtain ⟨Y₂, hY₂, p, hp⟩ := exists_constant_color hGP J hJ S₀ (S₀.card - 1) Y₁
    refine ⟨Y₂, hY₂.trans hY₁, fun S => if S = S₀ then p else g₁ S, fun S hS T hT => ?_⟩
    by_cases h : S = S₀
    · subst h
      simp only [if_true]
      exact hp T hT
    · simp only [if_neg h]
      exact hg₁ S ((Finset.mem_insert.1 hS).resolve_left h) T (hT.trans hY₂)

/-- The inductive construction in the proof of Lemma 5.3: an increasing
`x₀ < x₁ < ⋯` and colors `g n S` such that every nonempty `S ⊆ {x₀, …, x_n}`
containing `x_n`, followed by any infinite tail of `{x_{n+1}, x_{n+2}, …}`,
gets the color `g n S` at its largest element. -/
theorem canonical_sequence (hGP : GalvinPrikry) [Finite P] (J : InfSet → ℕ → P)
    (hJ : BorelMap J) :
    ∃ x : ℕ → ℕ, ∃ g : ℕ → Finset ℕ → P, StrictMono x ∧
      ∀ n (S : Finset ℕ), (↑S : Set ℕ) ⊆ x '' Set.Iic n → x n ∈ S →
        ∀ T : InfSet, T.carrier ⊆ x '' Set.Ioi n →
          J (InfSet.unionFinset S T) (S.card - 1) = g n S := by
  classical
  choose Ynext hYsub gnext hg using exists_constant_colors hGP J hJ
  -- the sets processed at step `n`: the subsets of `{x₀, …, x_n}` containing `x_n`
  let fam : Finset ℕ → ℕ → Finset (Finset ℕ) := fun Xs a =>
    (insert a Xs).powerset.filter (a ∈ ·)
  -- the state after `n` steps: `X_n = {x₀, …, x_{n−1}}` and the reservoir `Z_n`
  let st : ℕ → Finset ℕ × InfSet := fun n => Nat.rec (∅, InfSet.univ)
    (fun _ p => (insert (p.2.enum 0) p.1,
      Ynext (fam p.1 (p.2.enum 0)) (p.2.above (p.2.enum 0)))) n
  let x : ℕ → ℕ := fun n => (st n).2.enum 0
  let g : ℕ → Finset ℕ → P := fun n => gnext (fam (st n).1 (x n)) ((st n).2.above (x n))
  have hst_succ : ∀ n, st (n + 1) =
      (insert (x n) (st n).1, Ynext (fam (st n).1 (x n)) ((st n).2.above (x n))) := fun n => rfl
  have hZsub : ∀ n, (st (n + 1)).2.carrier ⊆ ((st n).2.above (x n)).carrier := fun n => by
    rw [hst_succ]
    exact hYsub _ _
  have hZanti : Antitone fun n => (st n).2.carrier :=
    antitone_nat_of_succ_le fun n => (hZsub n).trans (InfSet.above_subset _ _)
  have hxmem : ∀ n, x n ∈ (st n).2.carrier := fun n => InfSet.enum_mem _ 0
  have hxmono : StrictMono x := strictMono_nat_of_lt_succ fun n => ((hZsub n) (hxmem (n + 1))).2
  have hXs : ∀ n, (st n).1 = (Finset.range n).image x := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [hst_succ]
      simp only
      rw [ih, Finset.range_add_one, Finset.image_insert]
  refine ⟨x, g, hxmono, fun n S hS hxS T hT => ?_⟩
  refine hg _ _ S ?_ T ?_
  · simp only [fam, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun s hs => ?_, hxS⟩
    obtain ⟨k, hk, rfl⟩ := hS hs
    rw [hXs]
    rcases (Set.mem_Iic.1 hk).lt_or_eq with hk | rfl
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.2 hk))
    · exact Finset.mem_insert_self _ _
  · intro t ht
    obtain ⟨k, hk, rfl⟩ := hT ht
    have h : x k ∈ (st (n + 1)).2.carrier := hZanti (Nat.succ_le_of_lt hk) (hxmem k)
    rw [hst_succ] at h
    exact h

/-- Lemma 5.3 (canonicalization), from the inductive construction. -/
theorem lemma_5_3' (hGP : GalvinPrikry) [Finite P] (J : InfSet → ℕ → P) (hJ : BorelMap J) :
    ∃ X : InfSet, ∃ f : Finset ℕ → P, Canonicalizes J X f := by
  classical
  obtain ⟨x, g, hx, hg⟩ := canonical_sequence hGP J hJ
  refine ⟨⟨Set.range x, Set.infinite_range_of_injective hx.injective⟩,
    fun S => if h : ∃ n, x n ∈ S ∧ ∀ s ∈ S, s ≤ x n then g (Classical.choose h) S
      else J InfSet.univ 0, ?_⟩
  intro S hS hSX T hT
  obtain ⟨n, hn⟩ := hSX (S.max'_mem hS)
  have hmem : x n ∈ S := hn ▸ S.max'_mem hS
  have hle : ∀ s ∈ S, s ≤ x n := fun s hs => hn ▸ S.le_max' s hs
  have hex : ∃ n, x n ∈ S ∧ ∀ s ∈ S, s ≤ x n := ⟨n, hmem, hle⟩
  have hn' : Classical.choose hex = n := by
    obtain ⟨h1, h2⟩ := Classical.choose_spec hex
    exact hx.injective (le_antisymm (hle _ h1) (h2 _ hmem))
  simp only [dif_pos hex, hn']
  refine hg n S (fun s hs => ?_) hmem T (fun t ht => ?_)
  · obtain ⟨k, rfl⟩ := hSX hs
    exact ⟨k, hx.le_iff_le.1 (hle _ hs), rfl⟩
  · obtain ⟨⟨k, rfl⟩, hts⟩ := hT ht
    exact ⟨k, hx.lt_iff_lt.1 (hts _ hmem), rfl⟩

/-! ## Equation (12) -/

open Classical in
/-- `|L_{≤y}| = (index of y in L) + 1` for `y ∈ L`. -/
theorem prefixSet_card_of_mem {L : Set ℕ} {y : ℕ} (hy : y ∈ L) :
    (prefixSet L y).card = Nat.count (· ∈ L) y + 1 := by
  unfold prefixSet
  rw [← Nat.count_eq_card_filter_range, Nat.count_succ, if_pos hy]

open Classical in
/-- Moving `L` along the enumeration of `X` keeps indices:
`#{z ∈ π(L) : z < π(y)} = #{z ∈ L : z < y}`. -/
theorem count_image_enum (X : InfSet) (L : Set ℕ) (y : ℕ) :
    Nat.count (· ∈ X.enum '' L) (X.enum y) = Nat.count (· ∈ L) y := by
  have h := GenLimit.Support.NthDensity.count_image X.carrier L X.infinite (X.enum y)
  have hc : Nat.count (· ∈ X.carrier) (X.enum y) = y :=
    Nat.count_nth_of_infinite (p := (· ∈ X.carrier)) X.infinite y
  rw [hc] at h
  convert h using 1

/-- `π(L) = π(L_{≤y}) ∪ π(L_{>y})`, the split used in (12). -/
theorem unionFinset_prefix_tail (X : InfSet) {L : Set ℕ} (hL : (X.enum '' L).Infinite) (y : ℕ)
    (hT : (X.enum '' (L ∩ {z | y < z})).Infinite) :
    InfSet.unionFinset ((prefixSet L y).image X.enum) ⟨X.enum '' (L ∩ {z | y < z}), hT⟩ =
      ⟨X.enum '' L, hL⟩ := by
  apply InfSet.ext
  show ↑((prefixSet L y).image X.enum) ∪ X.enum '' (L ∩ {z | y < z}) = X.enum '' L
  ext z
  simp only [Set.mem_union, Finset.coe_image, Set.mem_image, Finset.mem_coe, prefixSet,
    Finset.mem_filter, Finset.mem_range, Set.mem_inter_iff, Set.mem_setOf_eq]
  constructor
  · rintro (⟨a, ⟨-, ha⟩, rfl⟩ | ⟨a, ⟨ha, -⟩, rfl⟩) <;> exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    by_cases hay : a < y + 1
    · exact Or.inl ⟨a, ⟨hay, ha⟩, rfl⟩
    · exact Or.inr ⟨a, ⟨ha, by omega⟩, rfl⟩

/-- Equation (12) (p. 21). -/
theorem canonical_prefix_eq' (J : InfSet → ℕ → P) (X : InfSet) (f : Finset ℕ → P)
    (hX : Canonicalizes J X f) (L : Set ℕ) (hL : L.Infinite) (y : ℕ) (hy : y ∈ L) :
    prefixScheme (fun S => f (S.image X.enum)) L y =
      borelScheme J (X.enum '' L) (X.enum y) := by
  classical
  have hπ := X.enum_strictMono
  have hLi : (X.enum '' L).Infinite := hL.image hπ.injective.injOn
  have hTi : (X.enum '' (L ∩ {z | y < z})).Infinite := by
    refine Set.Infinite.image hπ.injective.injOn ?_
    refine (hL.diff (Set.finite_Iic y)).mono fun z hz => ⟨hz.1, ?_⟩
    have h := hz.2
    simp only [Set.mem_Iic, not_le] at h
    exact h
  have hS : ((prefixSet L y).image X.enum).Nonempty :=
    ⟨X.enum y, Finset.mem_image_of_mem _ (by simp [prefixSet, hy])⟩
  have hSX : (↑((prefixSet L y).image X.enum) : Set ℕ) ⊆ X.carrier := by
    intro z hz
    simp only [Finset.coe_image, Set.mem_image] at hz
    obtain ⟨a, -, rfl⟩ := hz
    exact X.enum_mem a
  have hTX : (X.enum '' (L ∩ {z | y < z})) ⊆
      X.carrier ∩ {z | ∀ s ∈ (prefixSet L y).image X.enum, s < z} := by
    rintro _ ⟨a, ⟨-, hya⟩, rfl⟩
    refine ⟨X.enum_mem a, fun s hs => ?_⟩
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hs
    simp only [prefixSet, Finset.mem_filter, Finset.mem_range] at hb
    exact hπ (by simp only [Set.mem_setOf_eq] at hya; omega)
  have key := hX _ hS hSX ⟨_, hTi⟩ hTX
  rw [unionFinset_prefix_tail X hLi y hTi] at key
  have hcard : ((prefixSet L y).image X.enum).card - 1 = Nat.count (· ∈ L) y := by
    rw [Finset.card_image_of_injective _ hπ.injective, prefixSet_card_of_mem hy]
    simp
  show f ((prefixSet L y).image X.enum) = _
  unfold borelScheme
  rw [dif_pos hLi, count_image_enum, ← key, hcard]

end GenLimit.GloballyConsistentColoring
