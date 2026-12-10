import GenLimit.Support.InfiniteRamsey
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset

/-!
# Free sets of set mappings (Erdős–Hajnal)

P. Erdős and A. Hajnal, *On the structure of set-mappings*, Acta Math. Acad.
Sci. Hungar. 9 (1958), Theorem 10, in the countable form quoted by
Debmalya Panigrahi, Fan Wei and Ian Zhang (arXiv:2612.00881, proof of
Lemma 3.3): if `Φ` sends each
`a`-element set `A` to a set of at most `b` points disjoint from `A`, then an
infinite set has an infinite free subset `B`, i.e. `Φ A` misses `B` whenever
`A ⊆ B` has `a` elements.

The proof colours an `(a + 1)`-set `S` by the ranks `j` of those elements `x`
of `S` with `x ∈ Φ (S \ {x})` and applies the infinite Ramsey theorem. If a
rank `j` were in the colour of a homogeneous set, one `a`-set would have
`b + 1` points of `Φ` (all `b + 1` choices for the element of rank `j`), so the
colour is empty, and the homogeneous set is free.

The corollary `exists_infinite_closedOff` is the general form of Lemma 3.3 of
the same paper: finitely many functions of finite arity have a common
infinite set on which no function returns a new element of the set.

Paper-independent; first used for P48 (Debmalya Panigrahi, Fan Wei and Ian
Zhang), in Lemma 3.3, Theorem 3.2, Theorem 4.1 and Lemma B.6.
-/

namespace GenLimit.Support

universe u v

/-- The rank of `x` in a finite set of naturals (the number of smaller
elements) is strictly smaller than the rank of a larger point. -/
private theorem rank_lt_rank {S : Finset ℕ} {x y : ℕ} (hx : x ∈ S) (hxy : x < y) :
    (S.filter (· < x)).card < (S.filter (· < y)).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨x, Finset.mem_filter.mpr ⟨hx, hxy⟩, fun h => lt_irrefl x (Finset.mem_filter.mp h).2⟩
  · intro z hz
    rw [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, hz.2.trans hxy⟩

/-- Distinct elements of a finite set of naturals have distinct ranks. -/
private theorem eq_of_rank_eq {S : Finset ℕ} {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S)
    (h : (S.filter (· < x)).card = (S.filter (· < y)).card) : x = y := by
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · exact absurd h (rank_lt_rank hx hxy).ne
  · exact hxy
  · exact absurd h (rank_lt_rank hy hxy).ne'

/-- Free sets on `ℕ`, inside an infinite set `X`. -/
theorem exists_infinite_freeSet_nat (a b : ℕ) (Φ : Finset ℕ → Finset ℕ)
    (hdisj : ∀ A : Finset ℕ, A.card = a → Disjoint (Φ A) A)
    (hcard : ∀ A : Finset ℕ, A.card = a → (Φ A).card ≤ b) {X : Set ℕ} (hX : X.Infinite) :
    ∃ B ⊆ X, B.Infinite ∧
      ∀ A : Finset ℕ, A.card = a → ↑A ⊆ B → Disjoint (↑(Φ A) : Set ℕ) B := by
  classical
  -- colour an `(a + 1)`-set by the ranks of its elements that `Φ` sends to the rest
  let χ : Finset ℕ → Finset (Fin (a + 1)) := fun S =>
    Finset.univ.filter fun j => ∃ x ∈ S, (S.filter (· < x)).card = (j : ℕ) ∧ x ∈ Φ (S.erase x)
  obtain ⟨T, hTX, hT, P, hP⟩ := infiniteRamsey_nat (a + 1) χ hX
  have hTp : (setOf (· ∈ T)).Infinite := hT
  let e : ℕ → ℕ := Nat.nth (· ∈ T)
  have he : StrictMono e := Nat.nth_strictMono hTp
  have heT : ∀ i, e i ∈ T := Nat.nth_mem_of_infinite hTp
  -- no rank lies in the colour: otherwise some `a`-set has `b + 1` points of `Φ`
  have hPempty : ∀ j, j ∉ P := by
    intro j hj
    have hja : (j : ℕ) ≤ a := Nat.lt_succ_iff.mp j.2
    let D : Finset ℕ := Finset.range j ∪ Finset.Ico (j + b + 1) (a + b + 1)
    let A : Finset ℕ := D.image e
    have hDcard : D.card = a := by
      rw [Finset.card_union_of_disjoint]
      · simp only [Finset.card_range, Nat.card_Ico]
        omega
      · rw [Finset.disjoint_left]
        intro m hm1 hm2
        simp only [Finset.mem_range, Finset.mem_Ico] at hm1 hm2
        omega
    have hAcard : A.card = a := by
      rw [Finset.card_image_of_injective _ he.injective, hDcard]
    have hcand : ∀ i, (j : ℕ) ≤ i → i ≤ j + b → e i ∈ Φ A := by
      intro i hi1 hi2
      have hiD : i ∉ D := by
        simp only [D, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
        omega
      have hiA : e i ∉ A := by
        intro h
        obtain ⟨m, hm, hmi⟩ := Finset.mem_image.mp h
        rw [he.injective hmi] at hm
        exact hiD hm
      have hScard : (insert (e i) A).card = a + 1 := by
        rw [Finset.card_insert_of_notMem hiA, hAcard]
      have hST : ↑(insert (e i) A) ⊆ T := by
        intro y hy
        rw [Finset.coe_insert] at hy
        rcases hy with rfl | hy
        · exact heT i
        · obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
          exact heT m
      have hjS : j ∈ χ (insert (e i) A) := by
        rw [hP _ hScard hST]
        exact hj
      obtain ⟨x, hxS, hxrank, hxΦ⟩ := (Finset.mem_filter.mp hjS).2
      have hfilter : (insert (e i) A).filter (· < e i) = (Finset.range j).image e := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_image, Finset.mem_range,
          A, D, Finset.mem_union, Finset.mem_Ico]
        constructor
        · rintro ⟨rfl | ⟨m, hm, rfl⟩, hlt⟩
          · exact absurd hlt (lt_irrefl _)
          · have := he.lt_iff_lt.mp hlt
            exact ⟨m, by omega, rfl⟩
        · rintro ⟨m, hm, rfl⟩
          exact ⟨Or.inr ⟨m, Or.inl hm, rfl⟩, he (by omega)⟩
      have hrank_i : ((insert (e i) A).filter (· < e i)).card = j := by
        rw [hfilter, Finset.card_image_of_injective _ he.injective, Finset.card_range]
      have hx : x = e i :=
        eq_of_rank_eq hxS (Finset.mem_insert_self _ _) (by rw [hxrank, hrank_i])
      rw [hx, Finset.erase_insert hiA] at hxΦ
      exact hxΦ
    have hle : b + 1 ≤ (Φ A).card := by
      calc b + 1 = ((Finset.Icc (j : ℕ) (j + b)).image e).card := by
            rw [Finset.card_image_of_injective _ he.injective, Nat.card_Icc]
            omega
        _ ≤ (Φ A).card := Finset.card_le_card (by
            intro y hy
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
            rw [Finset.mem_Icc] at hi
            exact hcand i hi.1 hi.2)
    have := hcard A hAcard
    omega
  refine ⟨T, hTX, hT, fun A hA hAT => ?_⟩
  rw [Set.disjoint_left]
  intro x hxΦ hxT
  have hxA : x ∉ A := fun h => Finset.disjoint_left.mp (hdisj A hA) hxΦ h
  have hScard : (insert x A).card = a + 1 := by
    rw [Finset.card_insert_of_notMem hxA, hA]
  have hST : ↑(insert x A) ⊆ T := by
    intro y hy
    rw [Finset.coe_insert] at hy
    rcases hy with rfl | hy
    · exact hxT
    · exact hAT hy
  have hrank : ((insert x A).filter (· < x)).card < a + 1 := by
    calc ((insert x A).filter (· < x)).card ≤ ((insert x A).erase x).card :=
          Finset.card_le_card (by
            intro y hy
            rw [Finset.mem_filter] at hy
            exact Finset.mem_erase.mpr ⟨ne_of_lt hy.2, hy.1⟩)
      _ = a := by rw [Finset.erase_insert hxA, hA]
      _ < a + 1 := Nat.lt_succ_self a
  apply hPempty ⟨_, hrank⟩
  rw [← hP _ hScard hST]
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, Finset.mem_insert_self _ _, rfl, ?_⟩
  rw [Finset.erase_insert hxA]
  exact hxΦ

/-- Erdős–Hajnal free-set theorem (Erdős and Hajnal 1958, Theorem 10, countable case), inside
an infinite subset `X` of an arbitrary type. -/
theorem exists_infinite_freeSet {V : Type u} (a b : ℕ) (Φ : Finset V → Finset V)
    (hdisj : ∀ A : Finset V, A.card = a → Disjoint (Φ A) A)
    (hcard : ∀ A : Finset V, A.card = a → (Φ A).card ≤ b) {X : Set V} (hX : X.Infinite) :
    ∃ B ⊆ X, B.Infinite ∧
      ∀ A : Finset V, A.card = a → ↑A ⊆ B → Disjoint (↑(Φ A) : Set V) B := by
  classical
  let f : ℕ ↪ V := (hX.natEmbedding _).trans (Function.Embedding.subtype _)
  have hf : ∀ i, f i ∈ X := fun i => (hX.natEmbedding _ i).2
  let Φ' : Finset ℕ → Finset ℕ := fun A => (Φ (A.map f)).preimage f f.injective.injOn
  have hdisj' : ∀ A : Finset ℕ, A.card = a → Disjoint (Φ' A) A := by
    intro A hA
    rw [Finset.disjoint_left]
    intro i hi hiA
    rw [Finset.mem_preimage] at hi
    exact Finset.disjoint_left.mp (hdisj _ (by rw [Finset.card_map, hA])) hi
      (Finset.mem_map_of_mem f hiA)
  have hcard' : ∀ A : Finset ℕ, A.card = a → (Φ' A).card ≤ b := by
    intro A hA
    calc (Φ' A).card ≤ (Φ (A.map f)).card :=
          Finset.card_le_card_of_injOn f (fun i hi => Finset.mem_preimage.mp hi)
            f.injective.injOn
      _ ≤ b := hcard _ (by rw [Finset.card_map, hA])
  obtain ⟨B, -, hB, hfree⟩ := exists_infinite_freeSet_nat a b Φ' hdisj' hcard' Set.infinite_univ
  refine ⟨f '' B, ?_, hB.image f.injective.injOn, fun A hA hAB => ?_⟩
  · rintro _ ⟨i, -, rfl⟩
    exact hf i
  · have hAmap : (A.preimage f f.injective.injOn).map f = A := by
      ext u
      simp only [Finset.mem_map, Finset.mem_preimage]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact hi
      · intro hu
        obtain ⟨i, -, rfl⟩ := hAB hu
        exact ⟨i, hu, rfl⟩
    have h1 : (A.preimage f f.injective.injOn).card = a := by
      rw [← Finset.card_map f, hAmap, hA]
    have h2 : ↑(A.preimage f f.injective.injOn) ⊆ B := by
      intro i hi
      rw [Finset.coe_preimage] at hi
      obtain ⟨j, hj, hji⟩ := hAB hi
      rw [← f.injective hji]
      exact hj
    rw [Set.disjoint_left]
    rintro v hvΦ ⟨i, hiB, rfl⟩
    have h3 : i ∈ Φ' (A.preimage f f.injective.injOn) := by
      rw [Finset.mem_preimage, hAmap]
      exact hvΦ
    exact Set.disjoint_left.mp (hfree _ h1 h2) h3 hiB

/-- One function of arity `q`: some infinite `Y ⊆ X` on which `g` never
returns an element of `Y` other than one of its inputs. -/
theorem exists_infinite_closedOff_one {V : Type u} (q : ℕ) (g : (Fin q → V) → V) {X : Set V}
    (hX : X.Infinite) :
    ∃ Y ⊆ X, Y.Infinite ∧ ∀ y : Fin q → V, Function.Injective y → (∀ j, y j ∈ Y) →
      g y ∉ Y \ Set.range y := by
  classical
  let Φ : Finset V → Finset V := fun S =>
    (Finset.univ.image fun y : Fin q → S => g fun j => (y j : V)) \ S
  have hdisj : ∀ A : Finset V, A.card = q → Disjoint (Φ A) A := fun A _ => Finset.sdiff_disjoint
  have hcard : ∀ A : Finset V, A.card = q → (Φ A).card ≤ q ^ q := by
    intro A hA
    calc (Φ A).card ≤ (Finset.univ.image fun y : Fin q → A => g fun j => (y j : V)).card :=
          Finset.card_le_card Finset.sdiff_subset
      _ ≤ (Finset.univ : Finset (Fin q → A)).card := Finset.card_image_le
      _ = q ^ q := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, hA, Fintype.card_fin]
  obtain ⟨Y, hYX, hY, hfree⟩ := exists_infinite_freeSet q (q ^ q) Φ hdisj hcard hX
  refine ⟨Y, hYX, hY, fun y hy hyY hgy => ?_⟩
  obtain ⟨hgyY, hgyr⟩ := hgy
  have hA : (Finset.univ.image y).card = q := by
    rw [Finset.card_image_of_injective _ hy, Finset.card_univ, Fintype.card_fin]
  have hAY : ↑(Finset.univ.image y) ⊆ Y := by
    intro v hv
    rw [Finset.coe_image] at hv
    obtain ⟨j, -, rfl⟩ := hv
    exact hyY j
  have hgA : g y ∈ Φ (Finset.univ.image y) := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr
      ⟨fun j => ⟨y j, Finset.mem_image_of_mem y (Finset.mem_univ j)⟩, Finset.mem_univ _, rfl⟩, ?_⟩
    intro h
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp h
    exact hgyr ⟨j, hj⟩
  exact Set.disjoint_left.mp (hfree _ hA hAY) hgA hgyY

/-- Lemma 3.3 of Panigrahi, Wei and Zhang, general form: finitely many functions
`g i` of arities `r i` have a common infinite `Y ⊆ X` such that on every
injective tuple from `Y`, each `g i` returns one of its inputs or a point
outside `Y`. -/
theorem exists_infinite_closedOff {V : Type u} {ι : Type v} [Finite ι] (r : ι → ℕ)
    (g : (i : ι) → (Fin (r i) → V) → V) {X : Set V} (hX : X.Infinite) :
    ∃ Y ⊆ X, Y.Infinite ∧ ∀ i (y : Fin (r i) → V), Function.Injective y → (∀ j, y j ∈ Y) →
      g i y ∉ Y \ Set.range y := by
  classical
  haveI := Fintype.ofFinite ι
  let P : ι → Set V → Prop := fun i Y => ∀ y : Fin (r i) → V, Function.Injective y →
    (∀ j, y j ∈ Y) → g i y ∉ Y \ Set.range y
  have hmono : ∀ i {Y Y' : Set V}, Y' ⊆ Y → P i Y → P i Y' := by
    intro i Y Y' hsub hP y hy hyY' hg
    exact hP y hy (fun j => hsub (hyY' j)) ⟨hsub hg.1, hg.2⟩
  have key : ∀ s : Finset ι, ∃ Y ⊆ X, Y.Infinite ∧ ∀ i ∈ s, P i Y := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨X, subset_rfl, hX, fun i hi => absurd hi (Finset.notMem_empty i)⟩
    | insert i s _ ih =>
      obtain ⟨Y, hYX, hY, hYP⟩ := ih
      obtain ⟨Y', hY'Y, hY', hY'P⟩ := exists_infinite_closedOff_one (r i) (g i) hY
      refine ⟨Y', hY'Y.trans hYX, hY', fun i' hi' => ?_⟩
      rcases Finset.mem_insert.mp hi' with rfl | hi'
      · exact hY'P
      · exact hmono i' hY'Y (hYP i' hi')
  obtain ⟨Y, hYX, hY, hYP⟩ := key Finset.univ
  exact ⟨Y, hYX, hY, fun i => hYP i (Finset.mem_univ i)⟩

end GenLimit.Support
