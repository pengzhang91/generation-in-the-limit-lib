import GenLimit.Paper48_BeyondAdversarialGeneration.Examples
import GenLimit.Support.InfiniteRamsey
import GenLimit.Support.FreeSets
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Order.Interval.Set.Infinite

/-!
# Beyond adversarial generation: Lemma B.6 without the canonical Ramsey theorem

Fix a generator and let `g` be its map at time `r = k - 1`. The language is
`L = Q ∪ Y`, with a seed `Q ⊆ [1, N]` carrying the sum configuration and a
tail `Y ⊆ (N, ∞)`.

* **Templates.** A template `c : Fin r → Option (Fin (N + 1))` fixes some
  positions to constants of `[0, N]`; `fill c y` puts the tuple `y` in the
  other positions (the remaining coordinates of `y` are dummies).
* **Homogeneity (replaces Lemma B.9).** Colour each `r`-set `A` of `(N, ∞)` by
  the value, truncated to "in `[0, N]` or not", of `g` on every template filled
  with every rearrangement of `A`. This is finitely many colours, so the infinite
  Ramsey theorem gives one infinite `M` on which, for each template, a value of
  `g` in `[0, N]` is one of at most `r ^ r` fixed values.
* **The tail (replaces Lemma B.11).** Lemma 3.3 (`Support.exists_infinite_closedOff`)
  applied to all template maps gives an infinite `Y ⊆ M` on which `g` never
  returns a new point of `Y`.
* **The seed (Lemma B.10).** By counting, some sum configuration
  `q₀, …, q_r, q₀ + ⋯ + q_r` in `[1, N]` contains no fixed value of a template
  whose constants lie in it, apart from those constants (`seed_exists`). A bad
  configuration is determined by the template's shape, the fixed value's
  index, and `r` of its `r + 2` entries, so there are `O(N ^ r)` bad
  configurations among `Ω(N ^ (r + 1))`.
-/

namespace GenLimit.BeyondAdversarialGeneration.Proofs

open GenLimit.BeyondAdversarialGeneration Finset

/-! ## The seed configuration (Lemma B.10) -/

/-- The sum configuration of an injective `a`: `a i + 1` for `i ≤ r`, then
their sum. -/
def seedVec {r m : ℕ} (a : Fin (r + 1) ↪ Fin m) : Fin (r + 1 + 1) → ℕ :=
  Fin.snoc (α := fun _ => ℕ) (fun i => (a i : ℕ) + 1) (∑ i, ((a i : ℕ) + 1))

theorem seedVec_castSucc {r m : ℕ} (a : Fin (r + 1) ↪ Fin m) (i : Fin (r + 1)) :
    seedVec a i.castSucc = (a i : ℕ) + 1 := by
  simp [seedVec]

theorem seedVec_last {r m : ℕ} (a : Fin (r + 1) ↪ Fin m) :
    seedVec a (Fin.last _) = ∑ i, ((a i : ℕ) + 1) := by
  simp [seedVec]

theorem seedVec_sum {r m : ℕ} (a : Fin (r + 1) ↪ Fin m) :
    ∑ i : Fin (r + 1), seedVec a i.castSucc = seedVec a (Fin.last _) := by
  simp only [seedVec_castSucc, seedVec_last]

theorem seedVec_bounds {r m : ℕ} (a : Fin (r + 1) ↪ Fin m) (i : Fin (r + 1 + 1)) :
    1 ≤ seedVec a i ∧ seedVec a i ≤ (r + 1) * m := by
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [seedVec_last]
    refine ⟨?_, ?_⟩
    · calc 1 ≤ (a 0 : ℕ) + 1 := Nat.le_add_left 1 _
        _ ≤ ∑ i, ((a i : ℕ) + 1) :=
          Finset.single_le_sum (f := fun i => (a i : ℕ) + 1) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ 0)
    · calc ∑ i, ((a i : ℕ) + 1) ≤ ∑ _i : Fin (r + 1), m :=
            Finset.sum_le_sum fun i _ => (a i).isLt
        _ = (r + 1) * m := by simp
  · rw [seedVec_castSucc]
    have h1 : (a i : ℕ) + 1 ≤ m := (a i).isLt
    refine ⟨Nat.le_add_left 1 _, h1.trans ?_⟩
    exact Nat.le_mul_of_pos_left m (Nat.succ_pos r)

theorem seedVec_injective {r m : ℕ} (hr : 1 ≤ r) (a : Fin (r + 1) ↪ Fin m) :
    Function.Injective (seedVec a) := by
  classical
  have hlt : ∀ j, (a j : ℕ) + 1 < seedVec a (Fin.last _) := by
    intro j
    rw [seedVec_last, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hcard : (Finset.univ.erase j).card = r := by simp
    have : r ≤ ∑ x ∈ Finset.univ.erase j, ((a x : ℕ) + 1) := by
      calc r = ∑ _x ∈ Finset.univ.erase j, 1 := by simp [hcard]
        _ ≤ ∑ x ∈ Finset.univ.erase j, ((a x : ℕ) + 1) :=
          Finset.sum_le_sum fun _ _ => Nat.le_add_left 1 _
    omega
  intro i j h
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => rfl
    | cast j =>
      have := hlt j
      rw [h, seedVec_castSucc] at this
      omega
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      have := hlt i
      rw [← h, seedVec_castSucc] at this
      omega
    | cast j =>
      rw [seedVec_castSucc, seedVec_castSucc] at h
      have : a i = a j := Fin.ext (by omega)
      rw [a.injective this]

/-- Two sum configurations that agree off one entry agree everywhere. -/
theorem eq_of_sum_of_eqOn_succAbove {r : ℕ} {q q' : Fin (r + 1 + 1) → ℕ}
    (hq : ∑ i : Fin (r + 1), q i.castSucc = q (Fin.last _))
    (hq' : ∑ i : Fin (r + 1), q' i.castSucc = q' (Fin.last _)) (ρ : Fin (r + 1 + 1))
    (h : ∀ i, q (ρ.succAbove i) = q' (ρ.succAbove i)) : q = q' := by
  classical
  have hne : ∀ t, t ≠ ρ → q t = q' t := by
    intro t ht
    obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq ht
    exact h z
  funext t
  by_cases ht : t = ρ
  swap
  · exact hne t ht
  subst ht
  induction t using Fin.lastCases with
  | last =>
    rw [← hq, ← hq']
    exact Finset.sum_congr rfl fun i _ => hne _ (Fin.castSucc_ne_last i)
  | cast i₀ =>
    have hl : q (Fin.last _) = q' (Fin.last _) := hne _ (Fin.castSucc_ne_last i₀).symm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hq hq'
    have hs : ∑ x ∈ Finset.univ.erase i₀, q x.castSucc = ∑ x ∈ Finset.univ.erase i₀, q' x.castSucc :=
      Finset.sum_congr rfl fun x hx => hne _ fun hx' =>
        (Finset.mem_erase.mp hx).1 (Fin.castSucc_injective _ hx')
    omega

theorem seedVec_proj_injective {r m : ℕ} (ρ : Fin (r + 1 + 1)) :
    Function.Injective fun (a : Fin (r + 1) ↪ Fin m) (i : Fin (r + 1)) => seedVec a (ρ.succAbove i) := by
  intro a b h
  have hab := eq_of_sum_of_eqOn_succAbove (seedVec_sum a) (seedVec_sum b) ρ fun i => congrFun h i
  ext i
  have := congrFun hab i.castSucc
  rw [seedVec_castSucc, seedVec_castSucc] at this
  omega

/-- A configuration is bad for `W` when some template whose constants lie in it
has a value `W c j` in it other than one of its constants. -/
def SeedBad {r : ℕ} {J : Type*} (W : (Fin r → Option ℕ) → J → ℕ) (q : Fin (r + 1 + 1) → ℕ) :
    Prop :=
  ∃ c : Fin r → Option ℕ, (∀ p v, c p = some v → v ∈ Set.range q) ∧
    ∃ j, W c j ∈ Set.range q ∧ ∀ p, c p ≠ some (W c j)

/-- The data describing a bad configuration up to one missing entry: the
template's shape (which of the `r` known entries each constant is), the index
`j`, the position of the bad value, and the `r` known entries. -/
abbrev SeedData (r : ℕ) (J : Type*) (N : ℕ) :=
  (Fin r → Option (Fin r)) × J × Fin (r + 1) × (Fin r → Fin (N + 1))

/-- Rebuild `r + 1` entries of a configuration from its data. -/
def seedDecode {r N : ℕ} {J : Type*} (W : (Fin r → Option ℕ) → J → ℕ) (d : SeedData r J N) :
    Fin (r + 1) → ℕ :=
  Fin.insertNth (α := fun _ => ℕ) d.2.2.1 (W (fun p => (d.1 p).map fun i => (d.2.2.2 i : ℕ)) d.2.1)
    fun i => (d.2.2.2 i : ℕ)

/-- A bad configuration, with one entry removed, is a decoded datum. -/
theorem exists_decode_of_bad {r N : ℕ} {J : Type*} (W : (Fin r → Option ℕ) → J → ℕ)
    {q : Fin (r + 1 + 1) → ℕ} (hq : Function.Injective q) (hN : ∀ i, q i ≤ N)
    (hbad : SeedBad W q) :
    ∃ ρ : Fin (r + 1 + 1), ∃ d : SeedData r J N, seedDecode W d = fun i => q (ρ.succAbove i) := by
  classical
  obtain ⟨c, hc, j, ⟨ν₀, hν₀⟩, hnot⟩ := hbad
  set S : Finset (Fin (r + 1 + 1)) := Finset.univ.filter fun t => ∃ p, c p = some (q t) with hS
  have hScard : S.card ≤ r := by
    calc S.card ≤ (Finset.univ.image c).card := by
          refine Finset.card_le_card_of_injOn (fun t => some (q t)) ?_ ?_
          · intro t ht
            obtain ⟨p, hp⟩ := (Finset.mem_filter.mp ht).2
            exact Finset.mem_image.mpr ⟨p, Finset.mem_univ _, hp⟩
          · intro t _ t' _ htt'
            exact hq (Option.some_injective _ htt')
      _ ≤ Finset.univ.card := Finset.card_image_le
      _ = r := by simp
  have hRcard : (insert ν₀ S).card < (Finset.univ : Finset (Fin (r + 1 + 1))).card := by
    calc (insert ν₀ S).card ≤ S.card + 1 := Finset.card_insert_le _ _
      _ < r + 1 + 1 := by omega
      _ = _ := by simp
  obtain ⟨ρ, -, hρ⟩ := Finset.exists_mem_notMem_of_card_lt_card hRcard
  rw [Finset.mem_insert, not_or] at hρ
  obtain ⟨hρν, hρS⟩ := hρ
  obtain ⟨ν', hν'⟩ := Fin.exists_succAbove_eq (Ne.symm hρν)
  let w : Fin r → Fin (N + 1) := fun i =>
    ⟨q (ρ.succAbove (ν'.succAbove i)), Nat.lt_succ_of_le (hN _)⟩
  have hshape : ∀ p, ∃ s : Option (Fin r), c p = s.map fun i => (w i : ℕ) := by
    intro p
    rcases hcp : c p with _ | u
    · exact ⟨none, rfl⟩
    · obtain ⟨t, rfl⟩ := hc p u hcp
      have htρ : t ≠ ρ := by
        rintro rfl
        exact hρS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hcp⟩)
      obtain ⟨t₁, rfl⟩ := Fin.exists_succAbove_eq htρ
      have ht₁ : t₁ ≠ ν' := by
        rintro rfl
        exact hnot p (by rw [hcp, hν', hν₀])
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq ht₁
      exact ⟨some i, rfl⟩
  choose shape hshape using hshape
  refine ⟨ρ, (shape, j, ν', w), ?_⟩
  have hc' : (fun p => (shape p).map fun i => (w i : ℕ)) = c := funext fun p => (hshape p).symm
  show Fin.insertNth (α := fun _ => ℕ) ν' (W (fun p => (shape p).map fun i => (w i : ℕ)) j)
    (fun i => (w i : ℕ)) = _
  rw [hc', Fin.insertNth_eq_iff]
  refine ⟨?_, ?_⟩
  · show W c j = q (ρ.succAbove ν')
    rw [hν', hν₀]
  · funext i
    rfl

theorem card_bad_le {r m : ℕ} (hr : 1 ≤ r) {J : Type*} [Fintype J]
    (W : (Fin r → Option ℕ) → J → ℕ)
    (S : Finset (Fin (r + 1) ↪ Fin m)) (hS : ∀ a ∈ S, SeedBad W (seedVec a)) :
    S.card ≤ (r + 1 + 1) * Fintype.card (SeedData r J ((r + 1) * m)) := by
  classical
  set N := (r + 1) * m
  have hsub : S ⊆ Finset.univ.biUnion fun ρ : Fin (r + 1 + 1) =>
      Finset.univ.filter fun a : Fin (r + 1) ↪ Fin m =>
        (fun i => seedVec a (ρ.succAbove i)) ∈ Finset.univ.image (seedDecode (N := N) W) := by
    intro a ha
    obtain ⟨ρ, d, hd⟩ := exists_decode_of_bad (N := N) W (seedVec_injective hr a)
      (fun i => (seedVec_bounds a i).2) (hS a ha)
    rw [Finset.mem_biUnion]
    exact ⟨ρ, Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨d, Finset.mem_univ _, hd⟩⟩⟩
  calc S.card ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ ρ : Fin (r + 1 + 1), (Finset.univ.filter fun a : Fin (r + 1) ↪ Fin m =>
        (fun i => seedVec a (ρ.succAbove i)) ∈ Finset.univ.image (seedDecode (N := N) W)).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ _ρ : Fin (r + 1 + 1), Fintype.card (SeedData r J N) := by
          refine Finset.sum_le_sum fun ρ _ => ?_
          calc _ ≤ (Finset.univ.image (seedDecode (N := N) W)).card :=
                Finset.card_le_card_of_injOn (fun a i => seedVec a (ρ.succAbove i))
                  (fun a ha => (Finset.mem_filter.mp ha).2)
                  (seedVec_proj_injective ρ).injOn
            _ ≤ Finset.univ.card := Finset.card_image_le
            _ = _ := Finset.card_univ
    _ = _ := by simp

theorem card_seedData (r N : ℕ) (J : Type*) [Fintype J] :
    Fintype.card (SeedData r J N) = (r + 1) ^ r * (Fintype.card J * ((r + 1) * (N + 1) ^ r)) := by
  simp [SeedData]

theorem exists_large_m (r D : ℕ) : ∃ m, D * ((r + 1) * m + 1) ^ r < (m - r) ^ (r + 1) := by
  set E := D * (r + 2) ^ r
  generalize hK : 2 ^ (r + 1) * E = K
  refine ⟨2 * r + K + 1, ?_⟩
  generalize hm : 2 * r + K + 1 = m
  have hm1 : 1 ≤ m := by omega
  have h1 : D * ((r + 1) * m + 1) ^ r ≤ E * m ^ r := by
    have : (r + 1) * m + 1 ≤ (r + 2) * m := by nlinarith
    calc D * ((r + 1) * m + 1) ^ r ≤ D * ((r + 2) * m) ^ r :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left this r)
      _ = E * m ^ r := by rw [mul_pow, ← mul_assoc]
  have h2 : m ^ (r + 1) ≤ 2 ^ (r + 1) * (m - r) ^ (r + 1) := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by omega) _
  have h3 : K * m ^ r < m ^ (r + 1) := by
    have hpos : 0 < m ^ r := pow_pos hm1 r
    calc K * m ^ r < m * m ^ r := Nat.mul_lt_mul_of_pos_right (by omega) hpos
      _ = m ^ (r + 1) := by ring
  have h4 : 2 ^ (r + 1) * (E * m ^ r) < 2 ^ (r + 1) * (m - r) ^ (r + 1) := by
    calc 2 ^ (r + 1) * (E * m ^ r) = K * m ^ r := by rw [← hK]; ring
      _ < m ^ (r + 1) := h3
      _ ≤ _ := h2
  exact lt_of_le_of_lt h1 (Nat.lt_of_mul_lt_mul_left h4)

/-- Lemma B.10, abstract form: for any `|J|` fixed values per template, some
sum configuration in `[1, N]` is good. -/
theorem seed_exists {r : ℕ} (hr : 1 ≤ r) (J : Type*) [Fintype J] :
    ∃ N, ∀ W : (Fin r → Option ℕ) → J → ℕ, ∃ q : Fin (r + 1 + 1) → ℕ, Function.Injective q ∧
      (∀ i, 1 ≤ q i ∧ q i ≤ N) ∧ ∑ i : Fin (r + 1), q i.castSucc = q (Fin.last _) ∧
      ¬ SeedBad W q := by
  classical
  obtain ⟨m, hm⟩ := exists_large_m r ((r + 1 + 1) * ((r + 1) ^ r * (Fintype.card J * (r + 1))))
  refine ⟨(r + 1) * m, fun W => ?_⟩
  by_contra hcon
  have hall : ∀ a : Fin (r + 1) ↪ Fin m, SeedBad W (seedVec a) := by
    intro a
    by_contra hgood
    exact hcon ⟨seedVec a, seedVec_injective hr a, seedVec_bounds a, seedVec_sum a, hgood⟩
  have h1 := card_bad_le hr W Finset.univ fun a _ => hall a
  rw [Finset.card_univ, Fintype.card_embedding_eq, card_seedData] at h1
  simp only [Fintype.card_fin] at h1
  have h2 := Nat.pow_sub_le_descFactorial m (r + 1)
  have h3 : m + 1 - (r + 1) = m - r := by omega
  rw [h3] at h2
  have h4 : (r + 1 + 1) * ((r + 1) ^ r * (Fintype.card J * ((r + 1) * ((r + 1) * m + 1) ^ r))) =
      (r + 1 + 1) * ((r + 1) ^ r * (Fintype.card J * (r + 1))) * ((r + 1) * m + 1) ^ r := by ring
  rw [h4] at h1
  exact absurd (h2.trans h1) (not_le.mpr hm)

/-! ## Templates, homogeneity and the tail -/

/-- Fill the free positions of a template with a tuple. -/
def fillTemplate {r N : ℕ} (c : Fin r → Option (Fin (N + 1))) (y : Fin r → ℕ) : Fin r → ℕ :=
  fun i => (c i).elim (y i) fun v => (v : ℕ)

/-- A value in `[0, N]`, or `none`. -/
def truncVal (N v : ℕ) : Option (Fin (N + 1)) :=
  if h : v < N + 1 then some ⟨v, h⟩ else none

/-- The increasing listing of an `r`-set (junk otherwise). -/
noncomputable def sortTuple (r : ℕ) (A : Finset ℕ) (i : Fin r) : ℕ :=
  if h : A.card = r then A.orderEmbOfFin h i else 0

/-- Every rearrangement of an injective tuple's increasing listing. -/
theorem exists_sortTuple_comp {r : ℕ} (y : Fin r → ℕ) (hy : Function.Injective y) :
    ∃ σ : Fin r → Fin r, ∀ i, sortTuple r (univ.image y) (σ i) = y i := by
  have hA : (univ.image y).card = r := by
    rw [Finset.card_image_of_injective _ hy, Finset.card_univ, Fintype.card_fin]
  refine ⟨fun i => ((univ.image y).orderIsoOfFin hA).symm
    ⟨y i, Finset.mem_image_of_mem y (Finset.mem_univ i)⟩, fun i => ?_⟩
  rw [sortTuple, dif_pos hA, ← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]

/-- Homogeneity (in place of Lemma B.9): one infinite `M ⊆ (N, ∞)` on which,
for every template, the truncated value of `g` is one of `r ^ r` fixed values. -/
theorem exists_homogeneous {r : ℕ} (g : (Fin r → ℕ) → ℕ) (N : ℕ) :
    ∃ M ⊆ {n | N < n}, M.Infinite ∧
      ∃ κ : (Fin r → Option (Fin (N + 1))) → (Fin r → Fin r) → Option (Fin (N + 1)),
        ∀ c (y : Fin r → ℕ), Function.Injective y → (∀ i, y i ∈ M) →
          ∃ σ, truncVal N (g (fillTemplate c y)) = κ c σ := by
  classical
  let χ : Finset ℕ → (Fin r → Option (Fin (N + 1))) → (Fin r → Fin r) → Option (Fin (N + 1)) :=
    fun A c σ => truncVal N (g (fillTemplate c fun i => sortTuple r A (σ i)))
  obtain ⟨M, hMX, hM, κ, hκ⟩ := Support.infiniteRamsey r χ (Set.Ioi_infinite N)
  refine ⟨M, hMX, hM, κ, fun c y hy hyM => ?_⟩
  obtain ⟨σ, hσ⟩ := exists_sortTuple_comp y hy
  refine ⟨σ, ?_⟩
  have hA : (univ.image y).card = r := by
    rw [Finset.card_image_of_injective _ hy, Finset.card_univ, Fintype.card_fin]
  have hAM : ↑(univ.image y) ⊆ M := by
    intro v hv
    rw [Finset.coe_image] at hv
    obtain ⟨i, -, rfl⟩ := hv
    exact hyM i
  rw [← hκ _ hA hAM]
  show truncVal N (g (fillTemplate c y)) =
    truncVal N (g (fillTemplate c fun i => sortTuple r (univ.image y) (σ i)))
  simp only [hσ]

/-- The tail (Lemma 3.3 on all templates). -/
theorem exists_free_tail {r : ℕ} (g : (Fin r → ℕ) → ℕ) (N : ℕ) {M : Set ℕ} (hM : M.Infinite) :
    ∃ Y ⊆ M, Y.Infinite ∧ ∀ (c : Fin r → Option (Fin (N + 1))) (y : Fin r → ℕ),
      Function.Injective y → (∀ i, y i ∈ Y) → g (fillTemplate c y) ∉ Y \ Set.range y := by
  classical
  obtain ⟨Y, hYM, hY, hfree⟩ := Support.exists_infinite_closedOff
    (ι := Fin r → Option (Fin (N + 1))) (fun _ => r) (fun c y => g (fillTemplate c y)) hM
  exact ⟨Y, hYM, hY, fun c y hy hyY => hfree c y hy hyY⟩

/-- Fill the positions outside `P` with fresh points of `Y` avoiding `F`. -/
theorem exists_dummy_fill {r : ℕ} {Y : Set ℕ} (hY : Y.Infinite) (x : Fin r → ℕ)
    (hx : Function.Injective x) (F : Finset ℕ) (P : Fin r → Prop) [DecidablePred P]
    (hP : ∀ i, P i → x i ∈ Y) :
    ∃ y : Fin r → ℕ, Function.Injective y ∧ (∀ i, y i ∈ Y) ∧ (∀ i, P i → y i = x i) ∧
      ∀ i, ¬ P i → y i ∉ F ∧ y i ∉ Set.range x := by
  have hZ : (Y \ (↑F ∪ Set.range x)).Infinite :=
    hY.diff (F.finite_toSet.union (Set.finite_range x))
  let e := hZ.natEmbedding _
  have he : ∀ n, (e n : ℕ) ∈ Y ∧ (e n : ℕ) ∉ F ∧ (e n : ℕ) ∉ Set.range x := by
    intro n
    have h := (e n).2
    simp only [Set.mem_diff, Set.mem_union, Finset.mem_coe, not_or] at h
    exact ⟨h.1, h.2.1, h.2.2⟩
  refine ⟨fun i => if P i then x i else (e (i : ℕ) : ℕ), ?_, ?_, ?_, ?_⟩
  · intro i j hij
    by_cases hi : P i <;> by_cases hj : P j <;> simp only [hi, hj, if_true, if_false] at hij
    · exact hx hij
    · exact ((he j).2.2 ⟨i, hij⟩).elim
    · exact ((he i).2.2 ⟨j, hij.symm⟩).elim
    · exact Fin.ext (e.injective (Subtype.ext hij))
  · intro i
    by_cases hi : P i
    · simp only [hi, if_true]
      exact hP i hi
    · simp only [hi, if_false]
      exact (he i).1
  · intro i hi
    simp only [hi, if_true]
  · intro i hi
    simp only [hi, if_false]
    exact (he i).2

/-- The anti-closed language of Lemma B.6 for the time-`r` map `g`. -/
theorem exists_antiClosed {r : ℕ} (hr : 1 ≤ r) (g : (Fin r → ℕ) → ℕ) :
    ∃ L : Set ℕ, L.Infinite ∧ 0 ∉ L ∧
      (∃ q : Fin (r + 1 + 1) → ℕ, Function.Injective q ∧ (∀ i, q i ∈ L) ∧
        ∑ i : Fin (r + 1), q i.castSucc = q (Fin.last _)) ∧
      ∀ x : Fin r → ℕ, Function.Injective x → (∀ i, x i ∈ L) → g x ∉ L \ Set.range x := by
  classical
  obtain ⟨N, hN⟩ := seed_exists hr (Fin r → Fin r)
  obtain ⟨M, hMX, hM, κ, hκ⟩ := exists_homogeneous g N
  let cut : (Fin r → Option ℕ) → Fin r → Option (Fin (N + 1)) := fun c i => (c i).bind (truncVal N)
  let W : (Fin r → Option ℕ) → (Fin r → Fin r) → ℕ := fun c σ =>
    ((κ (cut c) σ).map Fin.val).getD 0
  obtain ⟨q, hqinj, hqb, hqsum, hqgood⟩ := hN W
  obtain ⟨Y, hYM, hY, hYfree⟩ := exists_free_tail g N hM
  have hYN : ∀ v ∈ Y, N < v := fun v hv => hMX (hYM hv)
  have hqN : ∀ v ∈ Set.range q, v ≤ N := by
    rintro _ ⟨i, rfl⟩
    exact (hqb i).2
  refine ⟨Set.range q ∪ Y, hY.mono Set.subset_union_right, ?_,
    ⟨q, hqinj, fun i => Or.inl ⟨i, rfl⟩, hqsum⟩, ?_⟩
  · rintro (⟨i, hi⟩ | h0)
    · have := (hqb i).1
      omega
    · have := hYN 0 h0
      omega
  · intro x hx hxL hgxL
    obtain ⟨hgL, hgx⟩ := hgxL
    have hxq : ∀ i, x i ≤ N → x i ∈ Set.range q := by
      intro i hi
      rcases hxL i with h | h
      · exact h
      · exact absurd (hYN _ h) (not_lt.mpr hi)
    let c' : Fin r → Option ℕ := fun i => if x i ≤ N then some (x i) else none
    obtain ⟨y, hyinj, hyY, hyeq, hydum⟩ := exists_dummy_fill hY x hx {g x} (fun i => N < x i)
      (fun i hi => by
        rcases hxL i with h | h
        · exact absurd (hqN _ h) (not_le.mpr hi)
        · exact h)
    have hfill : fillTemplate (cut c') y = x := by
      funext i
      by_cases hi : x i ≤ N
      · simp [fillTemplate, cut, c', hi, truncVal, Nat.lt_succ_of_le hi]
      · simp [fillTemplate, cut, c', hi, hyeq i (not_le.mp hi)]
    rcases hgL with hgq | hgY
    · obtain ⟨σ, hσ⟩ := hκ (cut c') y hyinj fun i => hYM (hyY i)
      rw [hfill] at hσ
      have hgN : g x ≤ N := hqN _ hgq
      have hW : W c' σ = g x := by
        simp only [W]
        rw [← hσ]
        simp [truncVal, Nat.lt_succ_of_le hgN]
      have hconst : ∀ p v, c' p = some v → v ∈ Set.range q := by
        intro p v hp
        simp only [c'] at hp
        split_ifs at hp with h
        cases hp
        exact hxq p h
      refine hqgood ⟨c', hconst, σ, by rw [hW]; exact hgq, fun p hp => hgx ⟨p, ?_⟩⟩
      rw [hW] at hp
      simp only [c'] at hp
      split_ifs at hp
      exact Option.some_injective _ hp
    · have hfree := hYfree (cut c') y hyinj hyY
      rw [hfill] at hfree
      refine hfree ⟨hgY, ?_⟩
      rintro ⟨i, hi⟩
      by_cases hPi : N < x i
      · exact hgx ⟨i, by rw [← hyeq i hPi]; exact hi⟩
      · exact (hydum i hPi).1 (by rw [hi]; exact Finset.mem_singleton_self _)

/-- Lemma B.6, proved without the canonical Ramsey theorem. -/
theorem lemma_B_6_core (k : ℕ) (hk : 2 ≤ k) :
    ¬ ActivelyKGeneratable .R (k - 1) (sumClass k) := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  have hr : 1 ≤ r := by omega
  rintro ⟨G, hG⟩
  obtain ⟨L, hLinf, hL0, ⟨q, hqinj, hqL, hqsum⟩, hanti⟩ := exists_antiClosed hr (G r)
  have hLC : L ∈ sumClass (r + 1) := ⟨hLinf, hL0, q, hqinj, hqL, hqsum⟩
  obtain ⟨x, ⟨hxinj, hxL⟩, hcorr⟩ := hG L hLC
  obtain ⟨hmem, hfresh⟩ := hcorr r (by omega)
  have hxL' : ∀ i : Fin r, x i ∈ L := fun i => by
    rw [← hxL]
    exact ⟨i, rfl⟩
  refine hanti (fun i => x i) (hxinj.comp Fin.val_injective) hxL' ⟨hmem, ?_⟩
  rintro ⟨i, hi⟩
  apply hfresh
  rw [Generic.mem_sample_iff]
  exact ⟨i, i.isLt, hi⟩

end GenLimit.BeyondAdversarialGeneration.Proofs
