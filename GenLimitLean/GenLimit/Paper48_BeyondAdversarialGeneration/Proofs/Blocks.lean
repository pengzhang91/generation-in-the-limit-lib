import GenLimit.Paper48_BeyondAdversarialGeneration.Examples
import GenLimit.Paper48_BeyondAdversarialGeneration.Proofs.Transport
import GenLimit.Support.FreeSets

/-!
# Beyond adversarial generation: the block construction (Theorems 4.1, 4.2, B.2)

* Any two strings at different positions of a block enumeration share at most
  one integer (equation (8)); in particular block enumerations are injective.
* Equation (9) comes from Lemma 3.3 (`Support.exists_infinite_closedOff`)
  applied to the finitely many overlap patterns of `k - 1` input sets.
* A block enumeration can be built inside any infinite set of integers.
* Upper bound: output the columns `T₁, T₂, …` from time `k` on.
* Lower bound: on a language built inside the set `M` of (9), a correct output
  at time `k - 1` would be a `k`-set covered by `k - 1` inputs, each meeting it
  in at most one point.
* Theorem 4.2 is the tagged union; Theorem B.2 follows from Theorem 4.1 by
  renaming `Finset ℕ ≃ ℕ`.
-/

namespace GenLimit.BeyondAdversarialGeneration.Proofs

open GenLimit.BeyondAdversarialGeneration GenLimit.Support

/-! ### Elementary facts about `kth`, columns and block indices -/

theorem kth_eq_getElem (A : Finset ℕ) {j : ℕ} (hj : j < (A.sort (· ≤ ·)).length) :
    kth A j = (A.sort (· ≤ ·))[j] := by
  simp only [kth, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]

theorem kth_mem {A : Finset ℕ} {j : ℕ} (hj : j < A.card) : kth A j ∈ A := by
  have hl : j < (A.sort (· ≤ ·)).length := by simpa using hj
  rw [kth_eq_getElem A hl, ← Finset.mem_sort (· ≤ ·)]
  exact List.getElem_mem hl

theorem kth_inj {A : Finset ℕ} {j j' : ℕ} (hj : j < A.card) (hj' : j' < A.card)
    (h : kth A j = kth A j') : j = j' := by
  have hl : j < (A.sort (· ≤ ·)).length := by simpa using hj
  have hl' : j' < (A.sort (· ≤ ·)).length := by simpa using hj'
  rw [kth_eq_getElem A hl, kth_eq_getElem A hl'] at h
  exact (List.Nodup.getElem_inj_iff (Finset.sort_nodup _ _)).mp h

theorem block_mod {k b i : ℕ} (hi : i < k) : (b * k + i) % k = i := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]

theorem block_div {k b i : ℕ} (hi : i < k) : (b * k + i) / k = b := by
  have : 0 < k := by omega
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ this, Nat.div_eq_of_lt hi, zero_add]

theorem block_lt {k c b i j : ℕ} (hi : i < k) (h : c < b) : c * k + i < b * k + j := by
  nlinarith

theorem mem_column {k : ℕ} {x : ℕ → Finset ℕ} {n e : ℕ} :
    e ∈ column k x n ↔ ∃ i < k, kth (x ((n - 1) / k * k + i)) ((n - 1) % k) = e := by
  simp [column, blockColumn]

/-- A string that is not the first row of a block `n ≥ 1` is disjoint from all
earlier strings. -/
theorem blockEnum_disjoint_of_not_first {k : ℕ} (hk : 1 ≤ k) {x : ℕ → Finset ℕ}
    (hx : IsBlockEnumeration k x) {r m : ℕ} (hr : r < k ∨ r % k ≠ 0) (hm : m < r) :
    Disjoint (x r) (x m) := by
  have hrk := Nat.div_add_mod' r k
  have hmod : r % k < k := Nat.mod_lt _ (by omega)
  by_cases hn : r / k = 0
  · have hr' : r < k := by
      rcases hr with h | h
      · exact h
      · have : r = r % k := by rw [hn, zero_mul, zero_add] at hrk; exact hrk.symm
        omega
    have h1 := hx.rows_disjoint 0 r m hr' (by omega) (by omega)
    simpa using h1
  · have hi : 1 ≤ r % k := by
      rcases hr with h | h
      · exact absurd (Nat.div_eq_of_lt h) hn
      · omega
    by_cases hmb : m < r / k * k
    · have := hx.fresh_rows (r / k) (r % k) (Nat.pos_of_ne_zero hn) hi hmod m hmb
      rwa [hrk] at this
    · have h1 := hx.rows_disjoint (r / k) (r % k) (m - r / k * k) hmod (by omega) (by omega)
      rwa [hrk, show r / k * k + (m - r / k * k) = m by omega] at h1

/-- An integer shared by two strings at positions `r < r'` forces `r'` to be the
first row of a block `n ≥ 1`. -/
theorem blockEnum_first_of_shared {k : ℕ} (hk : 1 ≤ k) {x : ℕ → Finset ℕ}
    (hx : IsBlockEnumeration k x) {r r' e : ℕ} (he : e ∈ x r) (he' : e ∈ x r') (hlt : r < r') :
    k ≤ r' ∧ r' % k = 0 := by
  by_contra h
  have h' : r' < k ∨ r' % k ≠ 0 := by
    by_contra h''
    push_neg at h''
    exact h h''
  exact Finset.disjoint_left.mp (blockEnum_disjoint_of_not_first hk hx h' hlt) he' he

theorem blockEnum_row_eq_of_mem {k : ℕ} {x : ℕ → Finset ℕ}
    (hx : IsBlockEnumeration k x) {b i i' e : ℕ} (hi : i < k) (hi' : i' < k)
    (he : e ∈ x (b * k + i)) (he' : e ∈ x (b * k + i')) : i = i' := by
  by_contra h
  exact Finset.disjoint_left.mp (hx.rows_disjoint b i i' hi hi' h) he he'

theorem blockEnum_inter_card_le_one_of_lt {k : ℕ} (hk : 2 ≤ k) {x : ℕ → Finset ℕ}
    (hx : IsBlockEnumeration k x) {m m' : ℕ} (hlt : m < m') : (x m ∩ x m').card ≤ 1 := by
  have hk1 : 1 ≤ k := by omega
  rw [Finset.card_le_one]
  intro e he f hf
  rw [Finset.mem_inter] at he hf
  by_contra hef
  obtain ⟨hkm', hmod'⟩ := blockEnum_first_of_shared hk1 hx he.1 he.2 hlt
  have hm'eq : m' = m' / k * k := by have := Nat.div_add_mod' m' k; omega
  have hn' : 1 ≤ m' / k := by
    rcases Nat.eq_zero_or_pos (m' / k) with h | h
    · rw [h, zero_mul] at hm'eq; omega
    · exact h
  set n' := m' / k
  have hcol := hx.first_row n' hn'
  rw [← hm'eq] at hcol
  have he2 := he.2
  have hf2 := hf.2
  rw [hcol, mem_column] at he2 hf2
  set b := (n' - 1) / k
  set j := (n' - 1) % k
  have hj : j < k := Nat.mod_lt _ (by omega)
  have hbj : b * k + j = n' - 1 := Nat.div_add_mod' _ _
  obtain ⟨ie, hie, hee⟩ := he2
  obtain ⟨jf, hjf, hff⟩ := hf2
  have hcard : ∀ r, j < (x r).card := fun r => by rw [hx.card]; exact hj
  have heR : e ∈ x (b * k + ie) := hee ▸ kth_mem (hcard _)
  have hfR : f ∈ x (b * k + jf) := hff ▸ kth_mem (hcard _)
  have hief : ie ≠ jf := by
    rintro rfl
    exact hef (hee.symm.trans hff)
  have hbn : b < n' := by
    have : b ≤ n' - 1 := Nat.div_le_self _ _
    omega
  -- position of `m`
  set c := m / k
  set i0 := m % k
  have hi0 : i0 < k := Nat.mod_lt _ (by omega)
  have hm : c * k + i0 = m := Nat.div_add_mod' _ _
  rcases lt_trichotomy c b with hcb | hcbe | hcb
  · -- `m` lies in an earlier block: the shared integers sit in first rows
    have h1 := blockEnum_first_of_shared hk1 hx he.1 heR (by rw [← hm]; exact block_lt hi0 hcb)
    have h2 := blockEnum_first_of_shared hk1 hx hf.1 hfR (by rw [← hm]; exact block_lt hi0 hcb)
    rw [block_mod hie] at h1
    rw [block_mod hjf] at h2
    exact hief (h1.2.trans h2.2.symm)
  · -- `m` lies in block `b`
    rw [← hm, hcbe] at he hf
    exact hief ((blockEnum_row_eq_of_mem hx hi0 hie he.1 heR).symm.trans (blockEnum_row_eq_of_mem hx hi0 hjf hf.1 hfR))
  · -- `m` lies in a later block: it is a first row
    obtain ⟨-, hmod⟩ := blockEnum_first_of_shared hk1 hx heR he.1 (by rw [← hm]; exact block_lt hie hcb)
    have hi00 : i0 = 0 := hmod
    rw [hi00, add_zero] at hm
    have hc1 : 1 ≤ c := Nat.lt_of_le_of_lt (Nat.zero_le _) hcb
    have hcolm := hx.first_row c hc1
    rw [hm] at hcolm
    have he1 := he.1
    have hf1 := hf.1
    rw [hcolm, mem_column] at he1 hf1
    set b' := (c - 1) / k
    set j' := (c - 1) % k
    have hj' : j' < k := Nat.mod_lt _ (by omega)
    have hbj' : b' * k + j' = c - 1 := Nat.div_add_mod' _ _
    obtain ⟨ie', hie', hee'⟩ := he1
    obtain ⟨jf', hjf', hff'⟩ := hf1
    have hcard' : ∀ r, j' < (x r).card := fun r => by rw [hx.card]; exact hj'
    have heR' : e ∈ x (b' * k + ie') := hee' ▸ kth_mem (hcard' _)
    have hfR' : f ∈ x (b' * k + jf') := hff' ▸ kth_mem (hcard' _)
    have hief' : ie' ≠ jf' := by
      rintro rfl
      exact hef (hee'.symm.trans hff')
    have hcn : c < n' := by
      by_contra hcn
      push_neg at hcn
      have : n' * k ≤ c * k := Nat.mul_le_mul_right _ hcn
      omega
    rcases lt_trichotomy b' b with hbb | hbbe | hbb
    · have h1 := blockEnum_first_of_shared hk1 hx heR' heR (block_lt hie' hbb)
      have h2 := blockEnum_first_of_shared hk1 hx hfR' hfR (block_lt hjf' hbb)
      rw [block_mod hie] at h1
      rw [block_mod hjf] at h2
      exact hief (h1.2.trans h2.2.symm)
    · rw [hbbe] at heR' hee' hbj'
      have h1 := blockEnum_row_eq_of_mem hx hie hie' heR heR'
      subst h1
      have := kth_inj (hcard _) (hcard' _) (hee.trans hee'.symm)
      omega
    · have h1 := blockEnum_first_of_shared hk1 hx heR heR' (block_lt hie hbb)
      have h2 := blockEnum_first_of_shared hk1 hx hfR hfR' (block_lt hjf hbb)
      rw [block_mod hie'] at h1
      rw [block_mod hjf'] at h2
      exact hief' (h1.2.trans h2.2.symm)

/-- BL1: strings at different positions of a block enumeration share at most
one integer. -/
theorem blockEnumeration_inter_card_le_one {k : ℕ} (hk : 2 ≤ k) {x : ℕ → Finset ℕ}
    (hx : IsBlockEnumeration k x) {m m' : ℕ} (h : m ≠ m') : (x m ∩ x m').card ≤ 1 := by
  rcases lt_or_gt_of_ne h with h | h
  · exact blockEnum_inter_card_le_one_of_lt hk hx h
  · rw [Finset.inter_comm]
    exact blockEnum_inter_card_le_one_of_lt hk hx h

/-- BL2: block enumerations are injective. -/
theorem blockEnumeration_injective {k : ℕ} (hk : 2 ≤ k) {x : ℕ → Finset ℕ}
    (hx : IsBlockEnumeration k x) : Function.Injective x := by
  intro m m' h
  by_contra hne
  have := blockEnumeration_inter_card_le_one hk hx hne
  rw [h, Finset.inter_self, hx.card] at this
  omega

/-- BL3: equation (8) (statement of `Results.theorem_4_1_eq8`). -/
theorem theorem_4_1_eq8_proof (k : ℕ) (hk : 2 ≤ k) :
    ∀ L ∈ blockClass k, ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1 := by
  rintro L ⟨x, hx, rfl⟩ A ⟨m, rfl⟩ B ⟨m', rfl⟩ hAB
  exact blockEnumeration_inter_card_le_one hk hx fun h => hAB (h ▸ rfl)

/-- Every element of a finite set of naturals is one of its `kth` elements. -/
theorem exists_kth_eq {S : Finset ℕ} {y : ℕ} (hy : y ∈ S) : ∃ l < S.card, kth S l = y := by
  rw [← Finset.mem_sort (· ≤ ·), List.mem_iff_getElem] at hy
  obtain ⟨l, hl, rfl⟩ := hy
  exact ⟨l, by simpa using hl, kth_eq_getElem S hl⟩

/-- BL4: equation (9) (statement of `Results.theorem_4_1_eq9`). -/
theorem theorem_4_1_eq9_proof (k : ℕ) (hk : 2 ≤ k) (H : Generic.Generator (Finset ℕ)) :
    ∃ M : Set ℕ, M.Infinite ∧
      ∀ A : Fin (k - 1) → Finset ℕ, Function.Injective A →
        (∀ i, (A i).card = k ∧ (↑(A i) : Set ℕ) ⊆ M) → (H (k - 1) A).card = k →
          (↑(H (k - 1) A) : Set ℕ) ∩ M ⊆ ⋃ i, (↑(A i) : Set ℕ) := by
  classical
  let N := (k - 1) * k
  let ι := Σ m : Fin (N + 1), (Fin (k - 1) → Finset (Fin m)) × Fin k
  let r : ι → ℕ := fun i => i.1
  let g : (i : ι) → (Fin (r i) → ℕ) → ℕ := fun i z =>
    kth (H (k - 1) fun a => (i.2.1 a).image z) i.2.2
  obtain ⟨Y, -, hYinf, hY⟩ := exists_infinite_closedOff r g Set.infinite_univ
  refine ⟨Y, hYinf, fun A _ hA hHk y hy => ?_⟩
  obtain ⟨hyH, hyY⟩ := hy
  let U : Finset ℕ := Finset.univ.biUnion A
  have hUcard : U.card ≤ N := by
    refine Finset.card_biUnion_le.trans ?_
    simp [hA, N]
  by_contra hyU
  have hyU' : y ∉ U := by
    simp only [U, Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
    intro i hi
    exact hyU (Set.mem_iUnion.mpr ⟨i, hi⟩)
  let z : Fin U.card → ℕ := U.orderEmbOfFin rfl
  have hzU : ∀ b, z b ∈ U := fun b => Finset.orderEmbOfFin_mem U rfl b
  have hrange : ∀ w ∈ U, ∃ b, z b = w := by
    intro w hw
    have : w ∈ Set.range z := by
      simp only [z]
      rw [Finset.range_orderEmbOfFin]
      exact hw
    exact this
  let J : Fin (k - 1) → Finset (Fin U.card) := fun a => Finset.univ.filter fun b => z b ∈ A a
  have hJ : (fun a => (J a).image z) = A := by
    funext a
    ext w
    simp only [J, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact hb
    · intro hw
      obtain ⟨b, rfl⟩ := hrange w (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hw⟩)
      exact ⟨b, hw, rfl⟩
  obtain ⟨l, hl, hly⟩ := exists_kth_eq hyH
  rw [hHk] at hl
  have hzinj : Function.Injective z := (U.orderEmbOfFin rfl).injective
  have hzY : ∀ j, z j ∈ Y := by
    intro j
    obtain ⟨a, ha⟩ := Finset.mem_biUnion.mp (hzU j)
    exact (hA a).2 ha.2
  have key := hY ⟨⟨U.card, by omega⟩, J, ⟨l, hl⟩⟩ z hzinj hzY
  apply key
  have hg : g ⟨⟨U.card, by omega⟩, J, ⟨l, hl⟩⟩ z = y := by
    simp only [g]
    rw [hJ]
    exact hly
  rw [hg]
  refine ⟨hyY, ?_⟩
  rintro ⟨b, hb⟩
  exact hyU' (hb ▸ hzU b)

/-! ### Building a block enumeration (BL5) -/

/-- The fresh row at position `m`: the integers `ν (m k + l)`, `l < k`. -/
def freshRow (k : ℕ) (ν : ℕ → ℕ) (m : ℕ) : Finset ℕ :=
  (Finset.range k).image fun l => ν (m * k + l)

/-- The block enumeration built from an injective supply `ν` of integers: the
first row of block `n ≥ 1` is the column `T_n`, every other row is fresh. -/
def blockBuild (k : ℕ) (ν : ℕ → ℕ) (m : ℕ) : Finset ℕ :=
  if k ≤ m ∧ m % k = 0 then
    Finset.univ.image fun i : Fin k =>
      kth (blockBuild k ν ((m / k - 1) / k * k + i)) ((m / k - 1) % k)
  else freshRow k ν m
termination_by m
decreasing_by
  have hi := i.isLt
  have hk : 0 < k := by omega
  have hq : 0 < m / k := Nat.div_pos (by omega) hk
  have h1 : (m / k - 1) / k ≤ m / k - 1 := Nat.div_le_self _ _
  have h2 : m / k * k ≤ m := Nat.div_mul_le_self m k
  have h3 : ((m / k - 1) / k + 1) * k ≤ m / k * k := Nat.mul_le_mul_right _ (by omega)
  nlinarith

theorem blockBuild_of_not {k : ℕ} {ν : ℕ → ℕ} {m : ℕ} (h : ¬ (k ≤ m ∧ m % k = 0)) :
    blockBuild k ν m = freshRow k ν m := by
  rw [blockBuild, if_neg h]

theorem blockBuild_of_first {k : ℕ} {ν : ℕ → ℕ} {m : ℕ} (h : k ≤ m ∧ m % k = 0) :
    blockBuild k ν m = Finset.univ.image fun i : Fin k =>
      kth (blockBuild k ν ((m / k - 1) / k * k + i)) ((m / k - 1) % k) := by
  rw [blockBuild, if_pos h]

theorem eq_of_mul_add {k a b l l' : ℕ} (hl : l < k) (hl' : l' < k) (h : a * k + l = b * k + l') :
    a = b := by
  have := congrArg (· / k) h
  simp only at this
  rwa [block_div hl, block_div hl'] at this

/-- The invariant of the construction: every string has `k` elements, each of
the form `ν (m'' k + l)` for a fresh position `m'' ≤ m`. -/
theorem blockBuild_invariant {k : ℕ} (hk : 1 ≤ k) {ν : ℕ → ℕ} (hν : Function.Injective ν) :
    ∀ m, (blockBuild k ν m).card = k ∧ ∀ e ∈ blockBuild k ν m,
      ∃ m'' ≤ m, ¬ (k ≤ m'' ∧ m'' % k = 0) ∧ ∃ l < k, e = ν (m'' * k + l) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases h : k ≤ m ∧ m % k = 0
    · rw [blockBuild_of_first h]
      set b := (m / k - 1) / k
      set j := (m / k - 1) % k
      have hj : j < k := Nat.mod_lt _ (by omega)
      have hlt : ∀ i : Fin k, b * k + i < m := by
        intro i
        have hi := i.isLt
        have hq : 0 < m / k := Nat.div_pos h.1 (by omega)
        have h1 : b ≤ m / k - 1 := Nat.div_le_self _ _
        have h2 : m / k * k ≤ m := Nat.div_mul_le_self m k
        have h3 : (b + 1) * k ≤ m / k * k := Nat.mul_le_mul_right _ (by omega)
        nlinarith
      have hmem : ∀ i : Fin k, kth (blockBuild k ν (b * k + i)) j ∈ blockBuild k ν (b * k + i) :=
        fun i => kth_mem (by rw [(ih _ (hlt i)).1]; exact hj)
      constructor
      · rw [Finset.card_image_of_injective _ ?_, Finset.card_univ, Fintype.card_fin]
        intro i i' hii'
        simp only at hii'
        by_contra hne
        wlog hlt' : (i : ℕ) < i' generalizing i i'
        · exact this hii'.symm (Ne.symm hne) (by
            have : (i : ℕ) ≠ i' := fun h => hne (Fin.ext h)
            omega)
        -- the row `b k + i'` is fresh, and the shared integer comes from an earlier row
        obtain ⟨m₁, hm₁, -, l₁, hl₁, he₁⟩ := (ih _ (hlt i)).2 _ (hmem i)
        have hfresh : ¬ (k ≤ b * k + i' ∧ (b * k + i') % k = 0) := by
          rintro ⟨-, h0⟩
          rw [block_mod i'.isLt] at h0
          omega
        have hrow := hmem i'
        rw [← hii', blockBuild_of_not hfresh, freshRow, Finset.mem_image] at hrow
        obtain ⟨l₂, hl₂, he₂⟩ := hrow
        rw [Finset.mem_range] at hl₂
        rw [he₁] at he₂
        have := eq_of_mul_add hl₂ hl₁ (hν he₂)
        omega
      · intro e he
        rw [Finset.mem_image] at he
        obtain ⟨i, -, rfl⟩ := he
        obtain ⟨m₁, hm₁, hf, l₁, hl₁, he₁⟩ := (ih _ (hlt i)).2 _ (hmem i)
        exact ⟨m₁, by have := hlt i; omega, hf, l₁, hl₁, he₁⟩
    · rw [blockBuild_of_not h]
      constructor
      · rw [freshRow, Finset.card_image_of_injOn, Finset.card_range]
        intro l _ l' _ hll'
        simp only at hll'
        have := hν hll'
        omega
      · intro e he
        rw [freshRow, Finset.mem_image] at he
        obtain ⟨l, hl, rfl⟩ := he
        exact ⟨m, le_rfl, h, l, Finset.mem_range.mp hl, rfl⟩

theorem blockBuild_disjoint {k : ℕ} (hk : 1 ≤ k) {ν : ℕ → ℕ} (hν : Function.Injective ν)
    {m r : ℕ} (hr : ¬ (k ≤ r ∧ r % k = 0)) (hm : m < r) :
    Disjoint (blockBuild k ν r) (blockBuild k ν m) := by
  rw [Finset.disjoint_left]
  intro e her hem
  rw [blockBuild_of_not hr, freshRow, Finset.mem_image] at her
  obtain ⟨l, hl, rfl⟩ := her
  obtain ⟨m₁, hm₁, -, l₁, hl₁, he₁⟩ := (blockBuild_invariant hk hν m).2 _ hem
  have := eq_of_mul_add (Finset.mem_range.mp hl) hl₁ (hν he₁)
  omega

/-- BL5: a block enumeration whose strings use only integers of a given
infinite set. -/
theorem exists_blockEnumeration_in (k : ℕ) (hk : 2 ≤ k) {M : Set ℕ} (hM : M.Infinite) :
    ∃ x, IsBlockEnumeration k x ∧ ∀ m, (↑(x m) : Set ℕ) ⊆ M := by
  classical
  have hk1 : 1 ≤ k := by omega
  have hM' : (M \ {0}).Infinite := hM.diff (Set.finite_singleton 0)
  let ν : ℕ → ℕ := fun n => (hM'.natEmbedding _ n : ℕ)
  have hν : Function.Injective ν := fun a b h =>
    (hM'.natEmbedding _).injective (Subtype.ext h)
  have hνM : ∀ n, ν n ∈ M \ {0} := fun n => (hM'.natEmbedding _ n).2
  have hinv := blockBuild_invariant hk1 hν
  have hmod : ∀ n i, i < k → 1 ≤ i → ¬ (k ≤ n * k + i ∧ (n * k + i) % k = 0) := by
    rintro n i hi hi1 ⟨-, h0⟩
    rw [block_mod hi] at h0
    omega
  refine ⟨blockBuild k ν, ⟨fun m => (hinv m).1, fun m h0 => ?_, ?_, ?_, ?_⟩, fun m e he => ?_⟩
  · obtain ⟨m₁, -, -, l, -, he⟩ := (hinv m).2 0 h0
    exact (hνM _).2 he.symm
  · intro n i j hi hj hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact (blockBuild_disjoint hk1 hν (hmod n j hj (by omega)) (by omega)).symm
    · exact blockBuild_disjoint hk1 hν (hmod n i hi (by omega)) (by omega)
  · intro n hn
    have hfirst : k ≤ n * k ∧ n * k % k = 0 := ⟨by nlinarith, Nat.mul_mod_left n k⟩
    rw [blockBuild_of_first hfirst, Nat.mul_div_cancel _ (by omega)]
    ext e
    rw [mem_column, Finset.mem_image]
    simp only [Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, i.isLt, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
  · intro n i hn hi hik m hm
    exact blockBuild_disjoint hk1 hν (hmod n i hik hi) (by omega)
  · obtain ⟨m₁, -, -, l, -, rfl⟩ := (hinv m).2 e he
    exact (hνM _).1

/-- The generator of the upper bound: from time `k` on, output the column
`T_{t - k + 1}`, which only uses strings already seen. -/
noncomputable def blockGen (k : ℕ) : Generic.Generator (Finset ℕ) := fun t xs =>
  if k ≤ t then column k (fun n => if h : n < t then xs ⟨n, h⟩ else ∅) (t - k + 1) else ∅

theorem blockGen_output {k : ℕ} {x : ℕ → Finset ℕ} (hx : IsBlockEnumeration k x)
    {t : ℕ} (ht : k ≤ t) : Generic.output (blockGen k) x t = x ((t - k + 1) * k) := by
  rw [hx.first_row _ (by omega)]
  simp only [Generic.output, blockGen, if_pos ht, column, blockColumn]
  refine Finset.image_congr fun i hi => ?_
  rw [Finset.mem_coe, Finset.mem_range] at hi
  have h1 : (t - k + 1 - 1) / k * k ≤ t - k + 1 - 1 := Nat.div_mul_le_self _ _
  have hlt : (t - k + 1 - 1) / k * k + i < t := by omega
  simp only [dif_pos hlt]

theorem blockGen_output_lt {k : ℕ} {x : ℕ → Finset ℕ} {t : ℕ} (ht : t < k) :
    Generic.output (blockGen k) x t = ∅ := by
  simp only [Generic.output, blockGen, if_neg (show ¬ k ≤ t by omega)]

theorem blockGen_correctFrom {k : ℕ} (hk : 2 ≤ k) {x : ℕ → Finset ℕ}
    (hx : IsBlockEnumeration k x) : CorrectFrom .NR k (blockGen k) (Set.range x) x := by
  have hinj := blockEnumeration_injective hk hx
  intro t ht
  have hbig : t ≤ (t - k + 1) * k := by
    have h1 : (t - k + 1) * k = (t - k) * k + k := by ring
    have h2 : t - k ≤ (t - k) * k := Nat.le_mul_of_pos_right _ (by omega)
    omega
  refine ⟨⟨?_, ?_⟩, fun s hs hst => ?_⟩
  · rw [blockGen_output hx ht]
    exact Set.mem_range_self _
  · rw [blockGen_output hx ht, Generic.mem_sample_iff]
    rintro ⟨s, hs, hse⟩
    have := hinj hse
    omega
  · rw [blockGen_output hx ht]
    by_cases hsk : k ≤ s
    · rw [blockGen_output hx hsk]
      intro h
      have h' := hinj h
      have : s - k + 1 = t - k + 1 := Nat.eq_of_mul_eq_mul_right (by omega) h'
      omega
    · rw [blockGen_output_lt (by omega)]
      intro h
      have := hx.card ((t - k + 1) * k)
      rw [← h, Finset.card_empty] at this
      omega

/-- BL6: the upper bound of Theorem 4.1. -/
theorem blockClass_activelyKGeneratable_NR (k : ℕ) (hk : 2 ≤ k) :
    ActivelyKGeneratable .NR k (blockClass k) := by
  refine ⟨blockGen k, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, ⟨blockEnumeration_injective hk hx, rfl⟩, blockGen_correctFrom hk hx⟩

/-- BL7: the lower bound of Theorem 4.1. -/
theorem blockClass_not_activelyKGeneratable_R (k : ℕ) (hk : 2 ≤ k) :
    ¬ ActivelyKGeneratable .R (k - 1) (blockClass k) := by
  classical
  rintro ⟨G, hG⟩
  obtain ⟨M, hMinf, hM⟩ := theorem_4_1_eq9_proof k hk G
  obtain ⟨x, hx, hxM⟩ := exists_blockEnumeration_in k hk hMinf
  obtain ⟨y, hy, hc⟩ := hG (Set.range x) ⟨x, hx, rfl⟩
  obtain ⟨hmem, hfresh⟩ := hc (k - 1) le_rfl
  obtain ⟨mo, hmo⟩ := hmem
  have hyL : ∀ n, ∃ m, x m = y n := fun n => by
    have : y n ∈ Set.range x := hy.2 ▸ Set.mem_range_self n
    exact this
  let A : Fin (k - 1) → Finset ℕ := fun i => y i
  have hAinj : Function.Injective A := fun a b h => Fin.ext (hy.1 h)
  have hA : ∀ i, (A i).card = k ∧ (↑(A i) : Set ℕ) ⊆ M := fun i => by
    obtain ⟨m, hm⟩ := hyL i
    simp only [A, ← hm]
    exact ⟨hx.card m, hxM m⟩
  have hoA : G (k - 1) A = x mo := hmo.symm
  have hok : (G (k - 1) A).card = k := by rw [hoA, hx.card]
  have hsub := hM A hAinj hA hok
  have hcover : x mo ⊆ Finset.univ.biUnion fun i => x mo ∩ A i := by
    intro e he
    have heM : e ∈ M := hxM mo he
    have : e ∈ (↑(G (k - 1) A) : Set ℕ) ∩ M := ⟨by rw [hoA]; exact he, heM⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hsub this)
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_inter.mpr ⟨he, hi⟩⟩
  have hle : ∀ i, (x mo ∩ A i).card ≤ 1 := by
    intro i
    obtain ⟨m, hm⟩ := hyL i
    simp only [A, ← hm]
    refine blockEnumeration_inter_card_le_one hk hx fun h => hfresh ?_
    rw [Generic.mem_sample_iff]
    exact ⟨i, i.isLt, by rw [← hm, ← h]; exact hmo⟩
  have h1 := Finset.card_le_card hcover
  have h2 : (Finset.univ.biUnion fun i => x mo ∩ A i).card ≤ k - 1 := by
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ i, (x mo ∩ A i).card ≤ ∑ _i : Fin (k - 1), 1 := Finset.sum_le_sum fun i _ => hle i
      _ = k - 1 := by simp
  rw [hx.card] at h1
  omega

/-- BL8: Theorem 4.1's witness (statement of `Results.theorem_4_1_witness`). -/
theorem theorem_4_1_witness_proof (k : ℕ) (hk : 2 ≤ k) :
    Generic.UUS (blockClass k) ∧ (blockClass k).Nonempty ∧
      ActivelyKGeneratable .NR k (blockClass k) ∧
      ¬ ActivelyKGeneratable .R (k - 1) (blockClass k) := by
  refine ⟨?_, ?_, blockClass_activelyKGeneratable_NR k hk,
    blockClass_not_activelyKGeneratable_R k hk⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact Set.infinite_range_of_injective (blockEnumeration_injective hk hx)
  · obtain ⟨x, hx, -⟩ := exists_blockEnumeration_in k hk Set.infinite_univ
    exact ⟨_, x, hx, rfl⟩

/-- Active `k`-generation is monotone in `k` (restated here for layer A). -/
theorem activelyKGeneratable_mono' {β : Type*} {r : Rep} {k k' : ℕ} (hk : k ≤ k')
    {C : Generic.LanguageClass β} (h : ActivelyKGeneratable r k C) :
    ActivelyKGeneratable r k' C := by
  obtain ⟨G, hG⟩ := h
  refine ⟨G, fun L hL => ?_⟩
  obtain ⟨x, hx, hc⟩ := hG L hL
  exact ⟨x, hx, fun t ht => hc t (hk.trans ht)⟩

/-- BL9: Theorem 4.2's witness (statement of `Results.theorem_4_2_witness`). -/
theorem theorem_4_2_witness_proof :
    Generic.UUS taggedBlockClass ∧ ActivelyGeneratable .NR taggedBlockClass ∧
      ∀ k, ¬ ActivelyKGeneratable .R k taggedBlockClass := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨m, hm, L', ⟨x, hx, rfl⟩, rfl⟩
    exact (Set.infinite_range_of_injective (blockEnumeration_injective hm hx)).image
      (Prod.mk_right_injective m).injOn
  · let G : Generic.Generator (ℕ × Finset ℕ) := fun t xs =>
      if h : 0 < t then ((xs ⟨0, h⟩).1, blockGen (xs ⟨0, h⟩).1 t fun i => (xs i).2)
      else (0, ∅)
    refine ⟨G, ?_⟩
    rintro _ ⟨m, hm, L', ⟨x, hx, rfl⟩, rfl⟩
    have hinj := blockEnumeration_injective hm hx
    let y : Generic.Stream (ℕ × Finset ℕ) := fun n => (m, x n)
    have hout : ∀ t, 0 < t → Generic.output G y t = (m, Generic.output (blockGen m) x t) := by
      intro t ht
      simp only [Generic.output, G, y, dif_pos ht]
    refine ⟨y, ⟨fun a b h => hinj (Prod.mk_right_injective m h), ?_⟩, m, fun t ht => ?_⟩
    · ext p
      simp only [Set.mem_range, Set.mem_image, y]
      constructor
      · rintro ⟨n, rfl⟩
        exact ⟨x n, ⟨n, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
        exact ⟨n, rfl⟩
    have hc := blockGen_correctFrom hm hx t ht
    obtain ⟨⟨hmem, hfr⟩, hnr⟩ := hc
    have ht0 : 0 < t := by omega
    refine ⟨⟨?_, ?_⟩, fun s hs hst => ?_⟩
    · rw [hout t ht0]
      exact ⟨_, hmem, rfl⟩
    · rw [hout t ht0, Generic.mem_sample_iff]
      rintro ⟨s, hs, hse⟩
      exact hfr (Generic.mem_sample_iff.mpr ⟨s, hs, (Prod.mk_right_injective m hse)⟩)
    · rw [hout t ht0, hout s hs]
      intro h
      exact hnr s hs hst (Prod.mk_right_injective m h)
  · intro k hG
    have hm : 2 ≤ k + 2 := by omega
    apply blockClass_not_activelyKGeneratable_R (k + 2) hm
    apply activelyKGeneratable_mono' (k := k) (by omega)
    obtain ⟨G, hG⟩ := hG
    let G' : Generic.Generator (Finset ℕ) := fun t xs => (G t fun i => (k + 2, xs i)).2
    refine ⟨G', ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hc⟩ := hG _ ⟨k + 2, hm, _, ⟨x, hx, rfl⟩, rfl⟩
    have hyL : ∀ n, y n = (k + 2, (y n).2) := by
      intro n
      have : y n ∈ Prod.mk (k + 2) '' Set.range x := hy.2 ▸ Set.mem_range_self n
      obtain ⟨_, _, h⟩ := this
      rw [← h]
    have hout : ∀ t, Generic.output G' (fun n => (y n).2) t = (Generic.output G y t).2 := by
      intro t
      simp only [Generic.output, G']
      congr 2
      funext i
      exact (hyL i).symm
    refine ⟨fun n => (y n).2, ⟨fun a b h => hy.1 (by
      simp only at h
      rw [hyL a, hyL b, h]), ?_⟩, fun t ht => ?_⟩
    · ext B
      constructor
      · rintro ⟨n, rfl⟩
        have : y n ∈ Prod.mk (k + 2) '' Set.range x := hy.2 ▸ Set.mem_range_self n
        obtain ⟨_, hB, h⟩ := this
        show (y n).2 ∈ Set.range x
        rw [← h]
        exact hB
      · intro hB
        have : (k + 2, B) ∈ Set.range y := hy.2 ▸ ⟨B, hB, rfl⟩
        obtain ⟨n, hn⟩ := this
        exact ⟨n, by show (y n).2 = B; rw [hn]⟩
    · obtain ⟨hmem, hfr⟩ := hc t ht
      obtain ⟨B, hB, hBo⟩ := hmem
      refine ⟨?_, ?_⟩
      · rw [hout, ← hBo]
        exact hB
      · rw [hout, Generic.mem_sample_iff]
        rintro ⟨s, hs, hse⟩
        apply hfr
        rw [Generic.mem_sample_iff]
        refine ⟨s, hs, ?_⟩
        rw [hyL s, hse, ← hBo]

/-- BL10: Theorem B.2 (statement of `Results.theorem_B_2`). -/
theorem theorem_B_2_proof : ∀ k, ¬ ActivelyKGeneratable .R k allInfinite := by
  intro k h
  let e : Finset ℕ ≃ ℕ := Classical.choice nonempty_equiv_of_countable
  have hsub : renameLanguageClass e (blockClass (k + 2)) ⊆ allInfinite := by
    rintro _ ⟨L, hL, rfl⟩
    exact ((theorem_4_1_witness_proof (k + 2) (by omega)).1 L hL).image e.injective.injOn
  have h1 := activelyKGeneratable_of_subset hsub h
  rw [activelyKGeneratable_rename_iff] at h1
  exact blockClass_not_activelyKGeneratable_R (k + 2) (by omega)
    (activelyKGeneratable_mono' (by omega) h1)

/-- BL11: Theorem 4.1 (statement of `Results.theorem_4_1`). -/
theorem theorem_4_1_proof (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : Generic.LanguageClass ℕ, Generic.UUS C ∧ C.Nonempty ∧
      ActivelyKGeneratable .NR k C ∧ ¬ ActivelyKGeneratable .R (k - 1) C := by
  let e : Finset ℕ ≃ ℕ := Classical.choice nonempty_equiv_of_countable
  obtain ⟨hU, hne, hup, hlow⟩ := theorem_4_1_witness_proof k hk
  refine ⟨renameLanguageClass e (blockClass k), (renameLanguageClass_uus_iff e _).mpr hU,
    hne.image _, (activelyKGeneratable_rename_iff e _ _ _).mpr hup, ?_⟩
  rwa [activelyKGeneratable_rename_iff]

/-- BL12: Theorem 4.2 (statement of `Results.theorem_4_2`). -/
theorem theorem_4_2_proof :
    ∃ C : Generic.LanguageClass ℕ, Generic.UUS C ∧ ActivelyGeneratable .NR C ∧
      ∀ k, ¬ ActivelyKGeneratable .R k C := by
  let e : ℕ × Finset ℕ ≃ ℕ := Classical.choice nonempty_equiv_of_countable
  obtain ⟨hU, hup, hlow⟩ := theorem_4_2_witness_proof
  refine ⟨renameLanguageClass e taggedBlockClass, (renameLanguageClass_uus_iff e _).mpr hU,
    (activelyGeneratable_rename_iff e _ _).mpr hup, fun k => ?_⟩
  rw [activelyKGeneratable_rename_iff]
  exact hlow k

end GenLimit.BeyondAdversarialGeneration.Proofs
