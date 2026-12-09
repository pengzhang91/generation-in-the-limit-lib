import GenLimit.Paper36_SuccinctTraces.Proofs.Basic

/-!
# P36 proofs: the Coloring Lemma (Lemma 2, Observation 7, the palette bound)

Proof of Lemma 2 (pp. 9–10). Fix `z ∈ L' ∖ L`.
* Case 1, `z ∈ Pref(L)`: take `zt ∈ L`; at the prefix `z`, `IsAccept` jumps
  from 0 to 1, so the color of `z` is strictly larger under `L'`.
* Case 2, `z ∉ Pref(L)`: let `w` be the longest prefix of `z` in `Pref(L)`
  (it exists since `ε ∈ Pref(L)` for nonempty `L`), `z = w a t`, and take
  `wy ∈ L`; at the prefix `w`, `NextLive` is strictly larger under `L'`
  (the letter `a` is live for `L'` but not for `L`).
In both cases Observation 7 makes the color strictly larger, and the palette
bound makes `paperColoring` injective on the values `1, …, k + 1`.
-/

namespace GenLimit.SuccinctTraces

variable {σ : Type}

/-! ## Prefix sets -/

theorem pref_subset_pref_of_subset {L L' : Set (List σ)} (h : L ⊆ L') : Pref L ⊆ Pref L' := by
  rintro x ⟨t, ht⟩
  exact ⟨t, h ht⟩

theorem nil_mem_pref {L : Set (List σ)} (hL : L.Nonempty) : [] ∈ Pref L := by
  obtain ⟨x, hx⟩ := hL
  exact ⟨x, by simpa using hx⟩

theorem pref_of_append_mem_pref {L : Set (List σ)} {w v : List σ} (h : w ++ v ∈ Pref L) :
    w ∈ Pref L := by
  obtain ⟨t, ht⟩ := h
  exact ⟨v ++ t, by simpa using ht⟩

/-- Case 2's maximal prefix: if `ε ∈ Pref(L)` and `z ∉ Pref(L)`, then
`z = w a t` with `w ∈ Pref(L)` and `wa ∉ Pref(L)`. -/
theorem exists_maximal_pref_prefix {L : Set (List σ)} (h0 : [] ∈ Pref L) {z : List σ}
    (hz : z ∉ Pref L) :
    ∃ w a t, z = w ++ a :: t ∧ w ∈ Pref L ∧ w ++ [a] ∉ Pref L := by
  induction z using List.reverseRecOn with
  | nil => exact absurd h0 hz
  | append_singleton z b ih =>
    by_cases hz' : z ∈ Pref L
    · exact ⟨z, b, [], by simp, hz', hz⟩
    · obtain ⟨w, a, t, rfl, hw, ha⟩ := ih hz'
      exact ⟨w, a, t ++ [b], by simp, hw, ha⟩

/-! ## Observation 7 and the palette -/

theorem isAccept_le_one (L : Set (List σ)) (x : List σ) : isAccept L x ≤ 1 := by
  classical
  unfold isAccept
  split <;> omega

theorem isAccept_mono {L L' : Set (List σ)} (h : L ⊆ L') (x : List σ) :
    isAccept L x ≤ isAccept L' x := by
  classical
  unfold isAccept
  by_cases hx : x ∈ L
  · rw [if_pos hx, if_pos (h hx)]
  · rw [if_neg hx]
    exact Nat.zero_le _

theorem nextLive_mono [Finite σ] {L L' : Set (List σ)} (h : L ⊆ L') (x : List σ) :
    nextLive L x ≤ nextLive L' x :=
  Set.ncard_le_ncard (fun _ ha => pref_subset_pref_of_subset h ha) (Set.toFinite _)

theorem nextLive_le_card [Fintype σ] (L : Set (List σ)) (x : List σ) :
    nextLive L x ≤ Fintype.card σ := by
  unfold nextLive
  rw [← Nat.card_eq_fintype_card]
  exact Set.ncard_le_card _

/-- On `Pref(L)` the color (6) is at least 1. -/
theorem one_le_isAccept_add_nextLive [Finite σ] {L : Set (List σ)} {x : List σ}
    (hx : x ∈ Pref L) : 1 ≤ isAccept L x + nextLive L x := by
  classical
  obtain ⟨t, ht⟩ := hx
  cases t with
  | nil =>
    have : isAccept L x = 1 := by simp [isAccept, by simpa using ht]
    omega
  | cons a t =>
    have hmem : a ∈ {b : σ | x ++ [b] ∈ Pref L} := ⟨t, by simpa using ht⟩
    have : 0 < nextLive L x := (Set.ncard_pos (Set.toFinite _)).mpr ⟨a, hmem⟩
    omega

theorem paperColorValue_mono [Finite σ] {L L' : Set (List σ)} (h : L ⊆ L') (x : List σ) :
    paperColorValue L x ≤ paperColorValue L' x := by
  classical
  unfold paperColorValue
  by_cases hx : x ∈ Pref L
  · rw [if_pos hx, if_pos (pref_subset_pref_of_subset h hx)]
    exact Nat.add_le_add (isAccept_mono h x) (nextLive_mono h x)
  · rw [if_neg hx]
    split
    · exact one_le_isAccept_add_nextLive ‹_›
    · exact le_rfl

theorem one_le_paperColorValue [Finite σ] (L : Set (List σ)) (x : List σ) :
    1 ≤ paperColorValue L x := by
  classical
  unfold paperColorValue
  split
  · exact one_le_isAccept_add_nextLive ‹_›
  · exact le_rfl

theorem paperColorValue_le [Fintype σ] (L : Set (List σ)) (x : List σ) :
    paperColorValue L x ≤ Fintype.card σ + 1 := by
  classical
  unfold paperColorValue
  split
  · have := isAccept_le_one L x
    have := nextLive_le_card L x
    omega
  · omega

/-- A strictly larger color value gives a different color of `paperColoring`
(the shift and cap are injective on `{1, …, k + 1}`). -/
theorem paperColoring_ne_of_lt [Fintype σ] {L L' : Set (List σ)} {x : List σ}
    (h : paperColorValue L x < paperColorValue L' x) :
    paperColoring L x ≠ paperColoring L' x := by
  intro he
  have h1 := one_le_paperColorValue L x
  have h2 := paperColorValue_le L' x
  have hv := congrArg Fin.val he
  simp only [paperColoring] at hv
  rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)] at hv
  omega

/-! ## The two cases of Lemma 2 -/

/-- Case 1: `z ∈ L' ∖ L` with `z ∈ Pref(L)`: the color of `z` is strictly
larger under `L'`. -/
theorem paperColorValue_lt_of_not_mem [Finite σ] {L L' : Set (List σ)} (h : L ⊆ L')
    {z : List σ} (hzL : z ∉ L) (hzL' : z ∈ L') (hz : z ∈ Pref L) :
    paperColorValue L z < paperColorValue L' z := by
  classical
  unfold paperColorValue
  rw [if_pos hz, if_pos (pref_subset_pref_of_subset h hz)]
  have e1 : isAccept L z = 0 := by simp [isAccept, hzL]
  have e2 : isAccept L' z = 1 := by simp [isAccept, hzL']
  have := nextLive_mono h z
  omega

/-- Case 2: `wa ∉ Pref(L)` and `wa ∈ Pref(L')` with `w ∈ Pref(L)`: the color
of `w` is strictly larger under `L'`. -/
theorem paperColorValue_lt_of_live [Finite σ] {L L' : Set (List σ)} (h : L ⊆ L')
    {w : List σ} {a : σ} (hw : w ∈ Pref L) (ha : w ++ [a] ∉ Pref L)
    (ha' : w ++ [a] ∈ Pref L') :
    paperColorValue L w < paperColorValue L' w := by
  classical
  unfold paperColorValue
  rw [if_pos hw, if_pos (pref_subset_pref_of_subset h hw)]
  have hlt : nextLive L w < nextLive L' w := by
    apply Set.ncard_lt_ncard _ (Set.toFinite _)
    refine ⟨fun b hb => pref_subset_pref_of_subset h hb, fun hsub => ha (hsub ha')⟩
  have := isAccept_mono h w
  omega

/-- Lemma 2, explicit form (pp. 9–10). -/
theorem paperColoring_distinguishes [Fintype σ] {L L' : Set (List σ)} (hL : L.Nonempty)
    (h : L ⊂ L') :
    ∃ x ∈ L, trace (paperColoring L) x ≠ trace (paperColoring L') x := by
  obtain ⟨z, hz', hzL⟩ := Set.exists_of_ssubset h
  by_cases hz : z ∈ Pref L
  · obtain ⟨t, ht⟩ := hz
    exact ⟨z ++ t, ht, trace_ne_of_prefix (List.prefix_append z t)
      (paperColoring_ne_of_lt (paperColorValue_lt_of_not_mem h.1 hzL hz' ⟨t, ht⟩))⟩
  · obtain ⟨w, a, t, rfl, hw, ha⟩ := exists_maximal_pref_prefix (nil_mem_pref hL) hz
    obtain ⟨y, hy⟩ := hw
    have ha' : w ++ [a] ∈ Pref L' := ⟨t, by simpa using hz'⟩
    exact ⟨w ++ y, hy, trace_ne_of_prefix (List.prefix_append w y)
      (paperColoring_ne_of_lt (paperColorValue_lt_of_live h.1 ⟨y, hy⟩ ha ha'))⟩

end GenLimit.SuccinctTraces
