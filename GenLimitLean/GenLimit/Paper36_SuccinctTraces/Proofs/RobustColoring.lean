import GenLimit.Paper36_SuccinctTraces.Proofs.ColoringLemma
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Ring.GeomSum

/-!
# P36 proofs: the Robust Coloring Lemma (Lemma 9, Observation 11, eq. (12))

Proof of Lemma 9 (pp. 17–18), for `L ⊊ L'` with a string of length `≥ 2ℓ`
in `L`.
* Case 1, `ShortAccept` or `ShortPrefix` strictly larger under `L'`: every
  prefix of every `x ∈ L` has a strictly larger color under `L'`; a string of
  length `≥ 2ℓ` gives `≥ 2ℓ + 1` differing positions.
* Case 2, both equal: then `L` and `L'` agree on strings of length `< 2ℓ`
  and `Pref(L)`, `Pref(L')` agree on strings of length `≤ 2ℓ` (eqs. (14),
  (15)). Fix `z ∈ L' ∖ L`; then `|z| ≥ 2ℓ`.
  - 2a, `z ∈ Pref(L)`: take `zt ∈ L`; at the `2ℓ + 1` prefixes
    `z_{0:n-i}`, `i ≤ 2ℓ`, `IsAccept` (8) is strictly larger under `L'`
    (suffix `z_{n-i+1:n}`).
  - 2b, `z ∉ Pref(L)`: `z = w a t` with `w` the longest prefix in `Pref(L)`;
    by (15) `|w| ≥ 2ℓ`; take `wy ∈ L`; at the `2ℓ + 1` prefixes
    `w_{0:n-i}`, `NextLive` (9) is strictly larger under `L'` (suffix
    `w_{n-i+1:n} a`, which the paper's typo writes with `∉ Pref(L')`).
-/

namespace GenLimit.SuccinctTraces

variable {σ : Type}

/-! ## Observation 11 -/

theorem robustIsAccept_mono [Finite σ] (ℓ : ℕ) {L L' : Set (List σ)} (h : L ⊆ L')
    (x : List σ) : robustIsAccept ℓ L x ≤ robustIsAccept ℓ L' x :=
  Set.ncard_le_ncard (fun _ hy => ⟨hy.1, h hy.2⟩)
    ((List.finite_length_le σ (2 * ℓ)).subset fun _ hy => hy.1)

theorem robustNextLive_mono [Finite σ] (ℓ : ℕ) {L L' : Set (List σ)} (h : L ⊆ L')
    (x : List σ) : robustNextLive ℓ L x ≤ robustNextLive ℓ L' x :=
  Set.ncard_le_ncard (fun _ hy => ⟨hy.1, hy.2.1, pref_subset_pref_of_subset h hy.2.2⟩)
    ((List.finite_length_le σ (2 * ℓ + 1)).subset fun _ hy => hy.2.1)

theorem shortAccept_mono [Finite σ] (ℓ : ℕ) {L L' : Set (List σ)} (h : L ⊆ L') :
    shortAccept ℓ L ≤ shortAccept ℓ L' :=
  Set.ncard_le_ncard (fun _ hy => ⟨hy.1, h hy.2⟩)
    ((List.finite_length_lt σ (2 * ℓ)).subset fun _ hy => hy.1)

theorem shortPrefix_mono [Finite σ] (ℓ : ℕ) {L L' : Set (List σ)} (h : L ⊆ L') :
    shortPrefix ℓ L ≤ shortPrefix ℓ L' :=
  Set.ncard_le_ncard (fun _ hy => ⟨hy.1, pref_subset_pref_of_subset h hy.2⟩)
    ((List.finite_length_le σ (2 * ℓ)).subset fun _ hy => hy.1)

/-- On `Pref(L)` the color (13) is at least 1. -/
theorem one_le_robustIsAccept_add_robustNextLive [Finite σ] (ℓ : ℕ) {L : Set (List σ)}
    {x : List σ} (hx : x ∈ Pref L) : 1 ≤ robustIsAccept ℓ L x + robustNextLive ℓ L x := by
  obtain ⟨t, ht⟩ := hx
  cases t with
  | nil =>
    have : 0 < robustIsAccept ℓ L x :=
      (Set.ncard_pos ((List.finite_length_le σ (2 * ℓ)).subset fun _ hy => hy.1)).mpr
        ⟨[], by simp, ht⟩
    omega
  | cons a t =>
    have : 0 < robustNextLive ℓ L x :=
      (Set.ncard_pos ((List.finite_length_le σ (2 * ℓ + 1)).subset fun _ hy => hy.2.1)).mpr
        ⟨[a], by simp, by simp, t, by simpa using ht⟩
    omega

theorem one_le_robustColorValue [Finite σ] (ℓ : ℕ) (L : Set (List σ)) (x : List σ) :
    1 ≤ robustColorValue ℓ L x := by
  classical
  unfold robustColorValue
  split
  · have := one_le_robustIsAccept_add_robustNextLive ℓ ‹_›
    omega
  · exact le_rfl

theorem robustColorValue_mono [Finite σ] (ℓ : ℕ) {L L' : Set (List σ)} (h : L ⊆ L')
    (x : List σ) : robustColorValue ℓ L x ≤ robustColorValue ℓ L' x := by
  classical
  unfold robustColorValue
  by_cases hx : x ∈ Pref L
  · rw [if_pos hx, if_pos (pref_subset_pref_of_subset h hx)]
    have := robustIsAccept_mono ℓ h x
    have := robustNextLive_mono ℓ h x
    have := shortAccept_mono ℓ h
    have := shortPrefix_mono ℓ h
    omega
  · rw [if_neg hx]
    split
    · have := one_le_robustIsAccept_add_robustNextLive ℓ ‹_›
      omega
    · exact le_rfl

/-- One of the four counts strictly larger (the others are monotone) gives a
strictly larger color on `Pref(L)`. -/
theorem robustColorValue_lt_of_lt [Finite σ] (ℓ : ℕ) {L L' : Set (List σ)} (h : L ⊆ L')
    {x : List σ} (hx : x ∈ Pref L)
    (hlt : robustIsAccept ℓ L x < robustIsAccept ℓ L' x ∨
      robustNextLive ℓ L x < robustNextLive ℓ L' x ∨
      shortAccept ℓ L < shortAccept ℓ L' ∨ shortPrefix ℓ L < shortPrefix ℓ L') :
    robustColorValue ℓ L x < robustColorValue ℓ L' x := by
  classical
  unfold robustColorValue
  rw [if_pos hx, if_pos (pref_subset_pref_of_subset h hx)]
  have := robustIsAccept_mono ℓ h x
  have := robustNextLive_mono ℓ h x
  have := shortAccept_mono ℓ h
  have := shortPrefix_mono ℓ h
  omega

/-! ## The palette bound (12) -/

/-- The number of strings with length in `[a, b]` satisfying any predicate is
at most `∑_{i=a}^{b} k^i`. -/
theorem ncard_length_window_le [Fintype σ] (a b : ℕ) (p : List σ → Prop) :
    {y : List σ | a ≤ y.length ∧ y.length ≤ b ∧ p y}.ncard ≤
      ∑ i ∈ Finset.Icc a b, Fintype.card σ ^ i := by
  classical
  let S : Finset (List σ) := (Finset.Icc a b).biUnion fun i =>
    (Finset.univ : Finset (List.Vector σ i)).image List.Vector.toList
  have hsub : {y : List σ | a ≤ y.length ∧ y.length ≤ b ∧ p y} ⊆ ↑S := by
    intro y hy
    rw [Finset.mem_coe, Finset.mem_biUnion]
    exact ⟨y.length, Finset.mem_Icc.mpr ⟨hy.1, hy.2.1⟩,
      Finset.mem_image.mpr ⟨⟨y, rfl⟩, Finset.mem_univ _, rfl⟩⟩
  calc _ ≤ (↑S : Set (List σ)).ncard := Set.ncard_le_ncard hsub S.finite_toSet
    _ = S.card := Set.ncard_coe_finset S
    _ ≤ ∑ i ∈ Finset.Icc a b,
        ((Finset.univ : Finset (List.Vector σ i)).image List.Vector.toList).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ i ∈ Finset.Icc a b, Fintype.card σ ^ i :=
      Finset.sum_le_sum fun i _ =>
        Finset.card_image_le.trans (by rw [Finset.card_univ, card_vector])

theorem sum_Icc_zero_pow_le (a b : ℕ) : ∑ i ∈ Finset.Icc a b, (0 : ℕ) ^ i ≤ 1 := by
  calc ∑ i ∈ Finset.Icc a b, (0 : ℕ) ^ i ≤ ∑ i ∈ Finset.range (b + 1), (0 : ℕ) ^ i :=
        Finset.sum_le_sum_of_subset fun i hi => by
          rw [Finset.mem_Icc] at hi
          rw [Finset.mem_range]
          omega
    _ = 1 := by
      rw [Finset.sum_range_succ']
      simp

theorem sum_Icc_pow_le_two_mul {k : ℕ} (hk : 2 ≤ k) (a b : ℕ) :
    ∑ i ∈ Finset.Icc a b, k ^ i ≤ 2 * k ^ b := by
  calc ∑ i ∈ Finset.Icc a b, k ^ i ≤ ∑ i ∈ Finset.range (b + 1), k ^ i :=
        Finset.sum_le_sum_of_subset fun i hi => by
          rw [Finset.mem_Icc] at hi
          rw [Finset.mem_range]
          omega
    _ = ∑ i ∈ Finset.range b, k ^ i + k ^ b := Finset.sum_range_succ _ _
    _ ≤ 2 * k ^ b := by
      have := Nat.geomSum_lt hk (s := Finset.range b) (n := b)
        fun i hi => Finset.mem_range.mp hi
      omega

/-- Equation (12) and the line after (13): the robust color is at most
`max(8ℓ + 4, 8k^{2ℓ+1})`. For `k = 1` the four counts sum to at most `8ℓ + 3`;
for `k ≥ 2` each is at most `2k^{2ℓ+1}`; for `k = 0` the sum is at most 3. -/
theorem robustColorValue_le [Fintype σ] (ℓ : ℕ) (hℓ : 0 < ℓ) (L : Set (List σ))
    (x : List σ) : robustColorValue ℓ L x ≤ robustPaletteSize ℓ (Fintype.card σ) := by
  classical
  unfold robustColorValue robustPaletteSize
  split
  · have h1 : robustIsAccept ℓ L x ≤ ∑ i ∈ Finset.Icc 0 (2 * ℓ), Fintype.card σ ^ i := by
      unfold robustIsAccept
      refine le_trans (Set.ncard_le_ncard ?_ ?_)
        (ncard_length_window_le 0 (2 * ℓ) (fun y => x ++ y ∈ L))
      · intro y hy
        exact ⟨Nat.zero_le _, hy.1, hy.2⟩
      · exact (List.finite_length_le σ (2 * ℓ)).subset fun _ hy => hy.2.1
    have h2 : robustNextLive ℓ L x ≤ ∑ i ∈ Finset.Icc 1 (2 * ℓ + 1), Fintype.card σ ^ i :=
      ncard_length_window_le 1 (2 * ℓ + 1) (fun y => x ++ y ∈ Pref L)
    have h3 : shortAccept ℓ L ≤ ∑ i ∈ Finset.Icc 0 (2 * ℓ - 1), Fintype.card σ ^ i := by
      unfold shortAccept
      refine le_trans (Set.ncard_le_ncard ?_ ?_)
        (ncard_length_window_le 0 (2 * ℓ - 1) (fun y => y ∈ L))
      · intro y hy
        exact ⟨Nat.zero_le _, by have := hy.1; omega, hy.2⟩
      · exact (List.finite_length_le σ (2 * ℓ - 1)).subset fun _ hy => hy.2.1
    have h4 : shortPrefix ℓ L ≤ ∑ i ∈ Finset.Icc 0 (2 * ℓ), Fintype.card σ ^ i := by
      unfold shortPrefix
      refine le_trans (Set.ncard_le_ncard ?_ ?_)
        (ncard_length_window_le 0 (2 * ℓ) (fun y => y ∈ Pref L))
      · intro y hy
        exact ⟨Nat.zero_le _, hy.1, hy.2⟩
      · exact (List.finite_length_le σ (2 * ℓ)).subset fun _ hy => hy.2.1
    generalize Fintype.card σ = k at h1 h2 h3 h4 ⊢
    rcases Nat.lt_or_ge k 2 with hk | hk
    · rcases k with _ | _ | k
      · have := sum_Icc_zero_pow_le 0 (2 * ℓ)
        have := sum_Icc_zero_pow_le 1 (2 * ℓ + 1)
        have := sum_Icc_zero_pow_le 0 (2 * ℓ - 1)
        exact le_max_of_le_left (by omega)
      · simp only [zero_add, one_pow, ← Finset.card_eq_sum_ones, Nat.card_Icc] at h1 h2 h3 h4
        exact le_max_of_le_left (by omega)
      · omega
    · have e1 := sum_Icc_pow_le_two_mul hk 0 (2 * ℓ)
      have e2 := sum_Icc_pow_le_two_mul hk 1 (2 * ℓ + 1)
      have e3 := sum_Icc_pow_le_two_mul hk 0 (2 * ℓ - 1)
      have p1 : k ^ (2 * ℓ) ≤ k ^ (2 * ℓ + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have p3 : k ^ (2 * ℓ - 1) ≤ k ^ (2 * ℓ + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      exact le_max_of_le_right (by omega)
  · exact le_max_of_le_left (by omega)

/-- A strictly larger robust color value gives a different color of
`robustColoring`. -/
theorem robustColoring_ne_of_lt [Fintype σ] (ℓ : ℕ) (hℓ : 0 < ℓ) {L L' : Set (List σ)}
    {x : List σ} (h : robustColorValue ℓ L x < robustColorValue ℓ L' x) :
    robustColoring ℓ L x ≠ robustColoring ℓ L' x := by
  intro he
  have h1 := one_le_robustColorValue ℓ L x
  have h2 := robustColorValue_le ℓ hℓ L' x
  have hv := congrArg Fin.val he
  simp only [robustColoring] at hv
  rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)] at hv
  omega

/-! ## The cases of Lemma 9 -/

/-- Equation (14): equal `ShortAccept` forces agreement on strings shorter
than `2ℓ`. -/
theorem mem_of_shortAccept_le [Finite σ] (ℓ : ℕ) {L L' : Set (List σ)} (h : L ⊆ L')
    (he : shortAccept ℓ L' ≤ shortAccept ℓ L) {y : List σ} (hy : y.length < 2 * ℓ)
    (hyL' : y ∈ L') : y ∈ L := by
  by_contra hyL
  have hlt : shortAccept ℓ L < shortAccept ℓ L' :=
    Set.ncard_lt_ncard ⟨fun _ hz => ⟨hz.1, h hz.2⟩, fun hsub => hyL (hsub ⟨hy, hyL'⟩).2⟩
      ((List.finite_length_lt σ (2 * ℓ)).subset fun _ hz => hz.1)
  omega

/-- Equation (15): equal `ShortPrefix` forces agreement of the prefix sets on
strings of length at most `2ℓ`. -/
theorem mem_pref_of_shortPrefix_le [Finite σ] (ℓ : ℕ) {L L' : Set (List σ)} (h : L ⊆ L')
    (he : shortPrefix ℓ L' ≤ shortPrefix ℓ L) {y : List σ} (hy : y.length ≤ 2 * ℓ)
    (hyL' : y ∈ Pref L') : y ∈ Pref L := by
  by_contra hyL
  have hlt : shortPrefix ℓ L < shortPrefix ℓ L' :=
    Set.ncard_lt_ncard
      ⟨fun _ hz => ⟨hz.1, pref_subset_pref_of_subset h hz.2⟩,
        fun hsub => hyL (hsub ⟨hy, hyL'⟩).2⟩
      ((List.finite_length_le σ (2 * ℓ)).subset fun _ hz => hz.1)
  omega

/-- Subcase 2a's step: a suffix `y`, `|y| ≤ 2ℓ`, with `uy ∈ L' ∖ L` makes
`IsAccept` (8) at `u` strictly larger under `L'`. -/
theorem robustIsAccept_lt [Finite σ] (ℓ : ℕ) {L L' : Set (List σ)} (h : L ⊆ L')
    {u y : List σ} (hy : y.length ≤ 2 * ℓ) (hL : u ++ y ∉ L) (hL' : u ++ y ∈ L') :
    robustIsAccept ℓ L u < robustIsAccept ℓ L' u :=
  Set.ncard_lt_ncard ⟨fun _ hz => ⟨hz.1, h hz.2⟩, fun hsub => hL (hsub ⟨hy, hL'⟩).2⟩
    ((List.finite_length_le σ (2 * ℓ)).subset fun _ hz => hz.1)

/-- Subcase 2b's step: a suffix `y`, `1 ≤ |y| ≤ 2ℓ + 1`, with
`uy ∈ Pref(L') ∖ Pref(L)` makes `NextLive` (9) at `u` strictly larger under
`L'`. -/
theorem robustNextLive_lt [Finite σ] (ℓ : ℕ) {L L' : Set (List σ)} (h : L ⊆ L')
    {u y : List σ} (hy1 : 1 ≤ y.length) (hy2 : y.length ≤ 2 * ℓ + 1)
    (hL : u ++ y ∉ Pref L) (hL' : u ++ y ∈ Pref L') :
    robustNextLive ℓ L u < robustNextLive ℓ L' u :=
  Set.ncard_lt_ncard
    ⟨fun _ hz => ⟨hz.1, hz.2.1, pref_subset_pref_of_subset h hz.2.2⟩,
      fun hsub => hL (hsub ⟨hy1, hy2, hL'⟩).2.2⟩
    ((List.finite_length_le σ (2 * ℓ + 1)).subset fun _ hz => hz.2.1)

/-- Lemma 9, explicit form (pp. 17–18). -/
theorem robustColoring_distinguishes [Fintype σ] (ℓ : ℕ) (hℓ : 0 < ℓ) {L L' : Set (List σ)}
    (hL : L.Nonempty) (h : L ⊂ L') (hlong : ∃ x ∈ L, 2 * ℓ ≤ x.length) :
    ∃ x ∈ L, 2 * ℓ < traceDist (trace (robustColoring ℓ L) x) (trace (robustColoring ℓ L') x) := by
  have hsub : L ⊆ L' := h.1
  have tk : ∀ {x : List σ}, x ∈ L → ∀ p, x.take p ∈ Pref L := fun {x} hx p =>
    ⟨x.drop p, by simpa using hx⟩
  have fin : ∀ {x : List σ}, x ∈ L → ∀ a b : ℕ, b ≤ x.length → 2 * ℓ < b + 1 - a →
      (∀ p, a ≤ p → p ≤ b → robustColorValue ℓ L (x.take p) < robustColorValue ℓ L' (x.take p)) →
      ∃ x ∈ L, 2 * ℓ < traceDist (trace (robustColoring ℓ L) x)
        (trace (robustColoring ℓ L') x) := by
    intro x hx a b hb hab hd
    exact ⟨x, hx, lt_of_lt_of_le hab (le_traceDist_trace_of_window hb fun p h1 h2 =>
      robustColoring_ne_of_lt ℓ hℓ (hd p h1 h2))⟩
  by_cases hc : shortAccept ℓ L < shortAccept ℓ L' ∨ shortPrefix ℓ L < shortPrefix ℓ L'
  · obtain ⟨x, hx, hlen⟩ := hlong
    refine fin hx 0 x.length le_rfl (by omega) fun p _ hp => ?_
    exact robustColorValue_lt_of_lt ℓ hsub (tk hx p) (Or.inr (Or.inr hc))
  · push_neg at hc
    have hA : shortAccept ℓ L' ≤ shortAccept ℓ L := hc.1
    have hP : shortPrefix ℓ L' ≤ shortPrefix ℓ L := hc.2
    obtain ⟨z, hz', hzL⟩ := Set.exists_of_ssubset h
    have hzlen : 2 * ℓ ≤ z.length := by
      by_contra hlt
      exact hzL (mem_of_shortAccept_le ℓ hsub hA (by omega) hz')
    by_cases hz : z ∈ Pref L
    · obtain ⟨t, ht⟩ := hz
      refine fin ht (z.length - 2 * ℓ) z.length (by simp) (by omega) fun p h1 h2 => ?_
      have hpz : p ≤ z.length := h2
      have hxt : (z ++ t).take p = z.take p := List.take_append_of_le_length hpz
      rw [hxt]
      have hu : z.take p ∈ Pref L := by rw [← hxt]; exact tk ht p
      refine robustColorValue_lt_of_lt ℓ hsub hu (Or.inl ?_)
      refine robustIsAccept_lt ℓ hsub (y := z.drop p) (by simp; omega) ?_ ?_ <;>
        simpa using ‹_›
    · obtain ⟨w, a, t, rfl, hw, ha⟩ := exists_maximal_pref_prefix (nil_mem_pref hL) hz
      have ha' : w ++ [a] ∈ Pref L' := ⟨t, by simpa using hz'⟩
      have hwlen : 2 * ℓ ≤ w.length := by
        by_contra hlt
        exact ha (mem_pref_of_shortPrefix_le ℓ hsub hP (by simp; omega) ha')
      obtain ⟨y, hy⟩ := hw
      refine fin hy (w.length - 2 * ℓ) w.length (by simp) (by omega) fun p h1 h2 => ?_
      have hpz : p ≤ w.length := h2
      have hxt : (w ++ y).take p = w.take p := List.take_append_of_le_length hpz
      rw [hxt]
      have hu : w.take p ∈ Pref L := by rw [← hxt]; exact tk hy p
      refine robustColorValue_lt_of_lt ℓ hsub hu (Or.inr (Or.inl ?_))
      have hsplit : w.take p ++ (w.drop p ++ [a]) = w ++ [a] := by
        rw [← List.append_assoc, List.take_append_drop]
      refine robustNextLive_lt ℓ hsub (y := w.drop p ++ [a]) (by simp) (by simp; omega) ?_ ?_
      · rw [hsplit]; exact ha
      · rw [hsplit]; exact ha'

/-- Section 3.1 (p. 11): the robust coloring satisfies the corrupted-trace
tell-tale condition for every countable collection. The tell-tale of `F i` is
one string of length `≥ 2ℓ` if there is one (Lemma 9 handles sublanguages
containing it), and all of `F i` otherwise (then `F i` is finite). -/
theorem robustColoring_corruptedCondition [Fintype σ] (ℓ : ℕ) (hℓ : 0 < ℓ)
    (F : Generic.LanguageFamily (List σ)) :
    CorruptedTraceTellTaleCondition ℓ F (robustColoring ℓ) := by
  classical
  intro i
  by_cases hlong : ∃ x ∈ F i, 2 * ℓ ≤ x.length
  · obtain ⟨x, hx, hlen⟩ := hlong
    refine ⟨{x}, by simpa using hx, fun j hj => ?_⟩
    by_cases hxj : x ∈ F j
    · exact Or.inr (robustColoring_distinguishes ℓ hℓ ⟨x, hxj⟩ hj ⟨x, hxj, hlen⟩)
    · exact Or.inl fun hsub => hxj (hsub (by simp))
  · push_neg at hlong
    have hfin : (F i).Finite := GenLimit.Support.StringLanguages.finite_of_forall_length_lt hlong
    refine ⟨hfin.toFinset, by simp, fun j hj => Or.inl fun hsub => hj.2 ?_⟩
    simpa using hsub

end GenLimit.SuccinctTraces
