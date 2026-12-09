import GenLimit.Paper36_SuccinctTraces.Examples
import GenLimit.Support.Stabilization
import Mathlib.Data.Set.Finite.List
import Mathlib.Computability.MyhillNerode

/-!
# P36 proofs: basic facts

* A color trace as a list indexed by prefix length.
* The trace distance `traceDist`: cons rule, symmetry, triangle inequality on
  equal lengths, and upper and lower bounds for traces that agree from some
  prefix length on or disagree on a window of prefix lengths.
* Long strings in infinite languages over a finite alphabet.
* The least-index learner and its convergence criterion (Angluin's argument,
  reused by Remark 10 and by the corrupted-trace learner).
-/

namespace GenLimit.SuccinctTraces

open GenLimit.Generic

variable {σ P : Type}

/-! ## Traces as lists indexed by prefix length -/

theorem inits_eq_map_take (x : List σ) :
    x.inits = (List.range (x.length + 1)).map (fun p => x.take p) := by
  apply List.ext_getElem
  · simp [List.length_inits]
  · intro n h₁ h₂
    simp [List.getElem_inits]

theorem trace_eq_map_take (c : List σ → P) (x : List σ) :
    trace c x = (List.range (x.length + 1)).map (fun p => c (x.take p)) := by
  rw [trace, inits_eq_map_take, List.map_map]
  rfl

theorem length_trace (c : List σ → P) (x : List σ) : (trace c x).length = x.length + 1 := by
  simp [trace, List.length_inits]

/-- Traces that differ at one prefix differ. -/
theorem trace_ne_of_prefix {c c' : List σ → P} {w x : List σ} (hw : w <+: x)
    (h : c w ≠ c' w) : trace c x ≠ trace c' x := by
  intro he
  exact h ((List.map_inj_left.mp he) w ((List.mem_inits w x).mpr hw))

/-! ## The trace distance -/

theorem traceDist_nil_left (b : List P) : traceDist [] b = 0 := by
  simp [traceDist]

open Classical in
theorem traceDist_cons (x y : P) (a b : List P) :
    traceDist (x :: a) (y :: b) = traceDist a b + if x = y then 0 else 1 := by
  by_cases h : x = y
  · simp [traceDist, h]
  · simp [traceDist, h]

theorem traceDist_le_length (a b : List P) : traceDist a b ≤ a.length := by
  unfold traceDist
  exact (List.length_filter_le _ _).trans (by simp)

theorem traceDist_nil_right (a : List P) : traceDist a [] = 0 := by
  simp [traceDist]

theorem traceDist_comm (a b : List P) : traceDist a b = traceDist b a := by
  induction a generalizing b with
  | nil => rw [traceDist_nil_left, traceDist_nil_right]
  | cons x a ih =>
    cases b with
    | nil => rw [traceDist_nil_left, traceDist_nil_right]
    | cons y b =>
      rw [traceDist_cons, traceDist_cons, ih b]
      by_cases h : x = y
      · simp [h]
      · simp [h, Ne.symm h]

open Classical in
/-- The triangle inequality for traces of equal length. -/
theorem traceDist_triangle {a b c : List P} (hab : a.length = b.length)
    (hbc : b.length = c.length) : traceDist a c ≤ traceDist a b + traceDist b c := by
  induction a generalizing b c with
  | nil => simp [traceDist_nil_left]
  | cons x a ih =>
    cases b with
    | nil => simp at hab
    | cons y b =>
      cases c with
      | nil => simp at hbc
      | cons z c =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hab hbc
        rw [traceDist_cons, traceDist_cons, traceDist_cons]
        have := ih hab hbc
        have key : (if x = z then 0 else 1) ≤ (if x = y then 0 else 1) + (if y = z then 0 else 1) := by
          by_cases hxy : x = y
          · subst hxy; simp
          · split_ifs <;> omega
        omega

/-- The trace distance of concatenations of equal-length lists adds up. -/
theorem traceDist_append {a b c d : List P} (h : a.length = c.length) :
    traceDist (a ++ b) (c ++ d) = traceDist a c + traceDist b d := by
  unfold traceDist
  rw [List.zip_append h, List.filter_append, List.length_append]

open Classical in
theorem traceDist_map_range_succ (F G : ℕ → P) (m : ℕ) :
    traceDist ((List.range (m + 1)).map F) ((List.range (m + 1)).map G) =
      traceDist ((List.range m).map F) ((List.range m).map G) + if F m = G m then 0 else 1 := by
  rw [List.range_succ, List.map_append, List.map_append, traceDist_append (by simp)]
  simp only [List.map_cons, List.map_nil]
  rw [traceDist_cons, traceDist_nil_left, zero_add]

theorem traceDist_map_range_le_of_agree {F G : ℕ → P} {n : ℕ} :
    ∀ m, (∀ p, n ≤ p → p < m → F p = G p) →
      traceDist ((List.range m).map F) ((List.range m).map G) ≤ n := by
  intro m
  induction m with
  | zero => intro _; simp [traceDist_nil_left]
  | succ m ih =>
    intro h
    rw [traceDist_map_range_succ]
    by_cases hm : m < n
    · have := traceDist_le_length ((List.range m).map F) ((List.range m).map G)
      simp only [List.length_map, List.length_range] at this
      split <;> omega
    · rw [if_pos (h m (by omega) (by omega))]
      exact ih fun p hp hpm => h p hp (by omega)

theorem traceDist_map_range_mono (F G : ℕ → P) {m m' : ℕ} (hm : m ≤ m') :
    traceDist ((List.range m).map F) ((List.range m).map G) ≤
      traceDist ((List.range m').map F) ((List.range m').map G) := by
  induction m', hm using Nat.le_induction with
  | base => exact le_rfl
  | succ m' _ ih => rw [traceDist_map_range_succ]; omega

theorem le_traceDist_map_range_of_window {F G : ℕ → P} {a b : ℕ}
    (h : ∀ p, a ≤ p → p ≤ b → F p ≠ G p) :
    ∀ m, m ≤ b + 1 → m - a ≤ traceDist ((List.range m).map F) ((List.range m).map G) := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    rw [traceDist_map_range_succ]
    have := ih (by omega)
    by_cases ha : a ≤ m
    · rw [if_neg (h m ha (by omega))]
      omega
    · omega

/-- Traces that agree at every prefix of length at least `n` are at distance
at most `n`. -/
theorem traceDist_trace_le_of_agree {f g : List σ → P} {x : List σ} {n : ℕ}
    (h : ∀ p, n ≤ p → p ≤ x.length → f (x.take p) = g (x.take p)) :
    traceDist (trace f x) (trace g x) ≤ n := by
  rw [trace_eq_map_take, trace_eq_map_take]
  exact traceDist_map_range_le_of_agree _ fun p hnp hp => h p hnp (by omega)

/-- Traces that disagree at every prefix length in the window `[a, b]`,
`b ≤ |x|`, are at distance at least `b + 1 - a`. -/
theorem le_traceDist_trace_of_window {f g : List σ → P} {x : List σ} {a b : ℕ}
    (hb : b ≤ x.length) (h : ∀ p, a ≤ p → p ≤ b → f (x.take p) ≠ g (x.take p)) :
    b + 1 - a ≤ traceDist (trace f x) (trace g x) := by
  rw [trace_eq_map_take, trace_eq_map_take]
  exact (le_traceDist_map_range_of_window h (b + 1) le_rfl).trans
    (traceDist_map_range_mono _ _ (by omega))

/-! ## Long strings -/

/-- An infinite language over a finite alphabet has strings of every length
bound. -/
theorem exists_mem_length_ge [Finite σ] {L : Set (List σ)} (hL : L.Infinite) (n : ℕ) :
    ∃ x ∈ L, n ≤ x.length := by
  by_contra h
  push_neg at h
  exact hL ((List.finite_length_lt σ n).subset fun x hx => h x hx)

/-- A language of strings shorter than `n` over a finite alphabet is finite. -/
theorem finite_of_forall_length_lt [Finite σ] {L : Set (List σ)} {n : ℕ}
    (h : ∀ x ∈ L, x.length < n) : L.Finite :=
  (List.finite_length_lt σ n).subset fun x hx => h x hx

/-! ## Languages decided by a bounded prefix -/

/-- A string `s` of length `n` is a prefix of `x` iff the first `n` letters of
`x` are `s`. -/
theorem prefix_iff_take_eq {s x : List σ} {n : ℕ} (hs : s.length = n) :
    s <+: x ↔ x.take n = s := by
  subst hs
  constructor
  · intro h
    exact (List.prefix_iff_eq_take.mp h).symm
  · intro h
    rw [← h]
    exact List.take_prefix _ _

/-- If membership in `L` depends only on the first `n` letters, `L` has
finitely many left quotients (over a finite alphabet): the quotient by `u`
equals the quotient by the first `n` letters of `u`. -/
theorem finite_range_leftQuotient_of_take [Finite σ] {L : Set (List σ)} {n : ℕ}
    (h : ∀ x y : List σ, x.take n = y.take n → (x ∈ L ↔ y ∈ L)) :
    (Set.range (Language.leftQuotient L)).Finite := by
  apply ((List.finite_length_le σ n).image (Language.leftQuotient L)).subset
  rintro _ ⟨u, rfl⟩
  by_cases hu : u.length ≤ n
  · exact ⟨u, hu, rfl⟩
  · refine ⟨u.take n, by simp, ?_⟩
    apply Set.ext
    intro y
    show u.take n ++ y ∈ L ↔ u ++ y ∈ L
    apply h
    have h1 : n ≤ (u.take n).length := by simp; omega
    rw [List.take_append_of_le_length h1, List.take_append_of_le_length (by omega),
      List.take_take, min_self]

/-- A language decided by its first `n` letters is regular. -/
theorem isRegular_of_take [Finite σ] {L : Set (List σ)} {n : ℕ}
    (h : ∀ x y : List σ, x.take n = y.take n → (x ∈ L ↔ y ∈ L)) : Language.IsRegular L :=
  Language.IsRegular.of_finite_range_leftQuotient (finite_range_leftQuotient_of_take h)

/-! ## Presentations -/

theorem mem_of_presents {α : Type} {x : Generic.Stream α} {K : Set α}
    (hx : Generic.Presents x K) (n : ℕ) : x n ∈ K := by
  have hx' : Set.range x = K := hx
  exact hx' ▸ Set.mem_range_self n

theorem exists_eq_of_presents {α : Type} {x : Generic.Stream α} {K : Set α}
    (hx : Generic.Presents x K) {y : α} (hy : y ∈ K) : ∃ n, x n = y := by
  have hx' : Set.range x = K := hx
  rw [← hx'] at hy
  exact hy

/-- Every element of `K` eventually appears in a presentation of `K`. -/
theorem eventually_mem_textPrefix {α : Type} {x : Generic.Stream α} {K : Set α}
    (hx : Generic.Presents x K) {y : α} (hy : y ∈ K) :
    ∃ T, ∀ t, T ≤ t → y ∈ textPrefix x t := by
  obtain ⟨n, rfl⟩ := exists_eq_of_presents hx hy
  exact ⟨n + 1, fun t ht => mem_textPrefix_iff.mpr ⟨n, by omega, rfl⟩⟩

/-- Every finite subset of `K` eventually appears in a presentation of `K`. -/
theorem eventually_finset_subset_textPrefix {α : Type} {x : Generic.Stream α} {K : Set α}
    (hx : Generic.Presents x K) {T : Finset α} (hT : (↑T : Set α) ⊆ K) :
    ∃ N, ∀ t, N ≤ t → ∀ y ∈ T, y ∈ textPrefix x t := by
  classical
  choose! N hN using fun y (hy : y ∈ K) => eventually_mem_textPrefix hx hy
  exact ⟨T.sup N, fun t ht y hy => hN y (hT hy) t ((Finset.le_sup hy).trans ht)⟩

/-- The least index of the language `F z`. -/
theorem exists_least_index (F : Generic.LanguageFamily (List σ)) (z : ℕ) :
    ∃ z₀, F z₀ = F z ∧ ∀ j, j < z₀ → F j ≠ F z := by
  classical
  exact ⟨Nat.find (⟨z, rfl⟩ : ∃ j, F j = F z), Nat.find_spec (⟨z, rfl⟩ : ∃ j, F j = F z),
    fun j hj => Nat.find_min (⟨z, rfl⟩ : ∃ j, F j = F z) hj⟩

/-! ## Least-index learners -/

/-- The least index passing the test `C h`, or `0` if none passes. -/
noncomputable def leastPassing {H : Type} (C : H → ℕ → Prop) (h : H) : ℕ := by
  classical
  exact if hh : ∃ i, C h i then Nat.find hh else 0

/-- If the index `z` eventually always passes and every smaller index eventually
always fails, the least passing index is eventually `z`. -/
theorem eventually_leastPassing_eq {H : Type} {C : H → ℕ → Prop} (hist : ℕ → H) {z : ℕ}
    (hz : ∃ T, ∀ t, T ≤ t → C (hist t) z)
    (hlt : ∀ j, j < z → ∃ T, ∀ t, T ≤ t → ¬ C (hist t) j) :
    ∃ T, ∀ t, T ≤ t → leastPassing C (hist t) = z := by
  classical
  obtain ⟨T₁, h₁⟩ := hz
  obtain ⟨T₂, h₂⟩ := GenLimit.Support.eventually_forall_lt hlt
  refine ⟨max T₁ T₂, fun t ht => ?_⟩
  have hz' : C (hist t) z := h₁ t (le_of_max_le_left ht)
  have hex : ∃ i, C (hist t) i := ⟨z, hz'⟩
  unfold leastPassing
  rw [dif_pos hex]
  apply le_antisymm (Nat.find_min' hex hz')
  by_contra hcon
  push_neg at hcon
  exact h₂ t (le_of_max_le_right ht) _ hcon (Nat.find_spec hex)

end GenLimit.SuccinctTraces
