import GenLimit.Paper36_SuccinctTraces.Examples
import GenLimit.Support.LeastCandidate
import GenLimit.Support.LeastPassingIndex
import GenLimit.Support.Presentations
import GenLimit.Support.StringLanguages
import Mathlib.Data.Set.Finite.List
import Mathlib.Computability.MyhillNerode

/-!
# P36 proofs: basic facts

* A color trace as a list indexed by prefix length.
* The trace distance `traceDist`: cons rule, symmetry, triangle inequality on
  equal lengths, and upper and lower bounds for traces that agree from some
  prefix length on or disagree on a window of prefix lengths.
* Presentations and the least index of a language, through the library's
  `Generic.streamIn_of_presents`, `Generic.eventually_mem_sample_of_presents`
  and `Support.leastEquivalentIndex`.

General facts on string languages (prefixes as initial segments, long strings,
languages decided by a bounded prefix) are in `GenLimit.Support.StringLanguages`;
the least-index learner's convergence criterion (Angluin's argument, reused by
Remark 10 and by the corrupted-trace learner) is
`GenLimit.Support.LeastPassing.eventually_leastPassing_eq`.
-/

namespace GenLimit.SuccinctTraces

open GenLimit.Generic

variable {σ P : Type}

/-! ## Traces as lists indexed by prefix length -/

theorem trace_eq_map_take (c : List σ → P) (x : List σ) :
    trace c x = (List.range (x.length + 1)).map (fun p => c (x.take p)) := by
  rw [trace, GenLimit.Support.StringLanguages.inits_eq_map_take, List.map_map]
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

/-! ## Presentations -/

theorem mem_of_presents {α : Type} {x : Generic.Stream α} {K : Set α}
    (hx : Generic.Presents x K) (n : ℕ) : x n ∈ K :=
  Generic.streamIn_of_presents hx (Set.mem_range_self n)

theorem exists_eq_of_presents {α : Type} {x : Generic.Stream α} {K : Set α}
    (hx : Generic.Presents x K) {y : α} (hy : y ∈ K) : ∃ n, x n = y := by
  have hx' : Set.range x = K := hx
  rw [← hx'] at hy
  exact hy

/-- Every element of `K` eventually appears in a presentation of `K`. -/
theorem eventually_mem_textPrefix {α : Type} {x : Generic.Stream α} {K : Set α}
    (hx : Generic.Presents x K) {y : α} (hy : y ∈ K) :
    ∃ T, ∀ t, T ≤ t → y ∈ textPrefix x t := by
  obtain ⟨T, hT⟩ := Generic.eventually_mem_sample_of_presents hx hy
  exact ⟨T, fun t ht => mem_textPrefix_iff.mpr (Generic.mem_sample_iff.mp (hT t ht))⟩

/-- Every finite subset of `K` eventually appears in a presentation of `K`. -/
theorem eventually_finset_subset_textPrefix {α : Type} {x : Generic.Stream α} {K : Set α}
    (hx : Generic.Presents x K) {T : Finset α} (hT : (↑T : Set α) ⊆ K) :
    ∃ N, ∀ t, N ≤ t → ∀ y ∈ T, y ∈ textPrefix x t := by
  obtain ⟨N, hN⟩ := GenLimit.Support.finite_eventually_subset_sample hx T hT
  exact ⟨N, fun t ht y hy => mem_textPrefix_iff.mpr (Generic.mem_sample_iff.mp (hN t ht hy))⟩

/-- The least index of the language `F z` (the library's
`Support.leastEquivalentIndex`). -/
theorem exists_least_index (F : Generic.LanguageFamily (List σ)) (z : ℕ) :
    ∃ z₀, F z₀ = F z ∧ ∀ j, j < z₀ → F j ≠ F z :=
  ⟨GenLimit.Support.leastEquivalentIndex F z, GenLimit.Support.leastEquivalentIndex_spec F z,
    fun _ hj => GenLimit.Support.leastEquivalentIndex_ne_of_lt F z hj⟩

end GenLimit.SuccinctTraces
