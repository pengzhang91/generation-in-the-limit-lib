import GenLimit.Paper36_SuccinctTraces.Proofs.Basic

/-!
# P36 proofs: least-index learners (Remark 10, corrupted traces)

The algorithm of Theorem 1's proof (pp. 15–16): output the least index `i`
whose language contains every observed string, whose tell-tale has been
observed, and whose traces match the observed ones. Remark 10: the analysis
only uses tell-tales against proper sublanguages with larger index. Section
3.1 (p. 10): with `ℓ`-corrupted traces, "traces match" becomes "every observed
trace is within distance `ℓ`", and the tell-tale condition asks for distance
more than `2ℓ`.
-/

namespace GenLimit.SuccinctTraces

open GenLimit.Generic

variable {σ P : Type}

/-- The test of Theorem 1's algorithm for index `i` on the history `h`, with
tell-tales `T`: every observed string lies in `F i` and carries the trace of
`c_{F i}`, and every string of `T i` has been observed. -/
def exactCandidate (F : Generic.LanguageFamily (List σ)) (c : ColoringScheme σ P)
    (T : ℕ → Finset (List σ)) (h : List (List σ × List P)) (i : ℕ) : Prop :=
  (∀ p ∈ h, p.1 ∈ F i ∧ p.2 = trace (c (F i)) p.1) ∧ ∀ y ∈ T i, ∃ p ∈ h, p.1 = y

/-- The test of the corrupted-trace algorithm (Section 3.1): every observed
string lies in `F i` and its observed trace is within distance `ℓ` of the trace
of `c_{F i}`, and every string of `T i` has been observed. -/
def corruptedCandidate (ℓ : ℕ) (F : Generic.LanguageFamily (List σ)) (c : ColoringScheme σ P)
    (T : ℕ → Finset (List σ)) (h : List (List σ × List P)) (i : ℕ) : Prop :=
  (∀ p ∈ h, p.1 ∈ F i ∧ traceDist p.2 (trace (c (F i)) p.1) ≤ ℓ) ∧
    ∀ y ∈ T i, ∃ p ∈ h, p.1 = y

/-- Remark 10 (p. 16): the index-ordered tell-tale condition suffices; the
least-index learner `LeastPassing.leastPassing (exactCandidate F c T)` converges to the least
index of the target. -/
theorem identifiable_of_laterCondition (F : Generic.LanguageFamily (List σ))
    (c : ColoringScheme σ P) (h : LaterTraceTellTaleCondition F c) :
    IdentifiableWithTraces F c := by
  classical
  choose T hT hT' using h
  refine ⟨GenLimit.Support.LeastPassing.leastPassing (exactCandidate F c T), fun z x hx => ?_⟩
  obtain ⟨z₀, hz₀, hmin⟩ := exists_least_index F z
  have hxz₀ : ∀ n, x n ∈ F z₀ := fun n => by rw [hz₀]; exact mem_of_presents hx n
  have hmemp : ∀ n t, n < t → annotate (c (F z)) (x n) ∈
      textPrefix (annotatedStream (c (F z)) x) t :=
    fun n t hnt => mem_textPrefix_iff.mpr ⟨n, hnt, rfl⟩
  have key := GenLimit.Support.LeastPassing.eventually_leastPassing_eq (C := exactCandidate F c T)
    (fun t => textPrefix (annotatedStream (c (F z)) x) t) (z := z₀)
  refine (fun hA hB => ?_) (?_ : ∃ T', ∀ t, T' ≤ t → exactCandidate F c T
      (textPrefix (annotatedStream (c (F z)) x) t) z₀)
    (?_ : ∀ j, j < z₀ → ∃ T', ∀ t, T' ≤ t → ¬ exactCandidate F c T
      (textPrefix (annotatedStream (c (F z)) x) t) j)
  · obtain ⟨N, hN⟩ := key hA hB
    exact ⟨N, fun t ht => by rw [hN t ht, hz₀]⟩
  · obtain ⟨N, hN⟩ := eventually_finset_subset_textPrefix hx (T := T z₀)
      (by rw [← hz₀]; exact hT z₀)
    refine ⟨N, fun t ht => ⟨fun p hp => ?_, fun y hy => ?_⟩⟩
    · obtain ⟨n, -, rfl⟩ := mem_textPrefix_iff.mp hp
      exact ⟨hxz₀ n, by simp [annotatedStream, annotate, hz₀]⟩
    · obtain ⟨n, hn, rfl⟩ := mem_textPrefix_iff.mp (hN t ht y hy)
      exact ⟨_, hmemp n t hn, rfl⟩
  · intro j hj
    by_cases hsup : F z ⊆ F j
    · have hss : F z₀ ⊂ F j := by
        rw [hz₀]
        exact HasSubset.Subset.ssubset_of_ne hsup (Ne.symm (hmin j hj))
      rcases hT' j z₀ hj hss with hn | ⟨y, hy, hdiff⟩
      · refine ⟨0, fun t _ hC => hn fun y hyT => ?_⟩
        obtain ⟨p, hp, rfl⟩ := hC.2 y hyT
        obtain ⟨n, -, rfl⟩ := mem_textPrefix_iff.mp hp
        exact hxz₀ n
      · obtain ⟨n, rfl⟩ := exists_eq_of_presents hx (by rw [← hz₀]; exact hy)
        refine ⟨n + 1, fun t ht hC => hdiff ?_⟩
        have := (hC.1 _ (hmemp n t (by omega))).2
        rw [hz₀]
        exact this
    · obtain ⟨y, hyz, hyj⟩ := Set.not_subset.mp hsup
      obtain ⟨n, rfl⟩ := exists_eq_of_presents hx hyz
      exact ⟨n + 1, fun t ht hC => hyj (hC.1 _ (hmemp n t (by omega))).1⟩

/-- Section 3.1 (p. 10): finite tell-tales with trace distance more than `2ℓ`
give identification from `ℓ`-corrupted traces, by the least-index learner
`LeastPassing.leastPassing (corruptedCandidate ℓ F c T)` and the triangle inequality. -/
theorem corruptedIdentifiable_of_condition (ℓ : ℕ) (F : Generic.LanguageFamily (List σ))
    (c : ColoringScheme σ P) (h : CorruptedTraceTellTaleCondition ℓ F c) :
    IdentifiableWithCorruptedTraces ℓ F c := by
  classical
  choose T hT hT' using h
  refine ⟨GenLimit.Support.LeastPassing.leastPassing (corruptedCandidate ℓ F c T), fun z s hs => ?_⟩
  obtain ⟨hpres, hlen⟩ := hs
  obtain ⟨z₀, hz₀, hmin⟩ := exists_least_index F z
  have hsz₀ : ∀ n, (s n).1 ∈ F z₀ := fun n => by rw [hz₀]; exact mem_of_presents hpres n
  have hmemp : ∀ n t, n < t → s n ∈ textPrefix s t :=
    fun n t hnt => mem_textPrefix_iff.mpr ⟨n, hnt, rfl⟩
  have key := GenLimit.Support.LeastPassing.eventually_leastPassing_eq (C := corruptedCandidate ℓ F c T)
    (fun t => textPrefix s t) (z := z₀)
  refine (fun hA hB => ?_) (?_ : ∃ T', ∀ t, T' ≤ t → corruptedCandidate ℓ F c T
      (textPrefix s t) z₀)
    (?_ : ∀ j, j < z₀ → ∃ T', ∀ t, T' ≤ t → ¬ corruptedCandidate ℓ F c T (textPrefix s t) j)
  · obtain ⟨N, hN⟩ := key hA hB
    exact ⟨N, fun t ht => by rw [hN t ht, hz₀]⟩
  · obtain ⟨N, hN⟩ := eventually_finset_subset_textPrefix hpres (T := T z₀)
      (by rw [← hz₀]; exact hT z₀)
    refine ⟨N, fun t ht => ⟨fun p hp => ?_, fun y hy => ?_⟩⟩
    · obtain ⟨n, -, rfl⟩ := mem_textPrefix_iff.mp hp
      exact ⟨hsz₀ n, by rw [hz₀]; exact (hlen n).2⟩
    · obtain ⟨n, hn, rfl⟩ := mem_textPrefix_iff.mp (hN t ht y hy)
      exact ⟨_, hmemp n t hn, rfl⟩
  · intro j hj
    by_cases hsup : F z ⊆ F j
    · have hss : F z₀ ⊂ F j := by
        rw [hz₀]
        exact HasSubset.Subset.ssubset_of_ne hsup (Ne.symm (hmin j hj))
      rcases hT' j z₀ hss with hn | ⟨y, hy, hdiff⟩
      · refine ⟨0, fun t _ hC => hn fun y hyT => ?_⟩
        obtain ⟨p, hp, rfl⟩ := hC.2 y hyT
        obtain ⟨n, -, rfl⟩ := mem_textPrefix_iff.mp hp
        exact hsz₀ n
      · obtain ⟨n, hn⟩ := exists_eq_of_presents hpres (by rw [← hz₀]; exact hy)
        refine ⟨n + 1, fun t ht hC => ?_⟩
        have hj' := (hC.1 _ (hmemp n t (by omega))).2
        have hK := (hlen n).2
        have hl := (hlen n).1
        rw [hn] at hj' hK hl
        rw [hz₀] at hdiff
        have htri := traceDist_triangle (a := trace (c (F z)) y) (b := (s n).2)
          (c := trace (c (F j)) y) (by rw [length_trace, hl]) (by rw [hl, length_trace])
        rw [traceDist_comm (trace (c (F z)) y) (s n).2] at htri
        omega
    · obtain ⟨y, hyz, hyj⟩ := Set.not_subset.mp hsup
      obtain ⟨n, hn⟩ := exists_eq_of_presents hpres hyz
      refine ⟨n + 1, fun t ht hC => hyj ?_⟩
      have := (hC.1 _ (hmemp n t (by omega))).1
      rwa [hn] at this

end GenLimit.SuccinctTraces
