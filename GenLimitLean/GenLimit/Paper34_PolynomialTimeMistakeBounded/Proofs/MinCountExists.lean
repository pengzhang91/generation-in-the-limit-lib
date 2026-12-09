import GenLimit.Paper34_PolynomialTimeMistakeBounded.Proofs.Plays

/-!
# Paper 34 proofs: a generator that follows the rule of Theorem 11

Source: Jimenez, Kozachinskiy, Opazo, arXiv:2606.16077v3, pp. 8-9.

The rule of Theorem 11 refers to the counters of earlier outputs, so the
generator is defined by recursion on the length of the history: the counter of
`w` at a history `h` counts the earlier crucial prefixes of `h` on which the
generator itself output `w`.
-/

namespace GenLimit.PolynomialTimeMistakeBounded.Proofs

open GenLimit.Generic GenLimit.PolynomialTimeMistakeBounded

variable {n : ℕ}

open Classical in
/-- The generator following the rule of Theorem 11. -/
noncomputable def minCountGen (n : ℕ) : ∀ t : ℕ, (Fin t → Word n) → Word n
  | t, h =>
    if _h1 : ∃ s ∈ sequenceSample h, ∃ y, s ≤ y ∧ y ∉ sequenceSample h then
      Classical.epsilon fun y => y ∉ sequenceSample h ∧ ∃ s ∈ sequenceSample h, s ≤ y
    else if _h2 : UpClosedSample (sequenceSample h) ∧ ∃ y, y ∉ sequenceSample h then
      Classical.epsilon fun w =>
        Maximal (fun y => y ∉ sequenceSample h) w ∧
          ∀ w', Maximal (fun y => y ∉ sequenceSample h) w' →
            (Finset.univ.filter fun j : Fin t =>
                UpClosedSample (sequenceSample (fun i : Fin j.1 => h (Fin.castLE j.2.le i))) ∧
                  minCountGen n j.1 (fun i : Fin j.1 => h (Fin.castLE j.2.le i)) = w).card ≤
              (Finset.univ.filter fun j : Fin t =>
                UpClosedSample (sequenceSample (fun i : Fin j.1 => h (Fin.castLE j.2.le i))) ∧
                  minCountGen n j.1 (fun i : Fin j.1 => h (Fin.castLE j.2.le i)) = w').card
    else fun _ => false
termination_by t => t
decreasing_by all_goals exact Fin.is_lt _

theorem minCountGen_unfold (t : ℕ) (h : Fin t → Word n) : minCountGen n t h = by
    classical
    exact if _h1 : ∃ s ∈ sequenceSample h, ∃ y, s ≤ y ∧ y ∉ sequenceSample h then
      Classical.epsilon fun y => y ∉ sequenceSample h ∧ ∃ s ∈ sequenceSample h, s ≤ y
    else if _h2 : UpClosedSample (sequenceSample h) ∧ ∃ y, y ∉ sequenceSample h then
      Classical.epsilon fun w =>
        Maximal (fun y => y ∉ sequenceSample h) w ∧
          ∀ w', Maximal (fun y => y ∉ sequenceSample h) w' →
            (Finset.univ.filter fun j : Fin t =>
                UpClosedSample (sequenceSample (fun i : Fin j.1 => h (Fin.castLE j.2.le i))) ∧
                  minCountGen n j.1 (fun i : Fin j.1 => h (Fin.castLE j.2.le i)) = w).card ≤
              (Finset.univ.filter fun j : Fin t =>
                UpClosedSample (sequenceSample (fun i : Fin j.1 => h (Fin.castLE j.2.le i))) ∧
                  minCountGen n j.1 (fun i : Fin j.1 => h (Fin.castLE j.2.le i)) = w').card
    else fun _ => false := by
  rw [minCountGen]

open Classical in
theorem minCountGen_cnt (x : Generic.Stream (Word n)) (t : ℕ) (w : Word n) :
    (Finset.univ.filter fun j : Fin t =>
        UpClosedSample (sequenceSample (fun i : Fin j.1 => (fun i : Fin t => x i) (Fin.castLE j.2.le i))) ∧
          minCountGen n j.1 (fun i : Fin j.1 => (fun i : Fin t => x i) (Fin.castLE j.2.le i)) = w).card
      = crucialUses (minCountGen n) x t w := by
  unfold crucialUses
  change (Finset.univ.filter fun j : Fin t =>
      UpClosedSample (sequenceSample (fun i : Fin j.1 => x i)) ∧
        minCountGen n j.1 (fun i : Fin j.1 => x i) = w).card = _
  apply Finset.card_bij (fun j _ => j.1)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hj ⊢
    rw [sequenceSample_prefix] at hj
    exact ⟨j.2, hj⟩
  · intro a _ b _ h
    exact Fin.ext h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    refine ⟨⟨j, hj.1⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [sequenceSample_prefix]
    exact hj.2

/-- The generator `minCountGen` follows the rule of Theorem 11. -/
theorem minCountGen_rule : MinCountRule (minCountGen n) := by
  classical
  intro x t
  have hout : output (minCountGen n) x t = minCountGen n t (fun i : Fin t => x i) := rfl
  have hS : sequenceSample (fun i : Fin t => x i) = sample x t := sequenceSample_prefix x t
  have hu := minCountGen_unfold t (fun i : Fin t => x i)
  rw [hS] at hu
  constructor
  · rintro ⟨s, hs, y, hsy, hy⟩
    have h1 : ∃ s ∈ sample x t, ∃ y, s ≤ y ∧ y ∉ sample x t := ⟨s, hs, y, hsy, hy⟩
    rw [hout, hu, dif_pos h1]
    exact Classical.epsilon_spec (p := fun y => y ∉ sample x t ∧ ∃ s ∈ sample x t, s ≤ y)
      ⟨y, hy, s, hs, hsy⟩
  · rintro hup ⟨y, hy⟩
    have h1 : ¬ ∃ s ∈ sample x t, ∃ y, s ≤ y ∧ y ∉ sample x t := by
      rintro ⟨s, hs, y', hsy, hy'⟩
      exact hy' (hup hsy hs)
    have h2 : UpClosedSample (sample x t) ∧ ∃ y, y ∉ sample x t := ⟨hup, y, hy⟩
    have hex : ∃ w, Maximal (fun y => y ∉ sample x t) w ∧
        ∀ w', Maximal (fun y => y ∉ sample x t) w' →
          crucialUses (minCountGen n) x t w ≤ crucialUses (minCountGen n) x t w' := by
      obtain ⟨b, -, hb⟩ := (Set.toFinite {y : Word n | y ∉ sample x t}).exists_le_maximal
        (a := y) hy
      have hne : (Finset.univ.filter fun w : Word n =>
          Maximal (fun y => y ∉ sample x t) w).Nonempty :=
        ⟨b, by simpa using hb⟩
      obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image _ (fun w => crucialUses (minCountGen n) x t w) hne
      refine ⟨w, by simpa using hw, fun w' hw' => hmin w' (by simpa using hw')⟩
    rw [hout, hu, dif_neg h1, dif_pos h2]
    simp only [← minCountGen_cnt] at hex
    have hspec := Classical.epsilon_spec hex
    exact ⟨hspec.1, fun w' hw' =>
      (le_of_eq (minCountGen_cnt x t _).symm).trans
        ((hspec.2 w' hw').trans (le_of_eq (minCountGen_cnt x t w')))⟩

end GenLimit.PolynomialTimeMistakeBounded.Proofs
