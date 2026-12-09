import GenLimit.Paper35_SpaceEfficientGeneration.Definitions
import Mathlib.Order.Extension.Linear
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# P35 proofs: the orders `≺₁`, `≺₂` and the traversal

Blueprint ids `O1`–`O7`: Proposition 7, the topological relabeling of any
finite family for any strict order, the convergence of P31's last-guess run,
Proposition 8 and the two remarks on `≺₁`.
-/

namespace GenLimit.SpaceEfficientGeneration.Proofs

open GenLimit.SpaceEfficientGeneration GenLimit.BoundedMemory
open scoped symmDiff

universe u

/-- The Venn-region inequality behind Proposition 7. -/
theorem enat_venn {a1 a2 b1 b2 c1 d : ℕ∞} (ha1 : a1 ≠ ⊤) (ha2 : a2 ≠ ⊤) (hc1 : c1 ≠ ⊤)
    (hb2 : b2 ≠ ⊤) (h1 : a1 + a2 < b1 + b2) (h2 : c1 + b2 < a1 + d) : c1 + a2 < b1 + d := by
  by_cases hb1 : b1 = ⊤
  · rw [hb1, top_add]; exact lt_top_iff_ne_top.mpr (WithTop.add_ne_top.mpr ⟨hc1, ha2⟩)
  by_cases hd : d = ⊤
  · rw [hd, add_top]; exact lt_top_iff_ne_top.mpr (WithTop.add_ne_top.mpr ⟨hc1, ha2⟩)
  lift a1 to ℕ using ha1
  lift a2 to ℕ using ha2
  lift b1 to ℕ using hb1
  lift b2 to ℕ using hb2
  lift c1 to ℕ using hc1
  lift d to ℕ using hd
  norm_cast at h1 h2 ⊢
  omega

/-- O1. Proposition 7: `≺₂` is a strict partial order on arbitrary sets. -/
theorem prec2_isStrictOrder (α : Type u) : IsStrictOrder (Set α) Prec2 := by
  refine { irrefl := fun A h => by simp [Prec2] at h, trans := fun A B C hAB hBC => ?_ }
  obtain ⟨hABf, hABlt⟩ := hAB
  obtain ⟨hBCf, hBClt⟩ := hBC
  have hsplit : ∀ X Y : Set α, X.encard = (X ∩ Y).encard + (X \ Y).encard := fun X Y =>
    by rw [← Set.encard_diff_add_encard_inter X Y, add_comm]
  have e1 : A \ B ∩ C = C \ B ∩ A := by ext; simp; tauto
  have e2 : (A \ B) \ C = (A \ C) \ B := by ext; simp; tauto
  have e3 : B \ A ∩ C = C \ A ∩ B := by ext; simp; tauto
  have e4 : (B \ A) \ C = (B \ C) \ A := by ext; simp; tauto
  have e5 : B \ C ∩ A = A \ C ∩ B := by ext; simp; tauto
  have e6 : (C \ B) \ A = (C \ A) \ B := by ext; simp; tauto
  have hACf : (A \ C).Finite := by
    refine (hABf.union hBCf).subset ?_
    intro x hx
    by_cases hxB : x ∈ B
    · exact Or.inr ⟨hxB, hx.2⟩
    · exact Or.inl ⟨hx.1, hxB⟩
  refine ⟨hACf, ?_⟩
  rw [hsplit (A \ B) C, hsplit (B \ A) C] at hABlt
  rw [hsplit (B \ C) A, hsplit (C \ B) A] at hBClt
  rw [hsplit (A \ C) B, hsplit (C \ A) B]
  rw [e1, e2] at hABlt
  rw [e3, e4] at hABlt
  rw [e5, e6] at hBClt
  have fin1 : (C \ B ∩ A).encard ≠ ⊤ := by
    rw [← e1]; exact (hABf.subset Set.inter_subset_left).encard_lt_top.ne
  have fin2 : ((A \ C) \ B).encard ≠ ⊤ := by
    rw [← e2]; exact (hABf.subset Set.diff_subset).encard_lt_top.ne
  have fin3 : (A \ C ∩ B).encard ≠ ⊤ := by
    rw [← e5]; exact (hBCf.subset Set.inter_subset_left).encard_lt_top.ne
  have fin4 : ((B \ C) \ A).encard ≠ ⊤ := (hBCf.subset Set.diff_subset).encard_lt_top.ne
  exact enat_venn fin1 fin2 fin3 fin4 hABlt hBClt

/-- O2. Every finite family can be relisted in a topological order of a
strict order. -/
theorem exists_topological_relabeling {α : Type u} {N : ℕ} (r : Set α → Set α → Prop)
    [IsStrictOrder (Set α) r] (raw : Fin (N + 1) → Set α) :
    ∃ e : Equiv.Perm (Fin (N + 1)), IsTopologicallySorted r (raw ∘ e) := by
  classical
  let h : Fin (N + 1) → ℕ := fun i => (Finset.univ.filter fun j => r (raw j) (raw i)).card
  have hmono : ∀ i j, r (raw i) (raw j) → h i < h j := by
    intro i j hij
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨i, by simp [hij], by simp [irrefl (r := r) (raw i)]⟩
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      exact _root_.trans hl hij
  refine ⟨Tuple.sort h, fun a b hab => ?_⟩
  have h1 := hmono _ _ hab
  by_contra hba
  push_neg at hba
  have h2 := Tuple.monotone_sort h hba
  simp only [Function.comp] at h2
  omega

variable {α : Type u} {N : ℕ}

/-- O3. P31's last-guess run from index `0` on a presentation of
`langs target` stabilizes at some `f ≤ target`; unless `f` is the last index,
every later example lies in `langs f`. -/
theorem orderedRun_converges (langs : Fin (N + 1) → Set α) (target : Fin (N + 1))
    (stream : ℕ → α) (hP : Generic.Presents stream (langs target)) :
    ∃ T f, (∀ t, T ≤ t → incrementalRun (orderedIncrementalLearner langs) 0 stream t = f) ∧
      f ≤ target ∧ (f = Fin.last N → f = target) ∧
        (f ≠ Fin.last N → ∀ t, T ≤ t → stream t ∈ langs f) := by
  classical
  set run := incrementalRun (orderedIncrementalLearner langs) (0 : Fin (N + 1)) stream with hrun
  obtain ⟨T, f, hStable⟩ :=
    monotone_fin_eventually_constant run (orderedIncrementalRun_monotone langs stream)
  have hfT : run T = f := hStable T le_rfl
  have hle : f ≤ target := by
    by_contra hnot
    push_neg at hnot
    have hTargetLe : target.val ≤ (run T).val := by rw [hfT]; exact hnot.le
    obtain ⟨t, htT, ht⟩ := adjacent_run_hits run (by simp [hrun])
      (fun s => orderedIncrementalRun_step_le langs stream s) hTargetLe
    have habs := ordered_run_target_absorbing langs (Generic.streamIn_of_presents hP) ht T htT
    have h2 : run T = target := habs
    rw [hfT] at h2
    exact absurd h2 (ne_of_gt hnot)
  refine ⟨T, f, hStable, hle, fun hf => le_antisymm hle (hf ▸ Fin.le_last target), ?_⟩
  intro hf s hs
  have hS : run s = f := hStable s hs
  have hN : run (s + 1) = f := hStable (s + 1) (by omega)
  by_contra hx
  have hstep : run (s + 1) = orderedIncrementalLearner langs (run s) (stream s) := rfl
  rw [hS, hN] at hstep
  have h3 : orderedIncrementalLearner langs f (stream s) = nextIndex f := by
    simp [orderedIncrementalLearner, hx]
  rw [h3] at hstep
  exact hf ((nextIndex_eq_self_iff f).mp hstep.symm)

/-- O4. In the situation of O3, `langs target \ langs f` is finite, and empty
when every string of the target recurs. -/
theorem orderedRun_limit_almost_contains (langs : Fin (N + 1) → Set α) (target : Fin (N + 1))
    (stream : ℕ → α) (hP : Generic.Presents stream (langs target)) :
    ∃ T f, (∀ t, T ≤ t → incrementalRun (orderedIncrementalLearner langs) 0 stream t = f) ∧
      f ≤ target ∧ (langs target \ langs f).Finite ∧
        ((∀ x ∈ langs target, {t | stream t = x}.Infinite) → langs target ⊆ langs f) := by
  obtain ⟨T, f, hS, hle, hlast, htail⟩ := orderedRun_converges langs target stream hP
  refine ⟨T, f, hS, hle, ?_, ?_⟩
  · by_cases hf : f = Fin.last N
    · rw [← hlast hf]; simp
    · apply (Set.finite_range fun s : Fin T => stream s).subset
      intro x hx
      have hxr : x ∈ Set.range stream := by rw [hP]; exact hx.1
      obtain ⟨s, rfl⟩ := hxr
      by_contra hns
      have hsT : T ≤ s := by
        by_contra h
        exact hns ⟨⟨s, by omega⟩, rfl⟩
      exact hx.2 (htail hf s hsT)
  · intro hinf x hx
    by_cases hf : f = Fin.last N
    · have := hlast hf
      subst this
      exact hx
    · obtain ⟨s, hs, hsx⟩ := (hinf x hx).exists_gt T
      have hsx' : stream s = x := hs
      rw [← hsx']
      exact htail hf s hsx.le

/-- O5. Proposition 8 (p. 9). -/
theorem proposition_8 (langs : Fin (N + 1) → Set α)
    (hsorted : IsTopologicallySorted Prec2 langs) (target : Fin (N + 1)) (stream : ℕ → α)
    (hP : Generic.Presents stream (langs target)) :
    (∃ T f, ∀ t, T ≤ t →
        incrementalRun (orderedIncrementalLearner langs) 0 stream t = f ∧
          (langs f ∆ langs target).Finite) ∧
      ((∀ x ∈ langs target, {t | stream t = x}.Infinite) →
        ∃ T, ∀ t, T ≤ t →
          langs (incrementalRun (orderedIncrementalLearner langs) 0 stream t) = langs target) := by
  obtain ⟨T, f, hS, hle, hfin, hrec⟩ := orderedRun_limit_almost_contains langs target stream hP
  have hnot : ¬ Prec2 (langs target) (langs f) := fun h =>
    absurd (hsorted target f h) (not_lt.mpr hle)
  have hfin2 : (langs f \ langs target).Finite := by
    by_contra hinf
    apply hnot
    refine ⟨hfin, ?_⟩
    rw [Set.Infinite.encard_eq hinf]
    exact hfin.encard_lt_top
  refine ⟨⟨T, f, fun t ht => ⟨hS t ht, ?_⟩⟩, fun hinf => ⟨T, fun t ht => ?_⟩⟩
  · rw [Set.symmDiff_def]
    exact hfin2.union hfin
  · rw [hS t ht]
    have hsub := hrec hinf
    apply Set.Subset.antisymm _ hsub
    intro x hx
    by_contra hxK
    apply hnot
    refine ⟨hfin, ?_⟩
    rw [Set.diff_eq_empty.mpr hsub, Set.encard_empty]
    exact Set.encard_pos.mpr ⟨x, hx, hxK⟩

/-- O6. p. 8: with `≺₁`, recurring strings give identification. -/
theorem prec1_traversal_identifies_of_infinitely_often (langs : Fin (N + 1) → Set α)
    (hsorted : IsTopologicallySorted Prec1 langs) (target : Fin (N + 1)) (stream : ℕ → α)
    (hP : Generic.Presents stream (langs target))
    (hinf : ∀ x ∈ langs target, {t | stream t = x}.Infinite) :
    ∃ T, ∀ t, T ≤ t →
      langs (incrementalRun (orderedIncrementalLearner langs) 0 stream t) = langs target := by
  obtain ⟨T, f, hS, hle, -, hrec⟩ := orderedRun_limit_almost_contains langs target stream hP
  refine ⟨T, fun t ht => ?_⟩
  rw [hS t ht]
  have hsub := hrec hinf
  by_contra hne
  have hss : Prec1 (langs target) (langs f) :=
    Set.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hne h.symm⟩
  exact absurd (hsorted target f hss) (not_lt.mpr hle)

/-- O7. p. 8: with `≺₁`, the traversal can converge to a hypothesis with
infinitely many hallucinations (`L₀ = {0}`, `L₁ = ℕ \ {0}`,
`L₂ = {0} ∪ 2ℕ₊`, stream `0, 2, 4, …`). -/
theorem prec1_traversal_can_hallucinate :
    ∃ (langs : Fin 3 → Set ℕ) (target : Fin 3) (stream : ℕ → ℕ),
      IsTopologicallySorted Prec1 langs ∧ Generic.Presents stream (langs target) ∧
        ∃ T f, ∀ t, T ≤ t →
          incrementalRun (orderedIncrementalLearner langs) 0 stream t = f ∧
            (langs f \ langs target).Infinite := by
  classical
  let langs : Fin 3 → Set ℕ := ![{0}, {n | n ≠ 0}, {n | n % 2 = 0}]
  let stream : ℕ → ℕ := fun t => 2 * t
  have key : ∀ (A B : Set ℕ) (x : ℕ), x ∈ A → x ∉ B → ¬ (A ⊂ B) :=
    fun A B x hA hB h => hB (h.1 hA)
  refine ⟨langs, 2, stream, ?_, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j
    · exact absurd h (ssubset_irrefl _)
    · exact absurd h (key _ _ 0 (by simp [langs]) (by simp [langs]))
    · decide
    · exact absurd h (key _ _ 1 (by simp [langs]) (by simp [langs]))
    · exact absurd h (ssubset_irrefl _)
    · exact absurd h (key _ _ 1 (by simp [langs]) (by simp [langs]))
    · exact absurd h (key _ _ 2 (by simp [langs]) (by simp [langs]))
    · exact absurd h (key _ _ 0 (by simp [langs]) (by simp [langs]))
    · exact absurd h (ssubset_irrefl _)
  · show Set.range stream = {n | n % 2 = 0}
    ext n
    constructor
    · rintro ⟨t, rfl⟩
      show 2 * t % 2 = 0
      omega
    · intro h
      have h' : n % 2 = 0 := h
      exact ⟨n / 2, by show 2 * (n / 2) = n; omega⟩
  · set run := incrementalRun (orderedIncrementalLearner langs) 0 stream with hrun
    have r1 : run 1 = 0 := by
      show orderedIncrementalLearner langs 0 (stream 0) = 0
      simp [orderedIncrementalLearner, langs, stream]
    have r2 : run 2 = 1 := by
      show orderedIncrementalLearner langs (run 1) (stream 1) = 1
      rw [r1]
      simp [orderedIncrementalLearner, langs, stream, nextIndex]
    have hall : ∀ t, 2 ≤ t → run t = 1 := by
      intro t ht
      induction t with
      | zero => omega
      | succ t ih =>
        rcases Nat.lt_or_ge t 2 with h | h
        · have : t = 1 := by omega
          subst this
          exact r2
        · show orderedIncrementalLearner langs (run t) (stream t) = 1
          rw [ih h]
          have hne : stream t ≠ 0 := by show 2 * t ≠ 0; omega
          simp [orderedIncrementalLearner, langs, hne]
    refine ⟨2, 1, fun t ht => ⟨hall t ht, ?_⟩⟩
    have hsub : Set.range (fun n : ℕ => 2 * n + 1) ⊆ langs 1 \ langs 2 := by
      rintro _ ⟨n, rfl⟩
      simp only [langs]
      simp
    refine Set.Infinite.mono hsub (Set.infinite_range_of_injective ?_)
    intro a b h
    simp only at h
    omega

end GenLimit.SpaceEfficientGeneration.Proofs
