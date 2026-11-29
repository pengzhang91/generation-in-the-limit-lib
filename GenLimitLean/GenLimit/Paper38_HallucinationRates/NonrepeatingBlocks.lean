import GenLimit.Paper38_HallucinationRates.PolicyOutputs
import GenLimit.Paper38_HallucinationRates.PairCoverage

/-! # A nonrepeating priority policy for the mandatory block tokens -/

namespace GenLimit.HallucinationRates

open GenLimit.Generic GenLimit.Support
open scoped Classical

noncomputable def nonrepeatingBlockPolicy (P : BlockBudget) : NonrepeatingPolicy BlockWord where
  choose := fun h z =>
    match h.getLast? with
    | none => (freshNonrepeatingPolicy BlockWord).choose h z
    | some w =>
      let A := (Finset.range (P.safeSize w.1)).filter
        (fun k => (w.1, w.2.1, k) ∉ h ∧ (w.1, w.2.1, k) ∉ z)
      if ha : A.Nonempty then (w.1, w.2.1, A.min' ha)
      else (freshNonrepeatingPolicy BlockWord).choose h z
  fresh := by
    intro h z
    split
    · exact (freshNonrepeatingPolicy BlockWord).fresh h z
    · dsimp only
      split
      · rename_i ha
        exact (Finset.mem_filter.mp (Finset.min'_mem _ ha)).2
      · exact (freshNonrepeatingPolicy BlockWord).fresh h z

noncomputable def nonrepeatingBlockGenerator (P : BlockBudget) : FreshGenerator BlockWord :=
  policyGenerator (nonrepeatingBlockPolicy P)

theorem nonrepeatingBlockGenerator_noRepetitions (P : BlockBudget) :
    NoOutputRepetitions (nonrepeatingBlockGenerator P) := policyGenerator_noRepetitions _

theorem nonrepeatingBlockPolicy_prefers_small (P : BlockBudget) (h z : List BlockWord)
    (w : BlockWord) (hw : h.getLast? = some w) (k : ℕ) (hk : k < P.safeSize w.1)
    (hh : (w.1, w.2.1, k) ∉ h) (hz : (w.1, w.2.1, k) ∉ z) :
    ∃ j ≤ k, (nonrepeatingBlockPolicy P).choose h z = (w.1, w.2.1, j) := by
  simp only [nonrepeatingBlockPolicy, hw]
  split
  · rename_i ha
    exact ⟨_, Finset.min'_le _ k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hh, hz⟩), rfl⟩
  · rename_i ha
    exact False.elim (ha ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hh, hz⟩⟩)

theorem nonrepeatingBlockGenerator_prefers_small (P : BlockBudget) (x : Stream BlockWord)
    (n k : ℕ) (hk : k < P.safeSize (x n).1)
    (hfresh : ((x n).1, (x n).2.1, k) ∉ Generic.sample x (n + 1))
    (houtput : ((x n).1, (x n).2.1, k) ∉ outputSet (nonrepeatingBlockGenerator P) x) :
    ∃ j ≤ k, prediction (nonrepeatingBlockGenerator P) x n = ((x n).1, (x n).2.1, j) := by
  let h := List.ofFn (fun i : Fin (n + 1) => x i)
  have hlast : h.getLast? = some (x n) := by
    dsimp only [h]
    rw [List.ofFn_succ']
    simp only [List.concat_eq_append, List.getLast?_concat, Fin.val_last]
  have hh : ((x n).1, (x n).2.1, k) ∉ h := by
    intro hm
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hm
    exact hfresh (Generic.mem_sample_iff.mpr ⟨i, i.isLt, hi⟩)
  have hz : ((x n).1, (x n).2.1, k) ∉ policyOutputs (nonrepeatingBlockPolicy P) h n := by
    rw [policyOutputs_ofFn]
    intro hm
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hm
    apply houtput
    refine ⟨i, ?_⟩
    rw [prediction_eq_listPrediction _ x (n + 1) i (by omega)]
    rw [nonrepeatingBlockGenerator, listPrediction_policy _ _ i (by simp; omega)]
    exact hi
  have hpred : prediction (nonrepeatingBlockGenerator P) x n =
      (nonrepeatingBlockPolicy P).choose h (policyOutputs (nonrepeatingBlockPolicy P) h n) := by
    rw [prediction_eq_listPrediction _ x (n + 1) n (by omega)]
    rw [nonrepeatingBlockGenerator, listPrediction_policy _ _ n (by simp)]
    simp only [List.take_of_length_le (by simp :
      (List.ofFn (fun i : Fin (n + 1) => x i)).length ≤ n + 1)]
    rfl
  rw [hpred]
  exact nonrepeatingBlockPolicy_prefers_small P h _ (x n) hlast k hk hh hz

theorem nonrepeating_pair_mem_output_of_available (P : BlockBudget) (x : Stream BlockWord)
    (i label n k : ℕ) (hi : (x n).1 = i) (hl : (x n).2.1 = label)
    (hk : k ≤ 1) (hsize : 2 ≤ P.safeSize i)
    (hfresh : (i, label, k) ∉ Generic.sample x (n + 1)) :
    (i, label, 0) ∈ outputSet (nonrepeatingBlockGenerator P) x ∨
      (i, label, 1) ∈ outputSet (nonrepeatingBlockGenerator P) x := by
  by_cases hout : (i, label, k) ∈ outputSet (nonrepeatingBlockGenerator P) x
  · have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl
    · exact Or.inl hout
    · exact Or.inr hout
  · have hk' : k < P.safeSize (x n).1 := by rw [hi]; omega
    obtain ⟨j, hj, heq⟩ := nonrepeatingBlockGenerator_prefers_small P x n k hk'
      (by simpa only [hi, hl] using hfresh) (by simpa only [hi, hl] using hout)
    rw [hi, hl] at heq
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl
    · exact Or.inl ⟨n, heq⟩
    · exact Or.inr ⟨n, heq⟩

theorem nonrepeatingBlockGenerator_covers_pair {P : BlockBudget} (D : BlockData P)
    (x : Stream BlockWord) (hx : Enumeration x D.language) (i : ℕ)
    (hsize : 2 ≤ P.safeSize i) :
    (i, D.label i, 0) ∈ outputSet (nonrepeatingBlockGenerator P) x ∨
      (i, D.label i, 1) ∈ outputSet (nonrepeatingBlockGenerator P) x := by
  have hzero : (i, D.label i, 0) ∈ D.language :=
    ⟨rfl, D.safe_subset i (Finset.mem_range.mpr (by change 0 < P.safeSize i; omega))⟩
  have hone : (i, D.label i, 1) ∈ D.language :=
    ⟨rfl, D.safe_subset i (Finset.mem_range.mpr (by change 1 < P.safeSize i; omega))⟩
  rw [← hx.2] at hzero hone
  obtain ⟨n₀, hn₀⟩ := hzero
  obtain ⟨n₁, hn₁⟩ := hone
  have hne : n₀ ≠ n₁ := by
    intro heq
    have : (0 : ℕ) = 1 := congrArg (fun w : BlockWord => w.2.2)
      (hn₀.symm.trans ((congrArg x heq).trans hn₁))
    omega
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · apply nonrepeating_pair_mem_output_of_available P x i (D.label i) n₀ 1
      (by simp [hn₀]) (by simp [hn₀]) le_rfl hsize
    intro hs
    obtain ⟨s, hs, hsw⟩ := Generic.mem_sample_iff.mp hs
    have heq : s = n₁ := hx.1 (hsw.trans hn₁.symm)
    omega
  · apply nonrepeating_pair_mem_output_of_available P x i (D.label i) n₁ 0
      (by simp [hn₁]) (by simp [hn₁]) (by omega) hsize
    intro hs
    obtain ⟨s, hs, hsw⟩ := Generic.mem_sample_iff.mp hs
    have heq : s = n₀ := hx.1 (hsw.trans hn₀.symm)
    omega

end GenLimit.HallucinationRates
