import GenLimit.Paper38_HallucinationRates.BinnedLanguages

/-! # The priority generator covers each distinguished safe pair -/

namespace GenLimit.HallucinationRates

open GenLimit.Generic

theorem pair_mem_output_of_available (P : BlockBudget) (x : Stream BlockWord)
    (i label n k : ℕ) (hi : (x n).1 = i) (hl : (x n).2.1 = label)
    (hk : k ≤ 1) (hsize : 2 ≤ P.safeSize i)
    (hfresh : (i, label, k) ∉ Generic.sample x (n + 1)) :
    (i, label, 0) ∈ outputSet (blockGenerator P) x ∨
      (i, label, 1) ∈ outputSet (blockGenerator P) x := by
  have hk' : k < P.safeSize (x n).1 := by rw [hi]; omega
  have hfresh' : ((x n).1, (x n).2.1, k) ∉ Generic.sample x (n + 1) := by
    simpa only [hi, hl] using hfresh
  obtain ⟨j, hj, hout⟩ := blockGenerator_prefers_small P x n k hk' hfresh'
  rw [hi, hl] at hout
  have hj' : j = 0 ∨ j = 1 := by omega
  rcases hj' with rfl | rfl
  · exact Or.inl ⟨n, hout⟩
  · exact Or.inr ⟨n, hout⟩

/-- On any exact injective presentation, at least one of the first two
mandatory tokens is generated, independently of presentation order. -/
theorem blockGenerator_covers_pair {P : BlockBudget} (D : BlockData P)
    (x : Stream BlockWord) (hx : Enumeration x D.language) (i : ℕ)
    (hsize : 2 ≤ P.safeSize i) :
    (i, D.label i, 0) ∈ outputSet (blockGenerator P) x ∨
      (i, D.label i, 1) ∈ outputSet (blockGenerator P) x := by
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
  · apply pair_mem_output_of_available P x i (D.label i) n₀ 1
      (by simp [hn₀]) (by simp [hn₀]) le_rfl hsize
    intro hs
    obtain ⟨s, hs, hsw⟩ := Generic.mem_sample_iff.mp hs
    have heq : s = n₁ := hx.1 (hsw.trans hn₁.symm)
    omega
  · apply pair_mem_output_of_available P x i (D.label i) n₁ 0
      (by simp [hn₁]) (by simp [hn₁]) (by omega) hsize
    intro hs
    obtain ⟨s, hs, hsw⟩ := Generic.mem_sample_iff.mp hs
    have heq : s = n₀ := hx.1 (hsw.trans hn₀.symm)
    omega

end GenLimit.HallucinationRates
