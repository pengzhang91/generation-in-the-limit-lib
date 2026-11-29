import GenLimit.Support.Asymptotics.PairDensity

/-! # Natural density under increasing subsequence placement -/

namespace GenLimit.Support.NthDensity

open Filter GenLimit.KleinbergWei PrescribedDensity
open scoped Classical Topology

private theorem count_classical (p : ℕ → Prop) (d : DecidablePred p) (n : ℕ) :
    @Nat.count p d n = @Nat.count p (Classical.decPred p) n :=
  congrArg (fun h : DecidablePred p => @Nat.count p h n) (Subsingleton.elim _ _)

theorem count_image (H A : Set ℕ) (hH : H.Infinite) (n : ℕ) :
    Nat.count (· ∈ Nat.nth (· ∈ H) '' A) n = Nat.count (· ∈ A) (Nat.count (· ∈ H) n) := by
  have h := PairDensity.count_nth H (Nat.nth (· ∈ H) '' A) hH n
  have hp : (fun j => Nat.nth (· ∈ H) j ∈ Nat.nth (· ∈ H) '' A) = (fun j => j ∈ A) := by
    funext j
    apply propext
    constructor
    · rintro ⟨k, hk, hkj⟩
      exact Nat.nth_injective hH hkj ▸ hk
    · exact fun hj => ⟨j, hj, rfl⟩
  have hs : Nat.nth (· ∈ H) '' A ⊆ H := by
    rintro _ ⟨j, _, rfl⟩
    exact Nat.nth_mem_of_infinite hH j
  simp only [hp, Set.inter_eq_left.mpr hs] at h
  simpa only [count_classical] using h.symm

theorem ratio_image_tendsto (H A : Set ℕ) (hH : H.Infinite) (δ α : ℝ)
    (hδ : Tendsto (ratio H) atTop (nhds δ)) (hα : Tendsto (ratio A) atTop (nhds α)) :
    Tendsto (ratio (Nat.nth (· ∈ H) '' A)) atTop (nhds (α * δ)) := by
  have hc : Tendsto (Nat.count (· ∈ H)) atTop atTop := by
    change Filter.map (Nat.count (· ∈ H)) atTop ≤ atTop
    rw [OrderedLanguage.map_count_atTop H hH]
  have h := (hα.comp hc).mul hδ
  apply h.congr'
  apply Eventually.of_forall
  intro n
  change ratio A (Nat.count (· ∈ H) n) * ratio H n = ratio (Nat.nth (· ∈ H) '' A) n
  unfold ratio
  rw [count_image H A hH n]
  by_cases hz : Nat.count (· ∈ H) n = 0
  · simp [hz]
  · have hzR : (Nat.count (· ∈ H) n : ℝ) ≠ 0 := by exact_mod_cast hz
    field_simp

theorem ratio_union_disjoint (A B : Set ℕ) (hAB : Disjoint A B) (n : ℕ) :
    ratio (A ∪ B) n = ratio A n + ratio B n := by
  have he : Nat.count (· ∈ A ∪ B) n = Nat.count (· ∈ A) n + Nat.count (· ∈ B) n := by
    simp only [Nat.count_eq_card_filter_range, Set.mem_union, Finset.filter_or]
    apply Finset.card_union_of_disjoint
    apply Finset.disjoint_left.mpr
    intro k hkA hkB
    exact Set.disjoint_left.mp hAB (Finset.mem_filter.mp hkA).2 (Finset.mem_filter.mp hkB).2
  unfold ratio
  simp only [count_classical] at he ⊢
  rw [he, Nat.cast_add, add_div]

end GenLimit.Support.NthDensity
