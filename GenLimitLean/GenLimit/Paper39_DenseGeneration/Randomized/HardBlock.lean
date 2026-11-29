import GenLimit.Paper39_DenseGeneration.Matching.HardOrder
import GenLimit.Paper39_DenseGeneration.Randomized.Density

/-!
# Lemma 4.12: a hard block after a fixed input history

A policy reads the entire finite input, including the current observation.
Before a block starts, its previous outputs can contribute at most one new
point per earlier round. While the block is being presented its additional
reward is bounded by the triangular estimate, uniformly in the prior input.
-/

namespace GenLimit.DenseGeneration.Randomized

open Matching.Triangular MeasureTheory Filter
open scoped Topology Classical

variable {Ω : Type*} [MeasurableSpace Ω]

def Strategy.policy (G : Strategy Ω) : Policy Ω where
  action h := G.play h.length h.get
  measurable_action _ := G.measurable_play _ _

def inputPrefix (a : ℕ → ℕ) (n : ℕ) := (List.range n).map a

@[simp] theorem inputPrefix_length (a : ℕ → ℕ) (n : ℕ) : (inputPrefix a n).length = n := by
  simp [inputPrefix]

theorem take_inputPrefix (a : ℕ → ℕ) {t n : ℕ} (h : t ≤ n) :
    (inputPrefix a n).take t = inputPrefix a t := by simp only [inputPrefix,← List.map_take,List.take_range,Nat.min_eq_left h]

theorem action_on_prefix (G : Strategy Ω) (a : ℕ → ℕ) (t : ℕ) :
    G.policy.action (inputPrefix a (t+1)) = G.output a t := by
  have transport (L : List ℕ) (n : ℕ) (hn : L.length = n) (hg : ∀ i : Fin L.length, L.get i = a i) :
      G.play L.length L.get = G.play n (fun i => a i) := by
    subst n
    rw [show L.get = (fun i : Fin L.length => a i.val) from funext hg]
  exact transport _ _ (inputPrefix_length _ _) (fun i => by simp [inputPrefix,List.get_eq_getElem])

private theorem winsDuring_iff (P : Policy Ω) (h L : List ℕ) (y : ℕ) (ω : Ω) :
    ω ∈ winsDuring P h L y ↔ ∃ t < L.length,
      P.action (h ++ L.take (t+1)) ω = y ∧ y ∉ L.take (t+1) := by
  induction L generalizing h with
  | nil => simp [winsDuring]
  | cons x xs ih =>
    by_cases hxy : x = y
    · subst x
      simp [winsDuring]
    · rw [winsDuring,if_neg hxy,Set.mem_union,ih]
      constructor
      · rintro (hnow | ⟨t,ht,hy,hn⟩)
        · exact ⟨0,by simp,hnow,by simp [Ne.symm hxy]⟩
        · exact ⟨t+1,by simpa using ht,by simpa [List.append_assoc] using hy,by simp [hn,Ne.symm hxy]⟩
      · rintro ⟨t,ht,hy,hn⟩
        cases t with
        | zero => exact Or.inl hy
        | succ t =>
          exact Or.inr ⟨t,by simpa using ht,by simpa [List.append_assoc] using hy,by simpa [Ne.symm hxy] using hn⟩

/-- By the time a column has appeared in the fixed input, its global
ownership event is already determined by that finite prefix. -/
theorem winEvent_eq_prefix (G : Strategy Ω) (a : ℕ → ℕ) (n y : ℕ) (hy : y ∈ inputPrefix a n) :
    winEvent a (G.output a) y = winsDuring G.policy [] (inputPrefix a n) y := by
  ext ω
  rw [winsDuring_iff]
  obtain ⟨s,hs,hsy⟩ := List.mem_map.mp hy
  have hsn := List.mem_range.mp hs
  simp only [winEvent,GeneratorFirst,Set.mem_setOf_eq,inputPrefix_length,List.nil_append]
  constructor
  · rintro ⟨t,hout,hn⟩
    have ht : t < n := by
      by_contra! hh
      exact hn s (by omega) hsy
    rw [← action_on_prefix] at hout
    refine ⟨t,ht,by simpa only [take_inputPrefix a ht] using hout,?_⟩
    rw [take_inputPrefix a ht]
    rintro him
    obtain ⟨u,hu,heq⟩ := List.mem_map.mp him
    exact hn u (by have := List.mem_range.mp hu; omega) heq
  · rintro ⟨t,ht,hout,hn⟩
    rw [take_inputPrefix a ht, action_on_prefix] at hout
    rw [take_inputPrefix a ht] at hn
    exact ⟨t,hout,fun s hs heq => hn (List.mem_map.mpr ⟨s,List.mem_range.mpr (by omega),heq⟩)⟩

theorem winsDuring_append_subset (P : Policy Ω) (h A B : List ℕ) (y : ℕ) :
    winsDuring P h (A++B) y ⊆ winsDuring P h A y ∪ winsDuring P (h++A) B y := by
  induction A generalizing h with
  | nil => simp [winsDuring]
  | cons x xs ih =>
    by_cases heq : x = y
    · simp [winsDuring,heq]
    · simp only [List.cons_append,winsDuring,if_neg heq]
      intro ω hω
      rcases hω with hnow | hlater
      · exact Or.inl (Or.inl hnow)
      · rcases ih (h++[x]) hlater with hbefore | hafter
        · exact Or.inl (Or.inr hbefore)
        · exact Or.inr (by simpa [List.append_assoc] using hafter)

theorem expected_wins_le_rounds (P : Policy Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Finset ℕ) (h L : List ℕ) :
    ∑ y ∈ S, μ.real (winsDuring P h L y) ≤ L.length := by
  induction L generalizing h with
  | nil => simp [winsDuring]
  | cons x xs ih =>
    let h' := h++[x]
    calc
      _ ≤ ∑ y ∈ S, (μ.real (hit P h' y) + μ.real (winsDuring P h' xs y)) := by
        apply Finset.sum_le_sum
        intro y _
        by_cases heq : x = y
        · simp [winsDuring,heq,add_nonneg measureReal_nonneg measureReal_nonneg]
        · simpa only [winsDuring, if_neg heq] using measureReal_union_le (μ := μ) (hit P h' y) (winsDuring P h' xs y)
      _ ≤ _ := by
        rw [Finset.sum_add_distrib]
        simp only [hit]
        rw [sum_measureReal_preimage_singleton S (f := P.action h')
          (fun y _ => measurable_hit P h' y)]
        simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
        linarith [ih h',show μ.real (P.action h' ⁻¹' (S : Set ℕ)) ≤ 1 from measureReal_le_one]

/-- Lemma 4.12, finite form. Earlier and within-block wins use the same
random seed, with no independence requirement. The block order is fixed
after inspecting the policy's distribution. -/
theorem lemma_4_12 (G : Strategy Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h : List ℕ) (S : Finset ℕ) :
    ∃ L : List ℕ, L.Nodup ∧ L.toFinset = S ∧
      ∀ a : ℕ → ℕ, inputPrefix a (h.length + L.length) = h++L →
        expectedCount a (G.output a) μ S ≤
          (∑ y ∈ S, μ.real (winsDuring G.policy [] h y)) + cap S.card := by
  obtain ⟨L,hn,he,hb⟩ := hard_order G.policy μ S h
  refine ⟨L,hn,he,fun a ha => ?_⟩
  calc
    _ ≤ ∑ y ∈ S, (μ.real (winsDuring G.policy [] h y) + μ.real (winsDuring G.policy h L y)) := by
      apply Finset.sum_le_sum
      intro y hy
      have hym : y ∈ L := List.mem_toFinset.mp (he ▸ hy)
      have hh : y ∈ inputPrefix a (h.length + L.length) := ha ▸ List.mem_append_right _ hym
      rw [winEvent_eq_prefix G a _ _ hh,ha]
      exact (measureReal_mono (winsDuring_append_subset G.policy [] h L y)).trans (measureReal_union_le _ _)
    _ ≤ _ := by rw [Finset.sum_add_distrib]; linarith

/-- The normalized bound in Lemma 4.12 tends to the sharp coefficient
whenever the expected number of earlier wins in the block is sublinear. -/
theorem normalized_block_cap_tendsto (size : ℕ → ℕ) (earlier : ℕ → ℝ)
    (hs : Tendsto size atTop atTop)
    (he : Tendsto (fun i => earlier i / (size i : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun i => (earlier i + cap (size i)) / (size i : ℝ)) atTop (𝓝 optimalRatio) := by
  simpa only [add_div, Function.comp_apply, zero_add] using he.add (tendsto_cap_ratio.comp hs)

end GenLimit.DenseGeneration.Randomized
