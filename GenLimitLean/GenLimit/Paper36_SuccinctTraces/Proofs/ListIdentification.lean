import GenLimit.Paper36_SuccinctTraces.Proofs.Basic
import GenLimit.Paper14_ListLanguageIdentification.Stratification
import Mathlib.Data.List.GetD

/-!
# P36 proofs: list identification (P14) and colors

* Section 2 (pp. 6–7): a stratification of `F` into `k` relative-Angluin
  layers (P14, CPT25 Theorem 2) gives a `k`-coloring: color `L` by the first
  layer containing the least index of `L`. A proper sublanguage in another
  layer has a different (constant) trace; one in the same layer misses the
  relative tell-tale.
* CPT25 Remark 3 (p. 7): the cofinite collection has no `k`-layer
  stratification. Build `Σ* = L₀ ⊋ L₁ ⊋ ⋯ ⊋ L_k`, `L_{m+1} = L_m ∖ {u_{m+1}}`
  with `u_{m+1}` outside all earlier relative tell-tales; two of them share a
  layer (pigeonhole), and the larger one's tell-tale is inside the smaller one.
  The statement has no countability hypothesis: `Set.range F` is countable, so
  `Set.range F = cofiniteCollection σ` forces `List σ` to be countable, which
  gives the presentations P14's theorem needs.
-/

namespace GenLimit.SuccinctTraces

open GenLimit.Generic

variable {σ : Type}

theorem nonempty_of_presents {α : Type} {x : Generic.Stream α} {K : Set α}
    (hx : Generic.Presents x K) : K.Nonempty :=
  ⟨x 0, mem_of_presents hx 0⟩

/-- A `k`-layer relative-Angluin stratification of a family of nonempty
languages gives a `k`-color scheme satisfying Theorem 1's condition. -/
theorem traceTellTaleCondition_of_stratification (F : Generic.LanguageFamily (List σ))
    (hne : ∀ i, (F i).Nonempty) {k : ℕ}
    (h : ListIdentification.HasAngluinStratification F k) :
    ∃ c : ColoringScheme σ (Fin k), TraceTellTaleCondition F c := by
  classical
  obtain ⟨layers, hlen, hcov, hrel⟩ := h
  have hk : 0 < k := by
    obtain ⟨I, hI, -⟩ := hcov 0
    rw [← hlen]
    exact List.length_pos_of_mem hI
  -- every language of the family lies in some layer
  have hP : ∀ i, ∃ m : Fin k, ∃ i', i' ∈ layers.getD m.val ∅ ∧ F i' = F i := by
    intro i
    obtain ⟨I, hI, hiI⟩ := hcov i
    obtain ⟨n, hn, hnI⟩ := List.getElem_of_mem hI
    exact ⟨⟨n, hlen ▸ hn⟩, i, by rw [List.getD_eq_getElem _ _ hn, hnI]; exact hiI, rfl⟩
  -- color a language (constantly) by one layer containing it
  let c : ColoringScheme σ (Fin k) := fun L _ =>
    if hL : ∃ m : Fin k, ∃ i', i' ∈ layers.getD m.val ∅ ∧ F i' = L then Classical.choose hL
    else ⟨0, hk⟩
  have hc : ∀ i w, ∃ i', i' ∈ layers.getD (c (F i) w).val ∅ ∧ F i' = F i := by
    intro i w
    simp only [c, dif_pos (hP i)]
    exact Classical.choose_spec (hP i)
  refine ⟨c, fun i => ?_⟩
  obtain ⟨i', hi'mem, hi'eq⟩ := hc i []
  have hlayer : layers.getD (c (F i) []).val ∅ ∈ layers := by
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact (c (F i) []).isLt)]
    exact List.getElem_mem _
  obtain ⟨T, hT1, hT2⟩ := hrel _ hlayer i' hi'mem
  refine ⟨T, hi'eq ▸ hT1, fun j hj => ?_⟩
  by_cases hcol : c (F j) [] = c (F i) []
  · refine Or.inl fun hTj => hj.2 ?_
    obtain ⟨j', hj'mem, hj'eq⟩ := hc j []
    rw [hcol] at hj'mem
    have := hT2 j' hj'mem (hj'eq ▸ hTj) (by rw [hj'eq, hi'eq]; exact hj.1)
    rwa [hj'eq, hi'eq] at this
  · obtain ⟨x, hx⟩ := hne j
    exact Or.inr ⟨x, hx, trace_ne_of_prefix List.nil_prefix hcol⟩

/-- If the family enumerates all cofinite languages, strings form a countable
type. -/
theorem countable_of_range_eq_cofinite (F : Generic.LanguageFamily (List σ))
    (hF : Set.range F = cofiniteCollection σ) : Countable (List σ) := by
  have hc : (cofiniteCollection σ).Countable := hF ▸ Set.countable_range F
  haveI : Countable (cofiniteCollection σ) := hc.to_subtype
  let g : List σ → cofiniteCollection σ := fun w => ⟨Set.univ \ {w}, ⟨{w}, by simp⟩⟩
  refine Function.Injective.countable (f := g) fun a b hab => ?_
  by_contra hne
  have ha : a ∈ Set.univ \ ({b} : Set (List σ)) := ⟨trivial, hne⟩
  have hab' : (Set.univ \ ({a} : Set (List σ))) = Set.univ \ {b} := congrArg Subtype.val hab
  rw [← hab'] at ha
  exact ha.2 rfl

/-- Every cofinite language over a nonempty alphabet has a presentation, once
strings are countable. -/
theorem cofinite_presentable [Nonempty σ] (F : Generic.LanguageFamily (List σ))
    (hF : Set.range F = cofiniteCollection σ) :
    ∀ i, ∃ x : Generic.Stream (List σ), Generic.Presents x (F i) := by
  intro i
  haveI := countable_of_range_eq_cofinite F hF
  have hmem : F i ∈ cofiniteCollection σ := hF ▸ Set.mem_range_self i
  obtain ⟨D, hD⟩ := hmem
  have hne : (F i).Nonempty := by
    rw [hD]
    exact (Set.infinite_univ.diff D.finite_toSet).nonempty
  obtain ⟨f, hf⟩ := (Set.to_countable (F i)).exists_eq_range hne
  exact ⟨f, hf.symm⟩

/-- CPT25 Remark 3: the cofinite collection has no `k`-layer relative-Angluin
stratification. -/
theorem not_stratification_cofinite [Nonempty σ] (F : Generic.LanguageFamily (List σ))
    (hF : Set.range F = cofiniteCollection σ) (k : ℕ) :
    ¬ ListIdentification.HasAngluinStratification F k := by
  sorry

end GenLimit.SuccinctTraces
