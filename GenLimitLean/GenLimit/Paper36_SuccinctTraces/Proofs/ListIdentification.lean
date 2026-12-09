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
  classical
  rintro ⟨layers, hlen, hcov, hrel⟩
  haveI : Infinite (List σ) := inferInstance
  have hidx : ∀ D : Finset (List σ), ∃ i, F i = Set.univ \ (↑D : Set (List σ)) := fun D => by
    have : Set.univ \ (↑D : Set (List σ)) ∈ cofiniteCollection σ := ⟨D, rfl⟩
    rw [← hF] at this
    exact this
  choose idx hidx using hidx
  have htell : ∀ (i m : ℕ), ∃ T : Finset (List σ), (i ∈ layers.getD m ∅ → m < k →
      ListIdentification.IsRelativeTellTale F (layers.getD m ∅) i T) := by
    intro i m
    by_cases h : i ∈ layers.getD m ∅ ∧ m < k
    · have hmem : layers.getD m ∅ ∈ layers := by
        rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact h.2)]
        exact List.getElem_mem _
      obtain ⟨T, hT⟩ := hrel _ hmem i h.1
      exact ⟨T, fun _ _ => hT⟩
    · exact ⟨∅, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose Tell hTell using htell
  obtain ⟨D, B, u, hD, hB, hu⟩ : ∃ (D B : ℕ → Finset (List σ)) (u : ℕ → List σ),
      (∀ t, D (t + 1) = insert (u t) (D t)) ∧
      (∀ t, B (t + 1) = B t ∪ (Finset.range k).biUnion (fun m => Tell (idx (D t)) m)) ∧
      ∀ t, u t ∉ D t ∪ B (t + 1) := by
    let step : Finset (List σ) × Finset (List σ) → Finset (List σ) × Finset (List σ) := fun p =>
      (insert (Classical.choose (Infinite.exists_notMem_finset
        (p.1 ∪ (p.2 ∪ (Finset.range k).biUnion (fun m => Tell (idx p.1) m))))) p.1,
       p.2 ∪ (Finset.range k).biUnion (fun m => Tell (idx p.1) m))
    let S : ℕ → Finset (List σ) × Finset (List σ) := fun t => Nat.rec (∅, ∅) (fun _ p => step p) t
    refine ⟨fun t => (S t).1, fun t => (S t).2,
      fun t => Classical.choose (Infinite.exists_notMem_finset
        ((S t).1 ∪ ((S t).2 ∪ (Finset.range k).biUnion (fun m => Tell (idx (S t).1) m)))),
      fun t => rfl, fun t => rfl, fun t => ?_⟩
    exact Classical.choose_spec (Infinite.exists_notMem_finset
        ((S t).1 ∪ ((S t).2 ∪ (Finset.range k).biUnion (fun m => Tell (idx (S t).1) m))))
  have hBmono : ∀ s t, s ≤ t → B s ⊆ B t := by
    intro s t hst
    induction t, hst using Nat.le_induction with
    | base => exact Finset.Subset.refl _
    | succ t _ ih => rw [hB t]; exact ih.trans Finset.subset_union_left
  have hTB : ∀ t m, m < k → Tell (idx (D t)) m ⊆ B (t + 1) := by
    intro t m hm x hx
    rw [hB t]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr hm, hx⟩)
  have hkeep : ∀ t t', t ≤ t' → ∀ x ∈ D t', x ∈ D t ∨ x ∉ B (t + 1) := by
    intro t t' htt'
    induction t', htt' using Nat.le_induction with
    | base => exact fun x hx => Or.inl hx
    | succ t' ht ih =>
      intro x hx
      rw [hD t', Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · right
        intro hxB
        exact hu t' (Finset.mem_union_right _ (hBmono (t + 1) (t' + 1) (by omega) hxB))
      · exact ih x hx
  have hDmono : ∀ s t, s ≤ t → D s ⊆ D t := by
    intro s t hst
    induction t, hst using Nat.le_induction with
    | base => exact Finset.Subset.refl _
    | succ t _ ih => rw [hD t]; exact ih.trans (Finset.subset_insert _ _)
  have hg : ∀ t : ℕ, ∃ m : Fin k, idx (D t) ∈ layers.getD m.val ∅ := by
    intro t
    obtain ⟨I, hI, hiI⟩ := hcov (idx (D t))
    obtain ⟨n, hn, hnI⟩ := List.getElem_of_mem hI
    exact ⟨⟨n, hlen ▸ hn⟩, by rw [List.getD_eq_getElem _ _ hn, hnI]; exact hiI⟩
  choose g hg using hg
  have key : ∀ t t', t < t' → g t = g t' → False := by
    intro t t' htt' hgg
    have hm := (g t).isLt
    obtain ⟨hT1, hT2⟩ := hTell (idx (D t)) (g t).val (hg t) hm
    have hFt : F (idx (D t)) = Set.univ \ (↑(D t) : Set (List σ)) := hidx _
    have hFt' : F (idx (D t')) = Set.univ \ (↑(D t') : Set (List σ)) := hidx _
    have hsub : (↑(Tell (idx (D t)) (g t).val) : Set (List σ)) ⊆ F (idx (D t')) := by
      intro x hx
      rw [hFt']
      refine ⟨trivial, fun hxD => ?_⟩
      have hxD' : x ∈ D t' := hxD
      have hxF : x ∈ F (idx (D t)) := hT1 hx
      rw [hFt] at hxF
      rcases hkeep t t' htt'.le x hxD' with h1 | h1
      · exact hxF.2 h1
      · exact h1 (hTB t _ hm hx)
    have hle : F (idx (D t')) ⊆ F (idx (D t)) := by
      rw [hFt, hFt']
      intro x hx
      exact ⟨trivial, fun h => hx.2 (hDmono t t' htt'.le h)⟩
    have hmem' : idx (D t') ∈ layers.getD (g t).val ∅ := by rw [hgg]; exact hg t'
    have hfull := hT2 (idx (D t')) hmem' hsub hle
    have hut : u t ∈ F (idx (D t)) := by
      rw [hFt]
      exact ⟨trivial, fun h => hu t (Finset.mem_union_left _ h)⟩
    have := hfull hut
    rw [hFt'] at this
    exact this.2 (hDmono (t + 1) t' (by omega) (by rw [hD t]; exact Finset.mem_insert_self _ _))
  obtain ⟨a, b, hab, hgab⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun t : Fin (k + 1) => g t.val) (by simp)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
  · exact key _ _ h hgab
  · exact key _ _ h hgab.symm

end GenLimit.SuccinctTraces
