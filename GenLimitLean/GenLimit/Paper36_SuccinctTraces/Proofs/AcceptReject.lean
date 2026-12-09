import GenLimit.Paper36_SuccinctTraces.Proofs.Basic

/-!
# P36 proofs: Section 2 (accept-reject coloring, Example 1, cofinite
collection) and finite collections (p. 10)

* Proposition 6 (p. 7): for `L' ⊊ L` with `L'` reject-extendable, take
  `z ∈ L ∖ L'` and `zy ∈ L'`; the accept-reject colors of the prefix `z`
  differ. So empty tell-tales work.
* Example 1 (p. 8): every `L_i` is prefix-closed, so every trace is constant
  `1`; for `L_∞` and a finite `T`, the language `L_{N+1}` with `N` above all
  lengths in `T` contains `T`, is a proper subset, and has the same traces.
* Finite collections (Angluin 1980): the tell-tale of `F i` collects one
  witness of `F i ∖ F j` for each of the finitely many proper sublanguages.
-/

namespace GenLimit.SuccinctTraces

variable {σ P : Type}

/-! ## Proposition 6 -/

/-- A reject-extendable proper sublanguage has a string whose accept-reject
trace differs. -/
theorem acceptReject_trace_ne {L L' : Set (List σ)} (hL' : RejectExtendable L')
    (h : L' ⊂ L) : ∃ x ∈ L', trace (acceptReject L') x ≠ trace (acceptReject L) x := by
  classical
  obtain ⟨z, hzL, hzL'⟩ := Set.exists_of_ssubset h
  obtain ⟨y, hy⟩ := hL' z hzL'
  refine ⟨z ++ y, hy, trace_ne_of_prefix (List.prefix_append z y) ?_⟩
  simp [acceptReject, hzL, hzL']

/-! ## Example 1 -/

/-- The accept-reject trace of a string of a prefix-closed language is constant
`1`. -/
theorem trace_acceptReject_of_prefixClosed {L : Set (List σ)}
    (hL : ∀ x ∈ L, ∀ w, w <+: x → w ∈ L) {x : List σ} (hx : x ∈ L) :
    trace (acceptReject L) x = List.replicate (x.length + 1) true := by
  classical
  unfold trace
  apply List.eq_replicate_iff.mpr
  refine ⟨by simp [List.length_inits], fun b hb => ?_⟩
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hb
  simp [acceptReject, hL x hx w ((List.mem_inits w x).mp hw)]

/-- Every `L_i` is prefix-closed. -/
theorem exampleOneFamily_prefixClosed (i : ℕ) {x w : List Bool} (hx : x ∈ exampleOneFamily i)
    (hw : w <+: x) : w ∈ exampleOneFamily i := by
  cases i with
  | zero => trivial
  | succ i => exact fun hp => hx (hp.trans hw)

theorem exampleOneFamily_succ_ssubset (i : ℕ) :
    exampleOneFamily (i + 1) ⊂ exampleOneFamily (i + 2) := by
  have hpre : List.replicate (i + 1) true <+: List.replicate (i + 2) true := by
    rw [List.replicate_succ' (n := i + 1)]
    exact List.prefix_append _ _
  refine ⟨fun x hx hp => hx (hpre.trans hp), fun hsub => ?_⟩
  have hmem : List.replicate (i + 1) true ∈ exampleOneFamily (i + 2) := fun hp => by
    have := hp.length_le
    simp at this
  exact hsub hmem (List.prefix_refl _)

theorem exampleOneFamily_succ_ssubset_zero (i : ℕ) :
    exampleOneFamily (i + 1) ⊂ exampleOneFamily 0 :=
  ⟨fun _ _ => trivial, fun hsub => hsub (Set.mem_univ (List.replicate (i + 1) true))
    (List.prefix_refl _)⟩

theorem exampleOneFamily_iUnion : (⋃ i, exampleOneFamily (i + 1)) = exampleOneFamily 0 := by
  show _ = Set.univ
  refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨x.length, fun hp => ?_⟩
  have := hp.length_le
  simp at this

/-- Example 1's languages are regular: `L_∞` with one state, `L_{i+1}` with a
counter of leading `1`s that saturates (accepting sink after a `0`, rejecting
sink after `i + 1` ones). -/
theorem exampleOneFamily_regular (i : ℕ) : Language.IsRegular (exampleOneFamily i) := by
  cases i with
  | zero =>
    exact GenLimit.Support.StringLanguages.isRegular_of_take (n := 0) fun _ _ _ =>
      ⟨fun _ => trivial, fun _ => trivial⟩
  | succ j =>
    refine GenLimit.Support.StringLanguages.isRegular_of_take (n := j + 1) fun x y hxy => ?_
    show ¬ _ <+: x ↔ ¬ _ <+: y
    rw [GenLimit.Support.StringLanguages.prefix_iff_take_eq (List.length_replicate ..),
      GenLimit.Support.StringLanguages.prefix_iff_take_eq (List.length_replicate ..), hxy]

/-- Example 1's languages are infinite: they contain every `0ⁿ`. -/
theorem exampleOneFamily_infinite (i : ℕ) : (exampleOneFamily i).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n => List.replicate n false) ?_ ?_
  · intro m n h
    simpa using congrArg List.length h
  · intro n
    cases i with
    | zero => trivial
    | succ j =>
      intro hp
      have : true ∈ List.replicate n false :=
        hp.subset (List.mem_replicate.mpr ⟨by omega, rfl⟩)
      simp [List.mem_replicate] at this

/-- Example 1: `L_∞` has no trace tell-tale under the accept-reject coloring. -/
theorem exampleOne_not_traceTellTaleCondition :
    ¬ TraceTellTaleCondition exampleOneFamily acceptReject := by
  intro h
  obtain ⟨T, -, hT'⟩ := h 0
  have hsub : (↑T : Set (List Bool)) ⊆ exampleOneFamily (T.sup List.length + 1) := by
    intro t ht hp
    have h1 := hp.length_le
    have h2 : t.length ≤ T.sup List.length := Finset.le_sup (f := List.length) ht
    simp at h1
    omega
  rcases hT' _ (exampleOneFamily_succ_ssubset_zero (T.sup List.length)) with hn | ⟨x, hx, hne⟩
  · exact hn hsub
  · apply hne
    rw [trace_acceptReject_of_prefixClosed (fun y hy w hw => exampleOneFamily_prefixClosed _ hy hw)
        hx,
      trace_acceptReject_of_prefixClosed (fun y hy w hw => exampleOneFamily_prefixClosed 0 hy hw)
        (Set.mem_univ x)]

/-! ## The cofinite collection -/

theorem rejectExtendable_of_mem_cofinite [Nonempty σ] {L : Set (List σ)}
    (hL : L ∈ cofiniteCollection σ) : RejectExtendable L := by
  obtain ⟨D, rfl⟩ := hL
  intro w _
  refine ⟨List.replicate (D.sup List.length + 1) (Classical.arbitrary σ), trivial, fun hmem => ?_⟩
  have h1 : (w ++ List.replicate (D.sup List.length + 1) (Classical.arbitrary σ)).length ≤
      D.sup List.length := Finset.le_sup (f := List.length) (Finset.mem_coe.mp hmem)
  rw [List.length_append, List.length_replicate] at h1
  omega

/-! ## Finite collections -/

/-- A family with finitely many distinct languages satisfies Theorem 1's
condition for every coloring: the tell-tale of `F i` contains a witness of
`F i ∖ F j` for each proper sublanguage `F j`. -/
theorem traceTellTaleCondition_of_finite_range (F : Generic.LanguageFamily (List σ))
    (hF : (Set.range F).Finite) (c : ColoringScheme σ P) : TraceTellTaleCondition F c := by
  classical
  intro i
  have hfin : {L | L ∈ Set.range F ∧ L ⊂ F i}.Finite := hF.subset fun L hL => hL.1
  choose! w hw using fun L (hL : L ⊂ F i) => Set.exists_of_ssubset hL
  refine ⟨hfin.toFinset.image w, ?_, fun j hji => Or.inl fun hsub => ?_⟩
  · intro y hy
    simp only [Finset.coe_image, Set.mem_image, Set.Finite.coe_toFinset] at hy
    obtain ⟨L, ⟨_, hL⟩, rfl⟩ := hy
    exact (hw L hL).1
  · have hmem : w (F j) ∈ (↑(hfin.toFinset.image w) : Set (List σ)) := by
      simp only [Finset.coe_image, Set.Finite.coe_toFinset]
      exact ⟨F j, ⟨⟨j, rfl⟩, hji⟩, rfl⟩
    exact (hw (F j) hji).2 (hsub hmem)

end GenLimit.SuccinctTraces
