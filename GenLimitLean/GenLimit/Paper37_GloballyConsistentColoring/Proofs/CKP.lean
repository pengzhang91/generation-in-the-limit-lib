import GenLimit.Paper37_GloballyConsistentColoring.Proofs.Borel
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn

/-!
# Paper 37 proofs: the [CKP26] trace coloring (Theorem 10, Claim 5.5)

* `ckpTrace_distinguishes'` ([CKP26], footnote 4 corrected to nonempty
  sublanguages). Take `w ∈ L ∖ L'` and the longest prefix `y` of `w` that is a
  prefix of some `x ∈ L'`. Then `f_{L'}(y) < f_L(y)`: either `y = w`
  (membership term), or the next symbol `a` of `w` after `y` is counted for `L`
  and not for `L'`. So the traces of `x` differ at position `|y|`.
* `ckpMap_distinguishable'`: the same along `e`, with `b` injective on the
  traces.
* `claim_5_5'`: each coordinate of `J` is `b` of finitely many labels
  `f_L(y)`, and each label is a Borel function of `L` (membership of countably
  many words).
-/

namespace GenLimit.GloballyConsistentColoring

section CKP

variable {σ : Type} [Fintype σ]

/-- The labels (16) lie in `{0, …, |Σ| + 1}`. -/
theorem ckpLabel_le_card (L : Set (List σ)) (y : List σ) :
    ckpLabel L y ≤ Fintype.card σ + 1 := by
  classical
  unfold ckpLabel
  have h1 : (if y ∈ L then 1 else 0) ≤ 1 := by split <;> omega
  have h2 := Finset.card_filter_le (Finset.univ : Finset σ) (fun a => ∃ q, y ++ a :: q ∈ L)
  rw [Finset.card_univ] at h2
  convert Nat.add_le_add h1 h2 using 1
  omega

/-- The labels (16) are monotone in the language. -/
theorem ckpLabel_mono {L L' : Set (List σ)} (h : L' ⊆ L) (y : List σ) :
    ckpLabel L' y ≤ ckpLabel L y := by
  classical
  unfold ckpLabel
  refine Nat.add_le_add ?_ (Finset.card_le_card ?_)
  · split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h h1) h2
    · exact Nat.zero_le _
    · exact le_rfl
  · intro a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨q, hq⟩
    exact ⟨q, h hq⟩

/-- The strict step: at the longest prefix `y` of `w ∈ L ∖ L'` shared with
`L'`, the label for `L'` is smaller. -/
theorem ckpLabel_lt_of_maximal {L L' : Set (List σ)} (h : L' ⊆ L) {w y : List σ}
    (hwL : w ∈ L) (hwL' : w ∉ L') (hy : y <+: w)
    (hmax : ∀ a : σ, y ++ [a] <+: w → ∀ x ∈ L', ¬ y ++ [a] <+: x) :
    ckpLabel L' y < ckpLabel L y := by
  classical
  have hsub : Finset.univ.filter (fun a : σ => ∃ q, y ++ a :: q ∈ L') ⊆
      Finset.univ.filter (fun a : σ => ∃ q, y ++ a :: q ∈ L) := by
    intro a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨q, hq⟩
    exact ⟨q, h hq⟩
  obtain ⟨t, rfl⟩ := hy
  unfold ckpLabel
  cases t with
  | nil =>
    simp only [List.append_nil] at hwL hwL'
    rw [if_pos hwL, if_neg hwL']
    have := Finset.card_le_card hsub
    omega
  | cons a q =>
    have hm : (if y ∈ L' then 1 else 0) ≤ (if y ∈ L then 1 else 0) := by
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (h h1) h2
      · exact Nat.zero_le _
      · exact le_rfl
    have hlt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2 ⟨a, ?_, ?_⟩)
    · omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨q, hwL⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
      intro q' hq'
      exact hmax a ⟨q, by simp⟩ _ hq' ⟨q', by simp⟩

omit [Fintype σ] in
/-- The longest prefix of `w` that is a prefix of a member of `L'`. -/
theorem exists_maximal_prefix {L' : Set (List σ)} (hL' : L'.Nonempty) (w : List σ) :
    ∃ y, y <+: w ∧ (∃ x ∈ L', y <+: x) ∧
      ∀ a : σ, y ++ [a] <+: w → ∀ x ∈ L', ¬ y ++ [a] <+: x := by
  classical
  let Q : ℕ → Prop := fun k => ∃ x ∈ L', w.take k <+: x
  have hQ0 : Q 0 := by
    obtain ⟨x, hx⟩ := hL'
    exact ⟨x, hx, by simp⟩
  have hk : Q (Nat.findGreatest Q w.length) := Nat.findGreatest_spec (Nat.zero_le _) hQ0
  refine ⟨w.take (Nat.findGreatest Q w.length), List.take_prefix _ _, hk,
    fun a ha x hx hax => ?_⟩
  have hkle : Nat.findGreatest Q w.length ≤ w.length := Nat.findGreatest_le _
  have hlen : Nat.findGreatest Q w.length + 1 ≤ w.length := by
    have := ha.length_le
    simp only [List.length_append, List.length_take, List.length_singleton] at this
    omega
  have heq : w.take (Nat.findGreatest Q w.length + 1) =
      w.take (Nat.findGreatest Q w.length) ++ [a] := by
    have h' := List.prefix_iff_eq_take.1 ha
    rw [h']
    congr 1
    simp only [List.length_append, List.length_take, List.length_singleton]
    omega
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hlen ⟨x, hx, heq ▸ hax⟩

/-- The entry of the trace (17) of `x` at position `|y|`, for a prefix `y` of
`x`, is the label of `y`. -/
theorem ckpTrace_getElem?_of_prefix (L : Set (List σ)) {x y : List σ} (h : y <+: x) :
    (ckpTrace L x)[y.length]? = some (ckpLabel L y) := by
  have hlen : y.length < x.inits.length := by
    rw [List.length_inits]
    have := h.length_le
    omega
  unfold ckpTrace
  rw [List.getElem?_map, List.getElem?_eq_getElem hlen, List.getElem_inits,
    ← List.prefix_iff_eq_take.1 h]
  rfl

/-- [CKP26]: the trace coloring distinguishes every nonempty proper
sublanguage. -/
theorem ckpTrace_distinguishes' (L L' : Set (List σ)) (hL' : L'.Nonempty) (hss : L' ⊂ L) :
    ∃ x ∈ L', ckpTrace L' x ≠ ckpTrace L x := by
  obtain ⟨w, hwL, hwL'⟩ := Set.exists_of_ssubset hss
  obtain ⟨y, hyw, ⟨x, hx, hyx⟩, hmax⟩ := exists_maximal_prefix hL' w
  refine ⟨x, hx, fun heq => ?_⟩
  have hlt := ckpLabel_lt_of_maximal hss.1 hwL hwL' hyw hmax
  have h1 := ckpTrace_getElem?_of_prefix L' hyx
  rw [heq, ckpTrace_getElem?_of_prefix L hyx] at h1
  exact hlt.ne' (Option.some_injective _ h1)

/-- The traces are nonempty sequences over `{0, …, |Σ| + 1}`, where `b` is
injective. -/
theorem ckpTrace_mem_dom (L : Set (List σ)) (x : List σ) :
    ckpTrace L x ∈ {l : List ℕ | l ≠ [] ∧ ∀ v ∈ l, v ≤ Fintype.card σ + 1} := by
  refine ⟨List.ne_nil_of_length_pos (by simp [ckpTrace]), fun v hv => ?_⟩
  unfold ckpTrace at hv
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hv
  exact ckpLabel_le_card L y

/-- The color of `x ∈ L` under the map of Theorem 10 is the encoded trace of
the word `e⁻¹(x)` in `e⁻¹(L)`. -/
theorem borelScheme_ckpMap_apply (e : List σ ≃ ℕ) (b : List ℕ → ℕ) {L : Set ℕ}
    (hL : L.Infinite) {x : ℕ} (hx : x ∈ L) :
    borelScheme (ckpMap e b) L x = b (ckpTrace (e ⁻¹' L) (e.symm x)) := by
  classical
  unfold borelScheme
  rw [dif_pos hL]
  unfold ckpMap ckpTerminal InfSet.enum
  rw [Nat.nth_count (p := (· ∈ L)) hx]

/-- The distinguishability half of Theorem 10. -/
theorem ckpMap_distinguishable' (e : List σ ≃ ℕ) (b : List ℕ → ℕ)
    (hb : Set.InjOn b {l | l ≠ [] ∧ ∀ v ∈ l, v ≤ Fintype.card σ + 1}) :
    DistinguishableColoring infiniteLanguages (borelScheme (ckpMap e b)) := by
  intro L hL L' hL' hss
  have hss' : e ⁻¹' L' ⊂ e ⁻¹' L := by
    refine ⟨Set.preimage_mono hss.1, fun h => hss.2 fun x hx => ?_⟩
    have := h (show e.symm x ∈ e ⁻¹' L by simpa using hx)
    simpa using this
  have hne : (e ⁻¹' L').Nonempty := by
    obtain ⟨x, hx⟩ := Set.Infinite.nonempty hL'
    exact ⟨e.symm x, by simpa using hx⟩
  obtain ⟨w, hw, hdiff⟩ := ckpTrace_distinguishes' (e ⁻¹' L) (e ⁻¹' L') hne hss'
  refine ⟨e w, hw, fun heq => hdiff ?_⟩
  rw [borelScheme_ckpMap_apply e b hL' hw, borelScheme_ckpMap_apply e b hL (hss.1 hw),
    Equiv.symm_apply_apply] at heq
  exact hb (ckpTrace_mem_dom _ _) (ckpTrace_mem_dom _ _) heq

/-- The label `f_L(y)` is a Borel function of `L ∈ [ℕ]^ω` (proof of Claim 5.5:
the map `F_p`). -/
theorem measurable_ckpLabel (e : List σ ≃ ℕ) (y : List σ) :
    Measurable fun X : InfSet => ckpLabel (e ⁻¹' X.carrier) y := by
  classical
  let G : Prop × (σ → Prop) → ℕ := fun q => (if q.1 then 1 else 0) + (Finset.univ.filter q.2).card
  have hG : Measurable G := Measurable.of_discrete
  have hpair : Measurable fun X : InfSet =>
      ((y ∈ e ⁻¹' X.carrier), fun a : σ => ∃ q, y ++ a :: q ∈ e ⁻¹' X.carrier) :=
    (InfSet.measurable_mem (e y)).prodMk (measurable_pi_lambda _ fun a =>
      Measurable.exists fun q => InfSet.measurable_mem (e (y ++ a :: q)))
  exact hG.comp hpair

/-- Claim 5.5 (p. 23): the map `J` of Theorem 10 is Borel, for any `e` and `b`. -/
theorem claim_5_5' (e : List σ ≃ ℕ) (b : List ℕ → ℕ) : BorelMap (ckpMap e b) := by
  refine borelMap_of_coord fun i n => ?_
  have hlist : ∀ l : List (List σ),
      Measurable fun X : InfSet => b (l.map fun y => ckpLabel (e ⁻¹' X.carrier) y) := by
    intro l
    have hv : Measurable fun X : InfSet => fun k : Fin l.length =>
        ckpLabel (e ⁻¹' X.carrier) l[(k : ℕ)] :=
      measurable_pi_lambda _ fun k => measurable_ckpLabel e l[(k : ℕ)]
    have hg : Measurable fun v : Fin l.length → ℕ => b (List.ofFn v) := Measurable.of_discrete
    have hfun : (fun X : InfSet => b (l.map fun y => ckpLabel (e ⁻¹' X.carrier) y)) =
        (fun v : Fin l.length → ℕ => b (List.ofFn v)) ∘
          (fun X : InfSet => fun k : Fin l.length => ckpLabel (e ⁻¹' X.carrier) l[(k : ℕ)]) := by
      funext X
      simp only [Function.comp_apply]
      rw [List.ofFn_getElem_eq_map l (fun y => ckpLabel (e ⁻¹' X.carrier) y)]
    rw [hfun]
    exact hg.comp hv
  have : {X : InfSet | ckpMap e b X i = n} = ⋃ m : ℕ, {X : InfSet | X.enum i = m} ∩
      {X | b ((e.symm m).inits.map fun y => ckpLabel (e ⁻¹' X.carrier) y) = n} := by
    ext X
    simp only [ckpMap, ckpTerminal, ckpTrace, Set.mem_setOf_eq, Set.mem_iUnion,
      Set.mem_inter_iff]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨m, hm, h⟩ => hm ▸ h⟩
  rw [this]
  exact MeasurableSet.iUnion fun m =>
    (InfSet.measurable_enum i (measurableSet_singleton m)).inter
      (hlist _ (measurableSet_singleton n))

end CKP

end GenLimit.GloballyConsistentColoring
