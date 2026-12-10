import GenLimit.Paper45_PrivateUniformGeneration.Results.Overview
import GenLimit.Paper02_LearningTheory.Closure
import GenLimit.Paper24_PriceOfPrivacy.Resampling
import GenLimit.Paper25_PrivateGenerationAndIdentification.ClosureGeneration

/-!
# Private uniform generation: bridges

Links between the paper-local notions and the library:
* Core `ClosureDimension`: the signed comparison `CDimLT` against
  `ClosureDimensionAtMost`, `HasClosureDimension` and
  `HasFiniteClosureDimension`.
* P02 (Li–Raman–Tewari): the randomized one-shot model of Definition 3.1
  against Core's stream model `Generic.UniformlyGeneratable`.
* P24 (Li–Han–Jiang–Gao): P24's PMF-based `PrivateAt` on ordered samples is
  the library's `Privacy.DifferentiallyPrivate` on `Fin n`-indexed datasets.
* P25 (Mehrotra–Velegkas–Yu–Zhou): P25 already uses
  `Privacy.DifferentiallyPrivate`; its `SubcollectionClosureBound` gives
  `CDimLT`, and finite collections are privately uniformly generatable in
  this paper's sense.
-/

namespace GenLimit.PrivateUniformGeneration.Bridges

open MeasureTheory GenLimit.Generic GenLimit.PrivateUniformGeneration
open scoped ENNReal

universe u

variable {X : Type u}

/-! ## Core closure dimension -/

/-- For `n ≥ 1`, the paper's `CDim(C) < n` is Core's
`ClosureDimensionAtMost C (n - 1)`. -/
theorem cdimLT_iff_closureDimensionAtMost {C : LanguageClass X} {n : ℕ} (hn : 1 ≤ n) :
    CDimLT C n ↔ ClosureDimensionAtMost C (n - 1) := by
  constructor
  · intro h T hT hV
    exact h T (by omega) hV
  · intro h T hT hV
    exact h T (by omega) hV

/-- Finite closure dimension in Core's sense is `CDim(C) < n` for some `n`. -/
theorem hasFiniteClosureDimension_iff_exists_cdimLT {C : LanguageClass X} :
    HasFiniteClosureDimension C ↔ ∃ n, CDimLT C n := by
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨d + 1, fun T hT hV => hd.1 T (by omega) hV⟩
  · rintro ⟨n, h⟩
    apply finite_closure_dimension_iff_not_infinite.mpr
    intro hinf
    obtain ⟨S, hS, hW⟩ := hinf n
    exact (h S hS hW.1) hW.2

/-- The empty sample has the whole class as version space. -/
theorem commonCore_empty (C : LanguageClass X) : commonCore C ∅ = ⋂₀ C := by
  ext x
  simp [commonCore, versionSpace, Set.mem_sInter]

/-- The paper's case `CDim(C) = -1` is `CDimLT C 0`, i.e. `⋂ C` is infinite. -/
theorem cdimLT_zero_iff {C : LanguageClass X} (hne : C.Nonempty) :
    CDimLT C 0 ↔ (⋂₀ C).Infinite := by
  constructor
  · intro h
    obtain ⟨L, hL⟩ := hne
    have := h ∅ le_rfl ⟨L, hL, by simp⟩
    rwa [commonCore_empty] at this
  · intro h T _ _
    refine h.mono fun x hx L hL => ?_
    exact hx L hL.1

/-- When `⋂ C` is finite, the paper's `CDim(C) ≥ 0` equals Core's value `c`,
and `CDim(C) < n ↔ c < n`. -/
theorem cdimLT_iff_lt {C : LanguageClass X} (hne : C.Nonempty) (hfin0 : (⋂₀ C).Finite)
    {c : ℕ} (hc : HasClosureDimension C c) (n : ℕ) : CDimLT C n ↔ c < n := by
  constructor
  · intro h
    by_contra hle
    push_neg at hle
    rcases hc.2 with rfl | ⟨S, hS, hW⟩
    · have h0 : n = 0 := by omega
      subst h0
      exact ((cdimLT_zero_iff hne).1 h) hfin0
    · exact (h S (hS ▸ hle) hW.1) hW.2
  · intro hcn T hT hV
    exact hc.1 T (by omega) hV

/-! ## P02: the randomized one-shot model against Core's stream model -/

/-- Definition 3.1 (randomized, one-shot, infinite output) and Core's stream
notion of uniform generation (P02) define the same classes: both are
equivalent to finite closure dimension. -/
theorem uniformlyGeneratableRand_iff_uniformlyGeneratable [Countable X] [Nonempty X]
    {C : LanguageClass X} (hne : C.Nonempty) (hU : UUS C) :
    UniformlyGeneratableRand C ↔ Generic.UniformlyGeneratable C :=
  (Results.theorem_3_3 hne hU).trans
    (LiRamanTewari.uniform_generatability_iff_finite_closure_dimension hU).symm

/-- Private uniform generatability implies Core's (non-private, stream)
uniform generatability. The proof uses only Lemma 6.3, not the cited BNSV15
bounds behind Theorem 1.1 (⇒). -/
theorem uniformlyGeneratable_of_private [Countable X] [Nonempty X]
    {C : LanguageClass X} (hne : C.Nonempty) (hU : UUS C)
    (h : PrivatelyUniformlyGeneratable C) : Generic.UniformlyGeneratable C := by
  refine (LiRamanTewari.uniform_generatability_iff_finite_closure_dimension hU).2 ?_
  obtain ⟨n₀, _, A, δ, _, _, hA⟩ := h
  exact hasFiniteClosureDimension_iff_exists_cdimLT.2 ⟨n₀, Results.lemma_6_3 (hA n₀ le_rfl).2⟩

/-! ## P02: Littlestone dimension and Section 7

Section 7 (p. 26) phrases these through private PAC learnability, which the
library does not formalize; via the cited equivalence of private
learnability with finite Littlestone dimension, they become the two
statements below. -/

/-- Section 7: for a uniformly generatable class, finite Littlestone
dimension of `C∞∩` gives private uniform generatability. -/
theorem privatelyUniformlyGeneratable_of_littlestone [Countable X] {C : LanguageClass X}
    (hne : C.Nonempty) (hU : UUS C) (hCD : HasFiniteClosureDimension C) {ℓ : ℕ}
    (hℓ : LiRamanTewari.HasShatteredLittlestoneTree (infClosure C) ℓ)
    (hℓ1 : ¬ LiRamanTewari.HasShatteredLittlestoneTree (infClosure C) (ℓ + 1)) :
    PrivatelyUniformlyGeneratable C :=
  Results.theorem_1_1_mpr hne hU
    ⟨hCD, ne_top_of_le_ne_top (ENat.coe_ne_top _) (Results.lemma_C_3 hℓ hℓ1)⟩

/-- Section 7: the converse fails. Lemma C.2's class is privately uniformly
generatable while `C∞∩` has infinite Littlestone dimension. -/
theorem private_not_imp_littlestone :
    ∃ (Y : Type) (_ : Countable Y) (C : LanguageClass Y), C.Nonempty ∧ UUS C ∧
      PrivatelyUniformlyGeneratable C ∧
      LiRamanTewari.HasInfiniteLittlestoneDimension (infClosure C) := by
  let R : ℕ → Set ℕ := fun r => {n | n % 3 = r}
  have hR : ∀ r, r < 3 → (R r).Infinite := fun r hr =>
    Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 3 * k + r)
      (fun a b h => by simp only at h; omega) fun k => by
        show (3 * k + r) % 3 = r
        omega
  have hdisj : ∀ r r', r ≠ r' → Disjoint (R r) (R r') := fun r r' h =>
    Set.disjoint_left.2 fun n h1 h2 => h (h1.symm.trans h2)
  have hcover : R 0 ∪ R 1 ∪ R 2 = Set.univ := by
    ext n
    simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true, R]
    omega
  obtain ⟨hCD, -, hNB, hL, hclos⟩ := Results.lemma_C_2 (hR 0 (by norm_num)) (hR 1 (by norm_num))
    (hR 2 (by norm_num)) (hdisj 0 1 (by norm_num)) (hdisj 0 2 (by norm_num))
    (hdisj 1 2 (by norm_num)) hcover
  set C := Examples.finiteExtensionClass (R 0) (R 1) (R 2)
  have hU : UUS C := by
    rintro L (⟨F, -, -, rfl⟩ | hL)
    · exact (hR 1 (by norm_num)).mono Set.subset_union_left
    · rw [Set.mem_singleton_iff.1 hL]; exact hR 2 (by norm_num)
  have hne : C.Nonempty := ⟨R 2, Or.inr rfl⟩
  refine ⟨ℕ, inferInstance, C, hne, hU,
    Results.theorem_1_1_mpr hne hU ⟨⟨0, hCD⟩, by rw [hNB]; exact ENat.one_ne_top⟩, ?_⟩
  rw [hclos]
  exact hL

/-! ## P24: discrete privacy on ordered samples -/

/-- Splitting `List.ofFn w` at a coordinate `j` where `w` may differ from `u`. -/
theorem ofFn_eq_split {Z : Type*} {n : ℕ} (u w : Fin n → Z) (j : Fin n)
    (hw : ∀ i, i ≠ j → w i = u i) :
    List.ofFn w = (List.ofFn u).take j ++ w j :: (List.ofFn u).drop (j + 1) := by
  have htake : (List.ofFn w).take j = (List.ofFn u).take j := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_take, List.getElem_ofFn]
    apply hw
    intro h
    simp only [List.length_take, List.length_ofFn] at h1
    rw [Fin.ext_iff] at h
    simp only at h
    omega
  have hdrop : (List.ofFn w).drop (j + 1) = (List.ofFn u).drop (j + 1) := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_drop, List.getElem_ofFn]
    apply hw
    intro h
    rw [Fin.ext_iff] at h
    simp only at h
    omega
  rw [← htake, ← hdrop]
  conv_lhs => rw [← List.take_append_drop j (List.ofFn w)]
  rw [List.drop_eq_getElem_cons (by simp)]
  simp

/-- P24's approximate privacy `PrivateAt ε δ n` for a PMF-valued algorithm on
lists is the library's replacement privacy on `Fin n`-indexed datasets, for a
discrete output space and `ε, δ ≥ 0`. -/
theorem privateAt_iff_differentiallyPrivate {Z Y : Type*} [MeasurableSpace Y]
    [DiscreteMeasurableSpace Y] (A : List Z → PMF Y) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (n : ℕ) :
    PriceOfPrivacy.PrivateAt ε δ n A ↔
      Privacy.DifferentiallyPrivate ε (ENNReal.ofReal δ)
        (fun S : Fin n → Z => (A (List.ofFn S)).toMeasure) := by
  have hmeas : ∀ (p : PMF Y) (E : Set Y), p.toMeasure E = p.toOuterMeasure E := fun p E =>
    p.toMeasure_apply_eq_toOuterMeasure_apply (DiscreteMeasurableSpace.forall_measurableSet E)
  have key : ∀ (p p' : PMF Y) (E : Set Y),
      DiscreteIID.probability p E ≤ Real.exp ε * DiscreteIID.probability p' E + δ ↔
      p.toMeasure E ≤ ENNReal.ofReal (Real.exp ε) * p'.toMeasure E + ENNReal.ofReal δ := by
    intro p p' E
    have h1 : p.toOuterMeasure E ≠ ⊤ := by rw [← hmeas]; exact measure_ne_top _ _
    have h2 : p'.toOuterMeasure E ≠ ⊤ := by rw [← hmeas]; exact measure_ne_top _ _
    have e1 : p.toMeasure E = ENNReal.ofReal (DiscreteIID.probability p E) := by
      rw [hmeas, DiscreteIID.probability, ENNReal.ofReal_toReal h1]
    have e2 : p'.toMeasure E = ENNReal.ofReal (DiscreteIID.probability p' E) := by
      rw [hmeas, DiscreteIID.probability, ENNReal.ofReal_toReal h2]
    have hnn : 0 ≤ DiscreteIID.probability p' E := ENNReal.toReal_nonneg
    rw [e1, e2, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_add (mul_nonneg (Real.exp_pos _).le hnn) hδ,
      ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg (Real.exp_pos _).le hnn) hδ)]
  constructor
  · rintro h u v ⟨j, hj⟩ E -
    have hu := ofFn_eq_split u u j fun _ _ => rfl
    have hv := ofFn_eq_split u v j fun i hi => (hj i hi).symm
    simp only
    rw [hu, hv]
    exact (key _ _ E).1 (h _ _ _ _ (by simp; omega) E)
  · intro h pre x y post hlen F
    subst hlen
    let u : Fin (pre.length + post.length + 1) → Z := fun i =>
      (pre ++ x :: post)[i.val]'(by simp; omega)
    let v : Fin (pre.length + post.length + 1) → Z := fun i =>
      (pre ++ y :: post)[i.val]'(by simp; omega)
    have hu : List.ofFn u = pre ++ x :: post :=
      List.ext_getElem (by simp; omega) fun i h1 h2 => by rw [List.getElem_ofFn]
    have hv : List.ofFn v = pre ++ y :: post :=
      List.ext_getElem (by simp; omega) fun i h1 h2 => by rw [List.getElem_ofFn]
    have hnb : Privacy.Neighbors u v := by
      refine ⟨⟨pre.length, by omega⟩, fun i hi => ?_⟩
      have hi' : i.val ≠ pre.length := fun h => hi (Fin.ext h)
      simp only [u, v, List.getElem_append]
      split_ifs with h
      · rfl
      · rw [List.getElem_cons, List.getElem_cons]
        split_ifs with h'
        · omega
        · rfl
    have := h u v hnb F (DiscreteMeasurableSpace.forall_measurableSet F)
    simp only [hu, hv] at this
    exact (key _ _ F).2 this

/-! ## P25: closure bounds and finite collections -/

/-- P25's natural bound on subcollection intersections gives `CDim(C) < d + 1`. -/
theorem cdimLT_of_subcollectionClosureBound {C : Set (Set X)} {d : ℕ}
    (h : PrivateLimit.SubcollectionClosureBound C d) : CDimLT C (d + 1) := by
  have hd := PrivateLimit.closureBound_of_subcollections h
  intro T hT hV
  exact hd T (by omega) hV

/-- Finite classes have finite nested branching dimension (labels strictly
decrease along some root-to-leaf path inside the finite family `C∞∩`). -/
theorem nbdim_ne_top_of_finite {C : LanguageClass X} (hC : C.Finite) : NBDim C ≠ ⊤ := by
  have hfinI : (infClosure C).Finite := by
    refine (hC.powerset.image fun F => ⋂₀ F).subset ?_
    rintro K ⟨F, hF, -, rfl, -⟩
    exact ⟨F, hF, rfl⟩
  let N : Set X → ℕ := fun K => {L | L ∈ infClosure C ∧ L ⊆ K}.ncard
  have hNle : ∀ K, N K ≤ (infClosure C).ncard := fun K =>
    Set.ncard_le_ncard (fun L hL => hL.1) hfinI
  have key : ∀ (d : ℕ) (T : LTree X), IsNBTree C ⊤ d T → d ≤ N T.label := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro T hT
      rcases d with _ | _ | d
      · exact Nat.zero_le _
      · have : N T.label ≠ 0 :=
          Set.ncard_ne_zero_of_mem ⟨hT.label_mem, le_rfl⟩ (hfinI.subset fun L hL => hL.1)
        omega
      · obtain ⟨hl, ⟨i0⟩, -, hsub, hfin, hch⟩ := hT
        have hex : ∃ i, (T.child i).label ≠ T.label := by
          by_contra hno
          push_neg at hno
          haveI : Nonempty T.Idx := ⟨i0⟩
          have : (⋂ i, (T.child i).label) = T.label := by
            simp only [hno, Set.iInter_const]
          exact infinite_of_mem_infClosure hl (by rw [← this]; exact hfin)
        obtain ⟨i, hi⟩ := hex
        have h1 := ih (d + 1) (by omega) (T.child i) (hch i)
        have hss : {L | L ∈ infClosure C ∧ L ⊆ (T.child i).label} ⊂
            {L | L ∈ infClosure C ∧ L ⊆ T.label} := by
          refine ⟨fun L hL => ⟨hL.1, hL.2.trans (hsub i)⟩, fun hle => hi ?_⟩
          exact (hsub i).antisymm (hle ⟨hl, le_rfl⟩).2
        have h2 : N (T.child i).label < N T.label :=
          Set.ncard_lt_ncard hss (hfinI.subset fun L hL => hL.1)
        omega
  intro htop
  have : NBDim C ≤ (infClosure C).ncard := by
    rw [NBDim, NBDimK_le_iff]
    intro d T hT
    exact_mod_cast (key d T hT).trans (hNle _)
  rw [htop] at this
  exact ENat.coe_ne_top _ (top_le_iff.1 this)

/-- Finite collections, the setting of P25's finite-collection results, are
privately uniformly generatable in the sense of Section 3.2. -/
theorem privatelyUniformlyGeneratable_of_finite [Countable X] {C : LanguageClass X}
    (hne : C.Nonempty) (hU : UUS C) (hC : C.Finite) : PrivatelyUniformlyGeneratable C :=
  Results.theorem_1_1_mpr hne hU
    ⟨finite_language_class_has_finite_closure_dimension hC, nbdim_ne_top_of_finite hC⟩

end GenLimit.PrivateUniformGeneration.Bridges
