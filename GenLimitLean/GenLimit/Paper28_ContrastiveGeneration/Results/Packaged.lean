import GenLimit.Paper28_ContrastiveGeneration.Results.Overview
import Mathlib.Data.ENat.Lattice
import Mathlib.Tactic.IntervalCases

/-!
# Paper 28: packaged results outside the reviewed Overview

Additional paper-facing statements for Li--Han--Jiang--Gao,
*Contrastive Identification and Generation in the Limit* (arXiv:2605.06211v1).
They package results that were previously only reachable by composing
existing declarations, and add the source items that had no Lean statement:

* Lemma 4.4, final sentence (mutual non-eliminability gives confusability);
* Lemma 4.6, strictness on UUS classes;
* Definitions 5.1 and 5.3 with the source's bottom value and its single
  `ℕ∞`-valued closure dimension, with bridges to the existing finite-bound
  predicates and a numerical form of Theorem 5.4;
* Example 5.7 (explicit hollow edge sets, infinite closure dimension);
* Example 5.9 under the appendix's repaired assumptions;
* Proposition B.1, Proposition D.1 and Example D.2;
* Algorithm 1 with fixed-enumeration tie-breaking, and the extension
  statement of Example 6.7;
* Definition E.1 and Remark E.2 (corrupted contrastive generation and the
  identify-then-generate lift).

Nothing in this file changes an existing declaration.  The reviewed facade
`Results/Overview.lean` is untouched.
-/

namespace GenLimit.ContrastiveGeneration.Results

variable {α : Type*}

/-! ## Lemma 4.4: mutual non-eliminability implies confusability -/

/-- Lemma 4.4, final sentence.  If each hypothesis is non-eliminable from the
other, one contrastive presentation is valid for both.  The shared stream
interleaves the two witnessing presentations, so no countability or
enumeration is needed. -/
theorem lemma_4_4_mutual_nonEliminable {h g : Set α}
    (hgh : NotEliminableFrom g h) (hhg : NotEliminableFrom h g) :
    AdmitCommonPresentation h g := by
  obtain ⟨s, ⟨hsCross, hsCover⟩, hsg⟩ := hgh
  obtain ⟨u, ⟨huCross, huCover⟩, huh⟩ := hhg
  refine ⟨fun n => if n % 2 = 0 then s (n / 2) else u (n / 2),
    ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro n
    by_cases hn : n % 2 = 0
    · simp only [hn, if_true]
      exact hsCross _
    · simp only [hn, if_false]
      exact huh _
  · intro x hx
    obtain ⟨m, hm⟩ := hsCover hx
    refine ⟨2 * m, ?_⟩
    have h1 : 2 * m % 2 = 0 := by omega
    have h2 : 2 * m / 2 = m := by omega
    simp only [h1, h2, if_true]
    exact hm
  · intro n
    by_cases hn : n % 2 = 0
    · simp only [hn, if_true]
      exact hsg _
    · simp only [hn, if_false]
      exact huCross _
  · intro x hx
    obtain ⟨m, hm⟩ := huCover hx
    refine ⟨2 * m + 1, ?_⟩
    have h1 : ¬(2 * m + 1) % 2 = 0 := by omega
    have h2 : (2 * m + 1) / 2 = m := by omega
    simp only [h1, h2, if_false]
    exact hm

/-- Lemma 4.4, consequence of confusability.  Two distinct supports that are
mutually non-eliminable cannot both be identified by one contrastive
identifier: on the shared presentation it converges to a single index. -/
theorem lemma_4_4_mutual_nonEliminable_not_identifiable
    (F : Generic.LanguageFamily α) {i j : ℕ} (hne : F i ≠ F j)
    (hji : NotEliminableFrom (F j) (F i))
    (hij : NotEliminableFrom (F i) (F j)) :
    ¬ContrastivelyIdentifiable F := by
  rintro ⟨I, hI⟩
  obtain ⟨stream, hsi, hsj⟩ := lemma_4_4_mutual_nonEliminable hji hij
  obtain ⟨ji, hji', Ti, hTi⟩ := hI i stream hsi
  obtain ⟨jj, hjj', Tj, hTj⟩ := hI j stream hsj
  have hidx : ji = jj :=
    (hTi (max Ti Tj) (le_max_left _ _)).symm.trans
      (hTj (max Ti Tj) (le_max_right _ _))
  apply hne
  rw [← hji', ← hjj', hidx]

/-! ## Lemma 4.6: strictness on UUS classes -/

/-- The disjoint even/odd family consists of proper nontrivial supports. -/
theorem disjointFamily_allProperNontrivial :
    AllProperNontrivial disjointFamily := by
  intro i
  refine ⟨(disjointFamily_infinite i).nonempty, ?_⟩
  cases i with
  | zero =>
    obtain ⟨y, hy⟩ := oddSupport_infinite.nonempty
    exact ⟨y, fun he => Set.disjoint_left.mp evenSupport_disjoint_oddSupport he hy⟩
  | succ k =>
    obtain ⟨y, hy⟩ := evenSupport_infinite.nonempty
    exact ⟨y, fun ho => Set.disjoint_left.mp evenSupport_disjoint_oddSupport hy ho⟩

/-- Lemma 4.6, strictness witness: the disjoint-support family is not
contrastively identifiable, because the stream `{2n, 2n+1}` is valid for
both of its supports. -/
theorem disjointFamily_not_contrastivelyIdentifiable :
    ¬ContrastivelyIdentifiable disjointFamily := by
  rintro ⟨I, hI⟩
  obtain ⟨j₀, hj₀, T₀, hT₀⟩ :=
    hI 0 disjointPairStream disjointPairStream_presents_even
  obtain ⟨j₁, hj₁, T₁, hT₁⟩ :=
    hI 1 disjointPairStream disjointPairStream_presents_odd
  have hidx : j₀ = j₁ :=
    (hT₀ (max T₀ T₁) (le_max_left _ _)).symm.trans
      (hT₁ (max T₀ T₁) (le_max_right _ _))
  have hsupp : evenSupport = oddSupport := by
    have h0 : disjointFamily j₀ = evenSupport := hj₀
    have h1 : disjointFamily j₁ = oddSupport := hj₁
    rw [← h0, ← h1, hidx]
  have hmem : (0 : ℕ) ∈ evenSupport := ⟨0, rfl⟩
  rw [hsupp] at hmem
  exact Set.disjoint_left.mp evenSupport_disjoint_oddSupport ⟨0, rfl⟩ hmem

/-- Lemma 4.6, strictness: a UUS class of proper nontrivial supports that is
text identifiable but not contrastively identifiable. -/
theorem lemma_4_6_strictness :
    (∀ i, (disjointFamily i).Infinite) ∧ AllProperNontrivial disjointFamily ∧
      TextIdentifiable disjointFamily ∧ ¬ContrastivelyIdentifiable disjointFamily :=
  ⟨disjointFamily_infinite, disjointFamily_allProperNontrivial,
    disjoint_textIdentifiable, disjointFamily_not_contrastivelyIdentifiable⟩

/-- Lemma 4.6.  On classes of proper nontrivial supports over a countably
infinite space, contrastive identification implies text identification, and
the inclusion is strict even on UUS classes. -/
theorem lemma_4_6 [Nonempty α] [Countable α] [Infinite α] :
    (∀ F : Generic.LanguageFamily α, AllProperNontrivial F →
        ContrastivelyIdentifiable F → TextIdentifiable F) ∧
      ∃ F : Generic.LanguageFamily ℕ, (∀ i, (F i).Infinite) ∧
        AllProperNontrivial F ∧ TextIdentifiable F ∧ ¬ContrastivelyIdentifiable F :=
  ⟨fun F hF => lemma_4_6_inclusion F hF, disjointFamily, lemma_4_6_strictness⟩

/-! ## Definition 5.1: the closure with a bottom value -/

/-- Definition 5.1 with the source's sentinel: the contrastive closure of a
finite unordered edge set is the intersection of the consistent supports when
the edge version space is nonempty, and the distinguished value `⊥`
otherwise.  `⊥` is the bottom added by `WithBot`, distinct from every set,
including the empty set. -/
noncomputable def contrastiveClosureOrBot
    (𝓗 : Set (Set α)) (E : Finset (UnorderedEdge α)) : WithBot (Set α) := by
  classical
  exact
    if (unorderedVersionSpace 𝓗 E).Nonempty then
      (({x | ∀ h, h ∈ unorderedVersionSpace 𝓗 E → x ∈ h} : Set α) :
        WithBot (Set α))
    else ⊥

/-- Definition 5.1: the closure is `⊥` exactly for an inconsistent edge set. -/
theorem definition_5_1_closure_eq_bot_iff
    (𝓗 : Set (Set α)) (E : Finset (UnorderedEdge α)) :
    contrastiveClosureOrBot 𝓗 E = ⊥ ↔ ¬(unorderedVersionSpace 𝓗 E).Nonempty := by
  by_cases hne : (unorderedVersionSpace 𝓗 E).Nonempty
  · unfold contrastiveClosureOrBot
    rw [if_pos hne]
    simp only [WithBot.coe_ne_bot, hne, not_true_eq_false]
  · unfold contrastiveClosureOrBot
    rw [if_neg hne]
    simp only [hne, not_false_eq_true]

/-- Definition 5.1: on a consistent edge set the sentinel closure is the
existing set-valued closure `unorderedClosure`. -/
theorem definition_5_1_closure_of_nonempty
    {𝓗 : Set (Set α)} {E : Finset (UnorderedEdge α)}
    (hne : (unorderedVersionSpace 𝓗 E).Nonempty) :
    contrastiveClosureOrBot 𝓗 E = (unorderedClosure 𝓗 E : WithBot (Set α)) := by
  simp only [contrastiveClosureOrBot, unorderedClosure, if_pos hne]

/-- Definition 5.3 in the source's own terms: an edge set is hollow exactly
when its closure is not `⊥` and has no point outside the incident
vertices. -/
theorem definition_5_3_hollow_iff_closureOrBot
    (𝓗 : Set (Set α)) (E : Finset (UnorderedEdge α)) :
    IsContrastivelyHollow 𝓗 E ↔
      ∃ C : Set α, contrastiveClosureOrBot 𝓗 E = C ∧ C \ unorderedVertices E = ∅ := by
  constructor
  · rintro ⟨hne, hsub⟩
    exact ⟨unorderedClosure 𝓗 E, definition_5_1_closure_of_nonempty hne,
      Set.diff_eq_empty.mpr hsub⟩
  · rintro ⟨C, hC, hdiff⟩
    have hne : (unorderedVersionSpace 𝓗 E).Nonempty := by
      by_contra hne
      rw [(definition_5_1_closure_eq_bot_iff 𝓗 E).mpr hne] at hC
      exact WithBot.bot_ne_coe hC
    rw [definition_5_1_closure_of_nonempty hne] at hC
    have hCeq : unorderedClosure 𝓗 E = C := WithBot.coe_injective hC
    exact ⟨hne, hCeq ▸ Set.diff_eq_empty.mp hdiff⟩

/-! ## Definition 5.3: the closure dimension as one `ℕ∞` value -/

/-- Definition 5.3: `CΔ(𝓗)`, the supremum in `ℕ∞` of the cardinalities of
contrastively hollow finite edge sets.  The empty supremum is `0`. -/
noncomputable def contrastiveClosureDimension (𝓗 : Set (Set α)) : ℕ∞ :=
  ⨆ (E : Finset (UnorderedEdge α)) (_ : IsContrastivelyHollow 𝓗 E), (E.card : ℕ∞)

/-- `CΔ(𝓗) ≤ d` is the existing finite-bound predicate. -/
theorem definition_5_3_dimension_le_iff (𝓗 : Set (Set α)) (d : ℕ) :
    contrastiveClosureDimension 𝓗 ≤ d ↔ ContrastiveClosureDimensionAtMost 𝓗 d := by
  simp only [contrastiveClosureDimension, iSup₂_le_iff, ENat.coe_le_coe]
  rfl

/-- `CΔ(𝓗) < ∞` is the existing finiteness predicate. -/
theorem definition_5_3_dimension_lt_top_iff (𝓗 : Set (Set α)) :
    contrastiveClosureDimension 𝓗 < ⊤ ↔ FiniteContrastiveClosureDimension 𝓗 := by
  constructor
  · intro hlt
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hlt.ne
    exact ⟨m, (definition_5_3_dimension_le_iff 𝓗 m).mp hm.ge⟩
  · rintro ⟨d, hd⟩
    exact lt_of_le_of_lt ((definition_5_3_dimension_le_iff 𝓗 d).mpr hd)
      (ENat.coe_lt_top d)

/-- `CΔ(𝓗) = ∞` exactly when no finite bound exists. -/
theorem definition_5_3_dimension_eq_top_iff (𝓗 : Set (Set α)) :
    contrastiveClosureDimension 𝓗 = ⊤ ↔ ¬FiniteContrastiveClosureDimension 𝓗 := by
  rw [← definition_5_3_dimension_lt_top_iff, lt_top_iff_ne_top, not_not]

/-- `CΔ(𝓗) = d` is the existing exact-value predicate. -/
theorem definition_5_3_dimension_eq_iff (𝓗 : Set (Set α)) (d : ℕ) :
    contrastiveClosureDimension 𝓗 = d ↔ ContrastiveClosureDimensionEquals 𝓗 d := by
  constructor
  · intro h
    refine ⟨(definition_5_3_dimension_le_iff 𝓗 d).mp h.le, fun b hb => ?_⟩
    have hle := (definition_5_3_dimension_le_iff 𝓗 b).mpr hb
    rw [h] at hle
    exact ENat.coe_le_coe.mp hle
  · rintro ⟨hle, hleast⟩
    apply le_antisymm ((definition_5_3_dimension_le_iff 𝓗 d).mpr hle)
    by_contra hlt
    push_neg at hlt
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt hlt)
    have hmd : m < d := by
      rw [← hm] at hlt
      exact ENat.coe_lt_coe.mp hlt
    have hdm := hleast m ((definition_5_3_dimension_le_iff 𝓗 m).mp hm.ge)
    omega

/-- Definition 5.3's empty-supremum convention: with no hollow edge set the
dimension is `0`. -/
theorem definition_5_3_dimension_eq_zero_of_no_hollow {𝓗 : Set (Set α)}
    (hnone : ∀ E : Finset (UnorderedEdge α), ¬IsContrastivelyHollow 𝓗 E) :
    contrastiveClosureDimension 𝓗 = 0 :=
  le_antisymm (iSup₂_le fun E hE => (hnone E hE).elim) (zero_le _)

/-- Every hollow edge set has cardinality at most `CΔ(𝓗)`. -/
theorem card_le_contrastiveClosureDimension {𝓗 : Set (Set α)}
    {E : Finset (UnorderedEdge α)} (hollow : IsContrastivelyHollow 𝓗 E) :
    (E.card : ℕ∞) ≤ contrastiveClosureDimension 𝓗 :=
  le_iSup₂ (f := fun (E : Finset (UnorderedEdge α)) (_ : IsContrastivelyHollow 𝓗 E) =>
    (E.card : ℕ∞)) E hollow

/-- Theorem 5.4 stated with the single dimension value `CΔ(𝓗) ∈ ℕ∞`:
uniform contrastive generation holds exactly when `CΔ(𝓗) < ∞`, and at
`CΔ(𝓗) = d` the least positive distinct-edge threshold is `d + 1`. -/
theorem theorem_5_4_closure_dimension_value [Nonempty α] (𝓗 : Set (Set α)) :
    (UniformlyContrastivelyGeneratable 𝓗 ↔ contrastiveClosureDimension 𝓗 < ⊤) ∧
      ∀ d : ℕ, contrastiveClosureDimension 𝓗 = d →
        IsLeastPositiveUniformThreshold 𝓗 (d + 1) :=
  ⟨(GenLimit.ContrastiveGeneration.theorem_5_4 𝓗).trans
      (definition_5_3_dimension_lt_top_iff 𝓗).symm,
    fun d hd => theorem_5_4_sharp_sample_complexity
      ((definition_5_3_dimension_eq_iff 𝓗 d).mp hd)⟩

/-! ## Example 5.7: the punctured-support class -/

/-- Example 5.7's punctured-support family for an enumerated infinite set
`A = {a m}`: index `0` is `h∞` with support `A`, and index `m + 1` is the
support `A \ {a m}`. -/
def puncturedSupportFamily (a : ℕ → α) : Generic.LanguageFamily α
  | 0 => Set.range a
  | m + 1 => Set.range a \ {a m}

/-- The existing arithmetic punctured family is the instance `a m = 2m`. -/
theorem puncturedSupportFamily_puncturedCore :
    puncturedSupportFamily puncturedCore = puncturedFamily := by
  funext i
  cases i <;> rfl

theorem puncturedSupportFamily_subset (a : ℕ → α) (i : ℕ) :
    puncturedSupportFamily a i ⊆ Set.range a := by
  cases i with
  | zero => exact subset_rfl
  | succ m => exact Set.diff_subset

/-- The unordered edge `{a i, b}` of Example 5.7. -/
noncomputable def puncturedHollowEdge (a : ℕ → α) (b : α)
    (hb : b ∉ Set.range a) (i : ℕ) : UnorderedEdge α := by
  classical
  exact ⟨{a i, b}, Finset.card_pair (fun h => hb ⟨i, h⟩)⟩

/-- Example 5.7's edge set `E_n = {{a i, b} : i < n}`. -/
noncomputable def puncturedHollowEdges (a : ℕ → α) (b : α)
    (hb : b ∉ Set.range a) (n : ℕ) : Finset (UnorderedEdge α) := by
  classical
  exact (Finset.range n).image (puncturedHollowEdge a b hb)

theorem mem_puncturedHollowEdge_vertices {a : ℕ → α} {b : α}
    {hb : b ∉ Set.range a} {i : ℕ} {x : α} :
    x ∈ (puncturedHollowEdge a b hb i).vertices ↔ x = a i ∨ x = b := by
  classical
  simp [puncturedHollowEdge]

theorem puncturedHollowEdge_injective {a : ℕ → α} (ha : Function.Injective a)
    {b : α} (hb : b ∉ Set.range a) :
    Function.Injective (puncturedHollowEdge a b hb) := by
  intro i j hij
  have hmem : a i ∈ (puncturedHollowEdge a b hb j).vertices := by
    rw [← hij]
    exact mem_puncturedHollowEdge_vertices.mpr (Or.inl rfl)
  rcases mem_puncturedHollowEdge_vertices.mp hmem with h | h
  · exact ha h
  · exact (hb ⟨i, h⟩).elim

theorem puncturedHollowEdges_card {a : ℕ → α} (ha : Function.Injective a)
    {b : α} (hb : b ∉ Set.range a) (n : ℕ) :
    (puncturedHollowEdges a b hb n).card = n := by
  classical
  simp only [puncturedHollowEdges]
  rw [Finset.card_image_of_injective _ (puncturedHollowEdge_injective ha hb),
    Finset.card_range]

theorem mem_puncturedHollowEdges {a : ℕ → α} {b : α} {hb : b ∉ Set.range a}
    {n : ℕ} {p : UnorderedEdge α} :
    p ∈ puncturedHollowEdges a b hb n ↔ ∃ i, i < n ∧ puncturedHollowEdge a b hb i = p := by
  classical
  simp [puncturedHollowEdges]

/-- A support inside `A` crosses `{a i, b}` exactly when it contains `a i`. -/
theorem unorderedCrosses_puncturedHollowEdge {a : ℕ → α} {b : α}
    {hb : b ∉ Set.range a} {h : Set α} (hsub : h ⊆ Set.range a) (i : ℕ) :
    UnorderedCrosses h (puncturedHollowEdge a b hb i) ↔ a i ∈ h := by
  constructor
  · rintro ⟨x, hx, hxh, -⟩
    rcases mem_puncturedHollowEdge_vertices.mp hx with rfl | rfl
    · exact hxh
    · exact (hb (hsub hxh)).elim
  · intro hai
    exact ⟨a i, mem_puncturedHollowEdge_vertices.mpr (Or.inl rfl), hai,
      b, mem_puncturedHollowEdge_vertices.mpr (Or.inr rfl), fun hbh => hb (hsub hbh)⟩

/-- Example 5.7: each displayed `E_n` is contrastively hollow and has exactly
`n` distinct edges. -/
theorem example_5_7_hollow (a : ℕ → α) (ha : Function.Injective a)
    (b : α) (hb : b ∉ Set.range a) (n : ℕ) :
    IsContrastivelyHollow (Set.range (puncturedSupportFamily a))
        (puncturedHollowEdges a b hb n) ∧
      (puncturedHollowEdges a b hb n).card = n := by
  refine ⟨⟨?_, ?_⟩, puncturedHollowEdges_card ha hb n⟩
  · refine ⟨puncturedSupportFamily a 0, ⟨0, rfl⟩, fun p hp => ?_⟩
    obtain ⟨i, -, rfl⟩ := mem_puncturedHollowEdges.mp hp
    exact (unorderedCrosses_puncturedHollowEdge
      (puncturedSupportFamily_subset a 0) i).mpr ⟨i, rfl⟩
  · intro x hx
    have hne : (unorderedVersionSpace (Set.range (puncturedSupportFamily a))
        (puncturedHollowEdges a b hb n)).Nonempty := by
      refine ⟨puncturedSupportFamily a 0, ⟨0, rfl⟩, fun p hp => ?_⟩
      obtain ⟨i, -, rfl⟩ := mem_puncturedHollowEdges.mp hp
      exact (unorderedCrosses_puncturedHollowEdge
        (puncturedSupportFamily_subset a 0) i).mpr ⟨i, rfl⟩
    simp only [unorderedClosure, if_pos hne, Set.mem_setOf_eq] at hx
    obtain ⟨m, rfl⟩ : x ∈ Set.range a := hx _ ⟨⟨0, rfl⟩, fun p hp => by
      obtain ⟨i, -, rfl⟩ := mem_puncturedHollowEdges.mp hp
      exact (unorderedCrosses_puncturedHollowEdge
        (puncturedSupportFamily_subset a 0) i).mpr ⟨i, rfl⟩⟩
    by_cases hm : m < n
    · exact ⟨puncturedHollowEdge a b hb m, mem_puncturedHollowEdges.mpr ⟨m, hm, rfl⟩,
        mem_puncturedHollowEdge_vertices.mpr (Or.inl rfl)⟩
    · exfalso
      have hin : puncturedSupportFamily a (m + 1) ∈
          unorderedVersionSpace (Set.range (puncturedSupportFamily a))
            (puncturedHollowEdges a b hb n) := by
        refine ⟨⟨m + 1, rfl⟩, fun p hp => ?_⟩
        obtain ⟨i, hi, rfl⟩ := mem_puncturedHollowEdges.mp hp
        refine (unorderedCrosses_puncturedHollowEdge
          (puncturedSupportFamily_subset a (m + 1)) i).mpr ⟨⟨i, rfl⟩, ?_⟩
        intro hai
        have : i = m := ha hai
        omega
      exact (hx _ hin).2 rfl

/-- Example 5.7.  For an injective enumeration `a` of `A` and a point
`b ∉ A`, the punctured-support class is contrastively generatable, every
`E_n` is hollow with `|E_n| = n`, and therefore `CΔ(𝓗) = ∞`; in particular
the class is not uniformly contrastively generatable. -/
theorem example_5_7 (a : ℕ → α) (ha : Function.Injective a)
    (b : α) (hb : b ∉ Set.range a) :
    ContrastivelyGeneratable (Set.range (puncturedSupportFamily a)) ∧
      (∀ n : ℕ, IsContrastivelyHollow (Set.range (puncturedSupportFamily a))
          (puncturedHollowEdges a b hb n) ∧
        (puncturedHollowEdges a b hb n).card = n) ∧
      contrastiveClosureDimension (Set.range (puncturedSupportFamily a)) = ⊤ ∧
      ¬UniformlyContrastivelyGeneratable (Set.range (puncturedSupportFamily a)) := by
  haveI : Nonempty α := ⟨b⟩
  have hcore : IsEventualCore (Set.range (puncturedSupportFamily a)) a := by
    refine ⟨ha, ?_⟩
    rintro h ⟨i, rfl⟩
    cases i with
    | zero =>
      have hempty : {m : ℕ | a m ∉ puncturedSupportFamily a 0} = ∅ := by
        ext m
        simp [puncturedSupportFamily]
      rw [hempty]
      exact Set.finite_empty
    | succ k =>
      apply (Set.finite_singleton k).subset
      intro m hm
      simp only [Set.mem_setOf_eq, puncturedSupportFamily, Set.mem_diff,
        Set.mem_range, exists_apply_eq_apply, true_and, Set.mem_singleton_iff,
        not_not] at hm
      exact ha hm
  have hinf : ¬FiniteContrastiveClosureDimension (Set.range (puncturedSupportFamily a)) := by
    rintro ⟨d, hd⟩
    have hhollow := example_5_7_hollow a ha b hb (d + 1)
    have := hd _ hhollow.1
    rw [hhollow.2] at this
    omega
  refine ⟨GenLimit.ContrastiveGeneration.proposition_5_11 _ a hcore,
    example_5_7_hollow a ha b hb,
    (definition_5_3_dimension_eq_top_iff _).mpr hinf, ?_⟩
  rw [GenLimit.ContrastiveGeneration.theorem_5_4]
  exact hinf

/-- Example 5.7 for the existing arithmetic punctured family (`A` the even
numbers, `b = 1`). -/
theorem example_5_7_puncturedFamily :
    contrastiveClosureDimension (Set.range puncturedFamily) = ⊤ ∧
      ¬UniformlyContrastivelyGeneratable (Set.range puncturedFamily) := by
  have h1 : (1 : ℕ) ∉ Set.range puncturedCore := by
    rintro ⟨n, hn⟩
    simp only [puncturedCore] at hn
    omega
  have h := example_5_7 puncturedCore puncturedCore_injective 1 h1
  rw [puncturedSupportFamily_puncturedCore] at h
  exact ⟨h.2.2.1, h.2.2.2⟩

/-! ## Example 5.9: the augmented-support class (appendix assumptions) -/

/-- Example 5.9's augmented-support family: index `0` is `h∞` with support
`A`, and index `m + 1` has support `A ∪ {b m}`. -/
def augmentedSupportFamily (A : Set α) (b : ℕ → α) : Generic.LanguageFamily α
  | 0 => A
  | m + 1 => A ∪ {b m}

theorem subset_augmentedSupportFamily (A : Set α) (b : ℕ → α) (i : ℕ) :
    A ⊆ augmentedSupportFamily A b i := by
  cases i with
  | zero => exact subset_rfl
  | succ m => exact Set.subset_union_left

/-- Example 5.9, first claim: the common infinite core `A` is a safe core, so
the augmented class is contrastively generatable (Proposition 5.8).  Only
`A` infinite is needed, as in the printed example. -/
theorem example_5_9_safe_core (A : Set α) (b : ℕ → α) (hA : A.Infinite) :
    ContrastivelyGeneratable (Set.range (augmentedSupportFamily A b)) := by
  haveI : Nonempty α := ⟨hA.nonempty.some⟩
  apply GenLimit.ContrastiveGeneration.proposition_5_8
  intro h hh stream hstream t
  apply hA.mono
  intro x hx
  have hmem := target_mem_edgeVersionSpace hh hstream t
  have hne : (edgeVersionSpace (Set.range (augmentedSupportFamily A b))
      (streamPrefix stream t)).Nonempty := ⟨h, hmem⟩
  simp only [edgeClosure, if_pos hne, Set.mem_setOf_eq]
  intro g hg
  obtain ⟨i, rfl⟩ := hg.1
  exact subset_augmentedSupportFamily A b i hx

theorem augmentedSupportFamily_allProperNontrivial (A : Set α) (b : ℕ → α)
    (hA : A.Nonempty) (hext : (A ∪ Set.range b)ᶜ.Nonempty) :
    AllProperNontrivial (augmentedSupportFamily A b) := by
  obtain ⟨z, hz⟩ := hext
  intro i
  refine ⟨hA.mono (subset_augmentedSupportFamily A b i), z, ?_⟩
  cases i with
  | zero => exact fun h => hz (Or.inl h)
  | succ m =>
    rintro (h | h)
    · exact hz (Or.inl h)
    · exact hz (Or.inr ⟨m, (Set.mem_singleton_iff.mp h).symm⟩)

/-- Example 5.9, repaired separation (Appendix B, proof of Theorem 5.13):
with `A` and `B = {b m}` disjoint, `b` injective and a point outside
`A ∪ B`, the distinct augmented supports `A ∪ {b 0}` and `A ∪ {b 1}` form a
non-covering barrier, so the class is not contrastively identifiable. -/
theorem example_5_9_not_contrastivelyIdentifiable [Countable α]
    (A : Set α) (b : ℕ → α) (hA : A.Nonempty) (hb : Function.Injective b)
    (hdisj : Disjoint A (Set.range b)) (hext : (A ∪ Set.range b)ᶜ.Nonempty) :
    ¬ContrastivelyIdentifiable (augmentedSupportFamily A b) := by
  intro hCtr
  haveI : Nonempty α := ⟨hA.some⟩
  have hproper := augmentedSupportFamily_allProperNontrivial A b hA hext
  obtain ⟨z, hz⟩ := hext
  have hzA : z ∉ A := fun h => hz (Or.inl h)
  have hzb : ∀ m, z ≠ b m := fun m h => hz (Or.inr ⟨m, h.symm⟩)
  have hbA : ∀ m, b m ∉ A := fun m h => Set.disjoint_left.mp hdisj h ⟨m, rfl⟩
  have hb01 : b 0 ≠ b 1 := hb.ne (by decide)
  have hrel := contrastiveIdentifiable_nonEliminabilityContained _ hproper hCtr
  have hcover : augmentedSupportFamily A b 1 ⊆
      commonVertices (augmentedSupportFamily A b 1) (augmentedSupportFamily A b 2) := by
    apply (GenLimit.ContrastiveGeneration.theorem_4_3 _ _).2
    refine ⟨fun _ => ⟨z, ?_⟩, fun _ => ⟨b 1, ?_, ?_⟩⟩
    · change z ∉ (A ∪ {b 0}) ∪ (A ∪ {b 1})
      rintro ((h | h) | (h | h))
      · exact hzA h
      · exact hzb 0 h
      · exact hzA h
      · exact hzb 1 h
    · change b 1 ∈ A ∪ {b 1}
      exact Or.inr rfl
    · change b 1 ∉ A ∪ {b 0}
      rintro (h | h)
      · exact hbA 1 h
      · exact hb01 (Set.mem_singleton_iff.mp h).symm
  have hsub := hrel _ ⟨1, rfl⟩ _ ⟨2, rfl⟩ hcover
  have hmem : b 0 ∈ augmentedSupportFamily A b 2 :=
    hsub (show b 0 ∈ A ∪ {b 0} from Or.inr rfl)
  change b 0 ∈ A ∪ {b 1} at hmem
  rcases hmem with h | h
  · exact hbA 0 h
  · exact hb01 h

/-- Example 5.9 under the appendix's repaired assumptions: `A` infinite,
`B = {b m}` an injective enumeration disjoint from `A`, and a point outside
`A ∪ B`.  The augmented class is a UUS class of proper nontrivial supports,
contrastively generatable via its safe core `A`, and not contrastively
identifiable. -/
theorem example_5_9 [Countable α] (A : Set α) (b : ℕ → α) (hA : A.Infinite)
    (hb : Function.Injective b) (hdisj : Disjoint A (Set.range b))
    (hext : (A ∪ Set.range b)ᶜ.Nonempty) :
    (∀ i, (augmentedSupportFamily A b i).Infinite) ∧
      AllProperNontrivial (augmentedSupportFamily A b) ∧
      ContrastivelyGeneratable (Set.range (augmentedSupportFamily A b)) ∧
      ¬ContrastivelyIdentifiable (augmentedSupportFamily A b) :=
  ⟨fun i => hA.mono (subset_augmentedSupportFamily A b i),
    augmentedSupportFamily_allProperNontrivial A b hA.nonempty hext,
    example_5_9_safe_core A b hA,
    example_5_9_not_contrastivelyIdentifiable A b hA.nonempty hb hdisj hext⟩

/-! ## Proposition B.1: finite-family shared presentations -/

/-- The vertex set `V(Γ(F))` of the family common crossing graph
`Γ(F) = ⋂_{h ∈ F} Δ(h)`. -/
def familyCommonVertices (family : Finset (Set α)) : Set α :=
  {x | ∃ e : Edge α, (∀ h, h ∈ family → Crosses h e) ∧ Incident x e}

/-- The union `⋃_{h ∈ F} supp(h)` of a finite family of supports. -/
def familySupportUnion (family : Finset (Set α)) : Set α :=
  {x | ∃ h, h ∈ family ∧ x ∈ h}

/-- If every point of an enumerated set `U` is incident to an edge with
property `P`, then one stream of `P`-edges covers `U` (the paper's
"enumerate, or list and repeat" construction). -/
theorem exists_stream_of_incident_cover {P : Edge α → Prop} {U : Set α}
    {x₀ : α} (hx₀ : x₀ ∈ U) (enumeration : ℕ → α)
    (henum : U ⊆ Set.range enumeration)
    (hcover : ∀ x, x ∈ U → ∃ e, P e ∧ Incident x e) :
    ∃ stream : ℕ → Edge α, (∀ n, P (stream n)) ∧
      U ⊆ {x | ∃ n, Incident x (stream n)} := by
  classical
  choose pick hpick using hcover
  refine ⟨fun n => if hn : enumeration n ∈ U then pick _ hn else pick x₀ hx₀, ?_, ?_⟩
  · intro n
    by_cases hn : enumeration n ∈ U
    · simp only [dif_pos hn]
      exact (hpick _ hn).1
    · simp only [dif_neg hn]
      exact (hpick _ hx₀).1
  · intro x hx
    obtain ⟨n, rfl⟩ := henum hx
    refine ⟨n, ?_⟩
    simp only [dif_pos hx]
    exact (hpick _ hx).2

/-- Proposition B.1.  A finite family admits one contrastive presentation
valid for all of its members exactly when the union of the supports is
covered by the vertices of the family common crossing graph.  As in
`lemma_4_4`, a point of the union and an enumeration covering it are
supplied explicitly. -/
theorem proposition_B_1 {family : Finset (Set α)} {x₀ : α}
    (hx₀ : x₀ ∈ familySupportUnion family) (enumeration : ℕ → α)
    (henum : familySupportUnion family ⊆ Set.range enumeration) :
    (∃ stream : ℕ → Edge α, IsSharedPresentation stream family) ↔
      familySupportUnion family ⊆ familyCommonVertices family := by
  constructor
  · rintro ⟨stream, hstream⟩ x ⟨h, hh, hx⟩
    obtain ⟨n, hn⟩ := (hstream h hh).2 hx
    exact ⟨stream n, fun g hg => (hstream g hg).1 n, hn⟩
  · intro hcover
    obtain ⟨stream, hcross, hcov⟩ :=
      exists_stream_of_incident_cover (P := fun e => ∀ h, h ∈ family → Crosses h e)
        hx₀ enumeration henum hcover
    exact ⟨stream, fun h hh =>
      ⟨fun n => hcross n h hh, fun x hx => hcov ⟨h, hh, hx⟩⟩⟩

/-- Proposition B.1 on a countable example space, for a family whose
supports are not all empty. -/
theorem proposition_B_1_countable [Countable α] {family : Finset (Set α)}
    (hne : (familySupportUnion family).Nonempty) :
    (∃ stream : ℕ → Edge α, IsSharedPresentation stream family) ↔
      familySupportUnion family ⊆ familyCommonVertices family := by
  obtain ⟨x₀, hx₀⟩ := hne
  haveI : Nonempty α := ⟨x₀⟩
  obtain ⟨e, he⟩ := exists_surjective_nat α
  exact proposition_B_1 hx₀ e (fun y _ => he y)

/-! ## Proposition D.1: the membership-pattern criterion -/

/-- The membership cell `R_p = {x : (x ∈ h_i)_i = p}` of a pattern
`p ∈ {0,1}^r`. -/
def membershipCell {r : ℕ} (hs : Fin r → Set α) (p : Fin r → Bool) : Set α :=
  {x | ∀ i, x ∈ hs i ↔ p i = true}

/-- Condition (D.1): every realized nonzero pattern has a realized
complement. -/
def MembershipPatternCriterion {r : ℕ} (hs : Fin r → Set α) : Prop :=
  ∀ p : Fin r → Bool, p ≠ (fun _ => false) →
    (membershipCell hs p).Nonempty → (membershipCell hs (fun i => !p i)).Nonempty

theorem crosses_iff_mem_iff_not_mem (h : Set α) (e : Edge α) :
    Crosses h e ↔ (e.left ∈ h ↔ e.right ∉ h) := by
  unfold Crosses
  tauto

private theorem bool_not_eq_true_iff (b : Bool) : (!b) = true ↔ ¬b = true := by
  cases b <;> simp

/-- Proposition D.1.  For a nonempty finite family `h_0, …, h_{r-1}` of
nonempty supports on a countable space, a shared contrastive presentation
exists exactly when condition (D.1) holds. -/
theorem proposition_D_1 [Countable α] {r : ℕ} (hs : Fin r → Set α)
    (hr : 0 < r) (hne : ∀ i, (hs i).Nonempty) :
    (∃ stream : ℕ → Edge α, ∀ i, IsContrastivePresentation stream (hs i)) ↔
      MembershipPatternCriterion hs := by
  classical
  constructor
  · rintro ⟨stream, hstream⟩ p hp ⟨x, hx⟩
    obtain ⟨i, hi⟩ : ∃ i, p i = true := by
      by_contra hcon
      push_neg at hcon
      apply hp
      funext j
      simpa using hcon j
    obtain ⟨n, hn⟩ := (hstream i).2 ((hx i).2 hi)
    have hc : ∀ j, (stream n).left ∈ hs j ↔ (stream n).right ∉ hs j :=
      fun j => (crosses_iff_mem_iff_not_mem _ _).1 ((hstream j).1 n)
    rcases hn with rfl | rfl
    · refine ⟨(stream n).right, fun j => ?_⟩
      rw [bool_not_eq_true_iff]
      have h1 := hx j
      have h2 := hc j
      tauto
    · refine ⟨(stream n).left, fun j => ?_⟩
      rw [bool_not_eq_true_iff]
      have h1 := hx j
      have h2 := hc j
      tauto
  · intro hcrit
    obtain ⟨x₀, hx₀⟩ := hne ⟨0, hr⟩
    haveI : Nonempty α := ⟨x₀⟩
    obtain ⟨enum, henum⟩ := exists_surjective_nat α
    have hcover : ∀ x, x ∈ {x | ∃ i, x ∈ hs i} →
        ∃ e : Edge α, (∀ i, Crosses (hs i) e) ∧ Incident x e := by
      rintro x ⟨i, hxi⟩
      let p : Fin r → Bool := fun j => decide (x ∈ hs j)
      have hxp : x ∈ membershipCell hs p := fun j => by simp [p]
      have hp : p ≠ fun _ => false := by
        intro h
        have := congrFun h i
        simp [p, hxi] at this
      obtain ⟨y, hy⟩ := hcrit p hp ⟨x, hxp⟩
      have hyj : ∀ j, y ∈ hs j ↔ x ∉ hs j := fun j => by
        have := hy j
        simpa [p] using this
      have hxy : x ≠ y := fun hxy => (hyj i).1 (hxy ▸ hxi) hxi
      refine ⟨⟨x, y, hxy⟩, fun j => ?_, Or.inl rfl⟩
      rw [crosses_iff_mem_iff_not_mem]
      have := hyj j
      tauto
    obtain ⟨stream, hP, hcov⟩ :=
      exists_stream_of_incident_cover (P := fun e => ∀ i, Crosses (hs i) e)
        (U := {x | ∃ i, x ∈ hs i}) ⟨⟨0, hr⟩, hx₀⟩ enum (fun y _ => henum y) hcover
    exact ⟨stream, fun i => ⟨fun n => hP n i, fun x hx => hcov ⟨i, hx⟩⟩⟩

/-! ## Example D.2: a higher-order obstruction -/

/-- Example D.2's three supports on `ℕ`, built from the six residue cells
modulo `6`: cell `0, 1, 2` has pattern `100, 010, 001`, and cell `3, 4, 5`
has pattern `110, 101, 011`.  Thus `h_0` is cells `{0,3,4}`, `h_1` is cells
`{1,3,5}` and `h_2` is cells `{2,4,5}`. -/
def sixCellSupport (i : Fin 3) : Set ℕ :=
  {x | x % 6 = i.val ∨ (x % 6 = 3 ∧ i.val ≠ 2) ∨ (x % 6 = 4 ∧ i.val ≠ 1) ∨
    (x % 6 = 5 ∧ i.val ≠ 0)}

/-- The stream pairing each cell with its complementary cell:
`{6q, 6q+5}`, `{6q+1, 6q+4}` and `{6q+2, 6q+3}`. -/
def sixCellStream (n : ℕ) : Edge ℕ :=
  ⟨6 * (n / 3) + n % 3, 6 * (n / 3) + (5 - n % 3), by omega⟩

/-- Example D.2: the complementary-cell stream is a shared contrastive
presentation for all three supports. -/
theorem example_D_2_shared_presentation (i : Fin 3) :
    IsContrastivePresentation sixCellStream (sixCellSupport i) := by
  have hi := i.isLt
  constructor
  · intro n
    simp only [Crosses, sixCellStream, sixCellSupport, Set.mem_setOf_eq]
    omega
  · intro x _
    by_cases hx : x % 6 < 3
    · refine ⟨3 * (x / 6) + x % 6, Or.inl ?_⟩
      simp only [sixCellStream]
      omega
    · refine ⟨3 * (x / 6) + (5 - x % 6), Or.inr ?_⟩
      simp only [sixCellStream]
      omega

theorem sixCellSupport_infinite (i : Fin 3) : (sixCellSupport i).Infinite := by
  have hi := i.isLt
  apply (Set.infinite_range_of_injective (f := fun n : ℕ => 6 * n + i.val)
    (fun m n h => by simp only at h; omega)).mono
  rintro x ⟨n, rfl⟩
  simp only [sixCellSupport, Set.mem_setOf_eq]
  omega

theorem sixCellSupport_compl_nonempty (i : Fin 3) : (sixCellSupport i)ᶜ.Nonempty := by
  have hi := i.isLt
  refine ⟨5 - i.val, ?_⟩
  simp only [sixCellSupport, Set.mem_compl_iff, Set.mem_setOf_eq]
  omega

/-- Example D.2: every pairwise intersection is infinite. -/
theorem example_D_2_pairwise_infinite (i j : Fin 3) (hij : i ≠ j) :
    (sixCellSupport i ∩ sixCellSupport j).Infinite := by
  have hi := i.isLt
  have hj := j.isLt
  have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
  apply (Set.infinite_range_of_injective
    (f := fun n : ℕ => 6 * n + (i.val + j.val + 2))
    (fun m n h => by simp only at h; omega)).mono
  rintro x ⟨n, rfl⟩
  simp only [sixCellSupport, Set.mem_inter_iff, Set.mem_setOf_eq]
  omega

/-- Example D.2: the triple intersection is empty. -/
theorem example_D_2_triple_intersection :
    sixCellSupport 0 ∩ sixCellSupport 1 ∩ sixCellSupport 2 = ∅ := by
  ext x
  simp only [sixCellSupport, Set.mem_inter_iff, Set.mem_setOf_eq,
    Set.mem_empty_iff_false, iff_false]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
  omega

/-- Example D.2 satisfies condition (D.1) (via Proposition D.1). -/
theorem example_D_2_criterion : MembershipPatternCriterion sixCellSupport :=
  (proposition_D_1 sixCellSupport (by decide)
    (fun i => (sixCellSupport_infinite i).nonempty)).mp
    ⟨sixCellStream, example_D_2_shared_presentation⟩

/-- Example D.2: pairwise analysis is insufficient for contrastive
generation.  The three proper nontrivial infinite supports have infinite
pairwise intersections, yet any class containing all three is not
contrastively generatable (Proposition 5.12 with the shared presentation and
the empty triple intersection). -/
theorem example_D_2 :
    (∀ i, (sixCellSupport i).Infinite ∧ (sixCellSupport i)ᶜ.Nonempty) ∧
      (∀ i j, i ≠ j → (sixCellSupport i ∩ sixCellSupport j).Infinite) ∧
      sixCellSupport 0 ∩ sixCellSupport 1 ∩ sixCellSupport 2 = ∅ ∧
      (∃ stream : ℕ → Edge ℕ, ∀ i, IsContrastivePresentation stream (sixCellSupport i)) ∧
      ∀ 𝓗 : Set (Set ℕ), (∀ i, sixCellSupport i ∈ 𝓗) → ¬ContrastivelyGeneratable 𝓗 := by
  classical
  refine ⟨fun i => ⟨sixCellSupport_infinite i, sixCellSupport_compl_nonempty i⟩,
    example_D_2_pairwise_infinite, example_D_2_triple_intersection,
    ⟨sixCellStream, example_D_2_shared_presentation⟩, ?_⟩
  intro 𝓗 h𝓗
  apply GenLimit.ContrastiveGeneration.proposition_5_12
    (family := Finset.univ.image sixCellSupport) (core := ∅) (stream := sixCellStream)
  · exact ⟨sixCellSupport 0, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  · intro h hh
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hh
    exact h𝓗 i
  · intro h hh
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hh
    exact example_D_2_shared_presentation i
  · intro x
    simp only [Finset.notMem_empty, false_iff]
    intro hall
    have h0 := hall _ (Finset.mem_image_of_mem sixCellSupport (Finset.mem_univ 0))
    have h1 := hall _ (Finset.mem_image_of_mem sixCellSupport (Finset.mem_univ 1))
    have h2 := hall _ (Finset.mem_image_of_mem sixCellSupport (Finset.mem_univ 2))
    have hx : x ∈ sixCellSupport 0 ∩ sixCellSupport 1 ∩ sixCellSupport 2 := ⟨⟨h0, h1⟩, h2⟩
    rw [example_D_2_triple_intersection] at hx
    exact hx

/-! ## Algorithm 1 with fixed-enumeration tie-breaking -/

/-- The observed endpoints of minimum absence count (step 2 of
Algorithm 1, before tie-breaking). -/
def absenceMinimizers {t : ℕ} (history : Fin t → Edge ℕ) : Finset ℕ :=
  (seenEndpoints history).filter fun x =>
    ∀ y ∈ seenEndpoints history, absenceCount history x ≤ absenceCount history y

/-- Algorithm 1 exactly as printed, on the example space `ℕ` with its fixed
enumeration `0, 1, 2, …`: among the observed endpoints of minimum absence
count, output the least one.  The empty prefix outputs `0`.  This is an
ordinary (compiled, not `noncomputable`) Lean definition that uses no
hypothesis-class oracle. -/
def absenceCountTieBreakIdentifier : ContrastiveIdentifier ℕ := fun _t history =>
  if h : (absenceMinimizers history).Nonempty then (absenceMinimizers history).min' h
  else 0

theorem absenceMinimizers_nonempty {t : ℕ} {history : Fin t → Edge ℕ}
    (hseen : (seenEndpoints history).Nonempty) :
    (absenceMinimizers history).Nonempty := by
  obtain ⟨x, hx, hmin⟩ :=
    Finset.exists_min_image (seenEndpoints history) (absenceCount history) hseen
  exact ⟨x, Finset.mem_filter.mpr ⟨hx, hmin⟩⟩

/-- Algorithm 1's specification: on a nonempty prefix the output is an
observed endpoint, it minimizes the absence count, and it is the least such
minimizer in the fixed enumeration of `ℕ`. -/
theorem absenceCountTieBreakIdentifier_spec {t : ℕ} {history : Fin t → Edge ℕ}
    (hseen : (seenEndpoints history).Nonempty) :
    absenceCountTieBreakIdentifier t history ∈ seenEndpoints history ∧
      (∀ x ∈ seenEndpoints history,
        absenceCount history (absenceCountTieBreakIdentifier t history) ≤
          absenceCount history x) ∧
      ∀ x ∈ seenEndpoints history,
        (∀ y ∈ seenEndpoints history, absenceCount history x ≤ absenceCount history y) →
          absenceCountTieBreakIdentifier t history ≤ x := by
  have hne := absenceMinimizers_nonempty hseen
  have hout : absenceCountTieBreakIdentifier t history =
      (absenceMinimizers history).min' hne := by
    simp only [absenceCountTieBreakIdentifier, dif_pos hne]
  have hmem := Finset.mem_filter.mp ((absenceMinimizers history).min'_mem hne)
  rw [hout]
  refine ⟨hmem.1, hmem.2, fun x hx hxmin => ?_⟩
  exact (absenceMinimizers history).min'_le x (Finset.mem_filter.mpr ⟨hx, hxmin⟩)

/-- Theorem 6.6 for every absence-count minimizer: any identifier that, on
each nonempty prefix, outputs an observed endpoint of minimum absence count
recovers every co-singleton under every finite corruption budget,
whatever its tie-breaking rule. -/
theorem absenceMinimizer_finitely_identifies (I : ContrastiveIdentifier ℕ)
    (hmem : ∀ t (history : Fin t → Edge ℕ), (seenEndpoints history).Nonempty →
      I t history ∈ seenEndpoints history)
    (hmin : ∀ t (history : Fin t → Edge ℕ), (seenEndpoints history).Nonempty →
      ∀ x ∈ seenEndpoints history,
        absenceCount history (I t history) ≤ absenceCount history x) :
    ∀ k s stream, KContrastivelyIdentifiesFrom k I coSingletonFamily s stream := by
  classical
  intro k s stream hP
  obtain ⟨Tseen, hTseen⟩ := trueCenter_eventually_seen hP
  have hthr : ∀ x : ℕ, ∃ T, x ≠ s → ∀ t, T ≤ t → k < streamAbsenceCount stream x t := by
    intro x
    by_cases hxs : x = s
    · exact ⟨0, fun h => (h hxs).elim⟩
    · obtain ⟨T, hT⟩ :=
        eventually_streamAbsenceCount_gt (falseCenter_omission_indices_infinite hxs hP) k
      exact ⟨T, fun _ => hT⟩
  choose threshold hthreshold using hthr
  let early := seenEndpoints (streamPrefix stream (k + 1))
  let Tfalse := (early.image threshold).sup id
  refine ⟨s, rfl, max Tseen Tfalse, fun t hT => ?_⟩
  have htSeen : Tseen ≤ t := le_trans (le_max_left _ _) hT
  have htFalse : Tfalse ≤ t := le_trans (le_max_right _ _) hT
  have hsSeen := hTseen t htSeen
  have hseen : (seenEndpoints (streamPrefix stream t)).Nonempty := ⟨s, hsSeen⟩
  change I t (streamPrefix stream t) = s
  have hySeen := hmem t _ hseen
  have hyLe := hmin t _ hseen s hsSeen
  have hsLe : streamAbsenceCount stream s t ≤ k := trueCenter_streamAbsenceCount_le hP
  have hyLeK : streamAbsenceCount stream (I t (streamPrefix stream t)) t ≤ k := by
    rw [← absenceCount_streamPrefix stream _ t]
    rw [← absenceCount_streamPrefix stream s t] at hsLe
    exact hyLe.trans hsLe
  have hyEarly : I t (streamPrefix stream t) ∈ early :=
    seen_early_of_streamAbsenceCount_le hySeen hyLeK
  by_contra hys
  have hle : threshold (I t (streamPrefix stream t)) ≤ Tfalse :=
    Finset.le_sup (f := id) (Finset.mem_image_of_mem threshold hyEarly)
  have hgt := hthreshold _ hys t (hle.trans htFalse)
  omega

/-- Theorem 6.6 with Algorithm 1 as printed: the fixed-enumeration
tie-breaking identifier recovers every co-singleton under every finite
corruption budget. -/
theorem algorithm_1_finitely_identifies :
    ∀ k s stream,
      KContrastivelyIdentifiesFrom k absenceCountTieBreakIdentifier coSingletonFamily s stream :=
  absenceMinimizer_finitely_identifies _
    (fun _ _ h => (absenceCountTieBreakIdentifier_spec h).1)
    (fun _ _ h => (absenceCountTieBreakIdentifier_spec h).2.1)

/-- Theorem 6.6 witnessed by Algorithm 1 with fixed-enumeration
tie-breaking. -/
theorem theorem_6_6_algorithm_1 :
    FinitelyCorruptionContrastivelyIdentifiable coSingletonFamily :=
  ⟨absenceCountTieBreakIdentifier, algorithm_1_finitely_identifies⟩

/-- Example 6.7: on the displayed six-edge prefix, Algorithm 1 outputs the
hole `3` (checked by evaluation). -/
theorem example_6_7_algorithm_1_output :
    absenceCountTieBreakIdentifier 6 example67History = 3 := by
  decide

/-! ## Example 6.7: behaviour along every extension -/

/-- Example 6.7, final sentence.  Along every `1`-corrupted contrastive
presentation of `h_3` extending the displayed prefix, the absence count of
`3` stays at most `1` while the count of every other point diverges. -/
theorem example_6_7_extension_asymptotics (stream : ℕ → Edge ℕ)
    (_hprefix : streamPrefix stream 6 = example67History)
    (hP : IsKCorruptedContrastivePresentation 1 stream (coSingletonSupport 3)) :
    (∀ t, streamAbsenceCount stream 3 t ≤ 1) ∧
      ∀ x, x ≠ 3 → ∀ K : ℕ, ∃ T, ∀ t, T ≤ t → K < streamAbsenceCount stream x t :=
  ⟨fun _ => trueCenter_streamAbsenceCount_le hP, fun _ hx K =>
    eventually_streamAbsenceCount_gt (falseCenter_omission_indices_infinite hx hP) K⟩

/-- One valid extension of Example 6.7's prefix: after the six displayed
pairs, emit `{3, x}` for `x = 0, 1, 2, 4, 5, 6, …`. -/
def example67Extension (n : ℕ) : Edge ℕ :=
  if h : n < 6 then example67History ⟨n, h⟩
  else if h' : n - 6 < 3 then ⟨3, n - 6, by omega⟩ else ⟨3, n - 5, by omega⟩

/-- The extension statement of Example 6.7 is not vacuous: the displayed
prefix extends to a `1`-corrupted contrastive presentation of `h_3`. -/
theorem example_6_7_extension_exists :
    streamPrefix example67Extension 6 = example67History ∧
      IsKCorruptedContrastivePresentation 1 example67Extension (coSingletonSupport 3) := by
  have hviol : Generic.ViolationIndices example67Extension (Crosses (coSingletonSupport 3)) =
      {2} := by
    ext n
    simp only [Generic.ViolationIndices, Set.mem_setOf_eq, Set.mem_singleton_iff,
      crosses_coSingletonSupport_iff_incident]
    by_cases hn : n < 6
    · interval_cases n <;> decide
    · simp only [example67Extension, dif_neg hn]
      split_ifs <;> simp only [Incident, true_or, not_true_eq_false, false_iff] <;> omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext i
    simp [streamPrefix, example67Extension, i.isLt]
  · rw [hviol]
    exact Set.finite_singleton 2
  · rw [hviol, Set.ncard_singleton]
  · intro x hx
    have hx3 : x ≠ 3 := hx
    by_cases hlt : x < 3
    · refine ⟨x + 6, Or.inr ?_⟩
      simp only [example67Extension, dif_neg (show ¬x + 6 < 6 by omega),
        dif_pos (show x + 6 - 6 < 3 by omega)]
      omega
    · refine ⟨x + 5, Or.inr ?_⟩
      simp only [example67Extension, dif_neg (show ¬x + 5 < 6 by omega),
        dif_neg (show ¬x + 5 - 6 < 3 by omega)]
      omega

/-! ## Appendix E.1: corrupted contrastive generation -/

/-- Definition E.1 for one target: on every `k`-corrupted contrastive
presentation of `h`, the generator eventually outputs unseen positives of
`h`. -/
def KCorruptedGeneratesFrom (k : ℕ) (G : ContrastiveGenerator α) (h : Set α) : Prop :=
  ∀ stream : ℕ → Edge α, IsKCorruptedContrastivePresentation k stream h →
    ∃ T, ∀ t, T ≤ t →
      generatorOutput G stream t ∈ h ∧
        generatorOutput G stream t ∉ seenPrefix (streamPrefix stream t)

/-- Definition E.1: `𝓗 ∈ k-CtrGen`. -/
def KContrastivelyGeneratable (k : ℕ) (𝓗 : Set (Set α)) : Prop :=
  ∃ G : ContrastiveGenerator α, ∀ h, h ∈ 𝓗 → KCorruptedGeneratesFrom k G h

/-- Definition E.1: `𝓗 ∈ Fin-CtrGen`, one generator for every finite
corruption budget. -/
def FinitelyCorruptionContrastivelyGeneratable (𝓗 : Set (Set α)) : Prop :=
  ∃ G : ContrastiveGenerator α, ∀ k, ∀ h, h ∈ 𝓗 → KCorruptedGeneratesFrom k G h

/-- A `0`-corrupted contrastive presentation is a clean valid one. -/
theorem isKCorruptedContrastivePresentation_zero_iff (stream : ℕ → Edge α) (h : Set α) :
    IsKCorruptedContrastivePresentation 0 stream h ↔ IsContrastivePresentation stream h := by
  constructor
  · rintro ⟨hfin, hcard, hcov⟩
    have hempty : Generic.ViolationIndices stream (Crosses h) = ∅ :=
      (Set.ncard_eq_zero hfin).mp (Nat.le_zero.mp hcard)
    refine ⟨fun n => ?_, hcov⟩
    by_contra hn
    have hmem : n ∈ Generic.ViolationIndices stream (Crosses h) := hn
    rw [hempty] at hmem
    exact hmem
  · rintro ⟨hcross, hcov⟩
    have hempty : Generic.ViolationIndices stream (Crosses h) = ∅ := by
      ext n
      simp [Generic.ViolationIndices, hcross n]
    refine ⟨?_, ?_, hcov⟩
    · rw [hempty]
      exact Set.finite_empty
    · rw [hempty, Set.ncard_empty]

/-- Definition E.1 at budget `0` is ordinary contrastive generation. -/
theorem definition_E_1_zero_budget (𝓗 : Set (Set α)) :
    KContrastivelyGeneratable 0 𝓗 ↔ ContrastivelyGeneratable 𝓗 := by
  simp only [KContrastivelyGeneratable, KCorruptedGeneratesFrom, ContrastivelyGeneratable,
    GeneratesFrom, isKCorruptedContrastivePresentation_zero_iff]

/-- `Fin-CtrGen ⊆ k-CtrGen` for every budget `k`. -/
theorem finitelyCorruption_generatable_implies_k {𝓗 : Set (Set α)}
    (hfin : FinitelyCorruptionContrastivelyGeneratable 𝓗) (k : ℕ) :
    KContrastivelyGeneratable k 𝓗 := by
  obtain ⟨G, hG⟩ := hfin
  exact ⟨G, hG k⟩

/-- Remark E.2, identify-then-generate at a fixed budget: `k`-corrupted
contrastive identification of a UUS family yields `k`-corrupted contrastive
generation of its range. -/
theorem remark_E_2_identify_then_generate_at (k : ℕ) (F : Generic.LanguageFamily α)
    (hInf : ∀ i, (F i).Infinite) :
    KContrastivelyIdentifiable k F → KContrastivelyGeneratable k (Set.range F) := by
  rintro ⟨I, hI⟩
  refine ⟨freshFromContrastiveGuess F hInf I, ?_⟩
  rintro h ⟨z, rfl⟩ stream hstream
  obtain ⟨j, hj, T, hT⟩ := hI z stream hstream
  refine ⟨T, fun t ht => ?_⟩
  have hguess : I t (streamPrefix stream t) = j := hT t ht
  have hspec := freshFromContrastiveGuess_spec F hInf I (streamPrefix stream t)
  rw [hguess, hj] at hspec
  exact hspec

/-- Remark E.2, identify-then-generate: one budget-independent identifier of a
UUS family yields one budget-independent generator, i.e.
`Fin-CtrId ⊆ Fin-CtrGen` on UUS families. -/
theorem remark_E_2_identify_then_generate (F : Generic.LanguageFamily α)
    (hInf : ∀ i, (F i).Infinite) :
    FinitelyCorruptionContrastivelyIdentifiable F →
      FinitelyCorruptionContrastivelyGeneratable (Set.range F) := by
  rintro ⟨I, hI⟩
  refine ⟨freshFromContrastiveGuess F hInf I, ?_⟩
  rintro k h ⟨z, rfl⟩ stream hstream
  obtain ⟨j, hj, T, hT⟩ := hI k z stream hstream
  refine ⟨T, fun t ht => ?_⟩
  have hguess : I t (streamPrefix stream t) = j := hT t ht
  have hspec := freshFromContrastiveGuess_spec F hInf I (streamPrefix stream t)
  rw [hguess, hj] at hspec
  exact hspec

theorem coSingletonSupport_infinite (s : ℕ) : (coSingletonSupport s).Infinite := by
  have h : coSingletonSupport s = ({s} : Set ℕ)ᶜ := by
    ext x
    simp [coSingletonSupport]
  rw [h]
  exact (Set.finite_singleton s).infinite_compl

/-- Remark E.2: the co-singleton class lies in `Fin-CtrGen`.  The generator
outputs an unseen point of the co-singleton currently named by the
absence-count identifier of Theorem 6.6. -/
theorem remark_E_2 :
    FinitelyCorruptionContrastivelyGeneratable (Set.range coSingletonFamily) :=
  remark_E_2_identify_then_generate coSingletonFamily coSingletonSupport_infinite
    GenLimit.ContrastiveGeneration.theorem_6_6

end GenLimit.ContrastiveGeneration.Results
