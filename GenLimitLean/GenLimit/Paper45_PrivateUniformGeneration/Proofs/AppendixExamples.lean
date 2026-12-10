import GenLimit.Paper45_PrivateUniformGeneration.RobustClosure
import GenLimit.Paper45_PrivateUniformGeneration.Proofs.InteriorPointOne
import GenLimit.Paper45_PrivateUniformGeneration.Proofs.Cores
import GenLimit.Paper45_PrivateUniformGeneration.Proofs.Exclusion
import GenLimit.Paper45_PrivateUniformGeneration.Proofs.HellyObstruction
import GenLimit.Paper45_PrivateUniformGeneration.Proofs.BinaryBranching
import GenLimit.Paper45_PrivateUniformGeneration.Examples
import GenLimit.Paper02_LearningTheory.Prediction

/-!
# Trees and facts for the example classes of Appendices A, C and D

Wang and Ye (arXiv:2611.00797v1), Appendices A, C and D, pp. 30–33. The
halving interval trees (Lemma A.1), the spine languages (Lemma A.2), the
row-omitting trees (Lemma C.1), the shattering of finite extensions
(Lemma C.2), the prefix languages and their trees (Lemma D.1), and the row
structure of the omit class (Lemma D.2). The lemmas themselves are in
`Results.Supporting`.
-/

namespace GenLimit.PrivateUniformGeneration

open MeasureTheory GenLimit.Generic
open scoped ENNReal

universe u

variable {X : Type u}

/-- Halve the interval at each level (proof of Lemma A.1). -/
def intervalTree : ℕ → ℚ → ℚ → LTree ℚ
  | 0, a, b => LTree.leaf (Set.Ioo a b)
  | r + 1, a, b => LTree.mk (Set.Ioo a b) Bool fun t =>
      if t then intervalTree r a ((a + b) / 2) else intervalTree r ((a + b) / 2) b

/-- The root label of `intervalTree`. -/
theorem intervalTree_label (r : ℕ) (a b : ℚ) : (intervalTree r a b).label = Set.Ioo a b := by
  cases r <;> rfl

/-- `intervalTree r a b` is a binary nested branching tree of depth `r + 1`. -/
theorem isNBTree_intervalTree :
    ∀ (r : ℕ) (a b : ℚ), a < b → IsNBTree Examples.intervalClass ⊤ (r + 1) (intervalTree r a b) := by
  have hmem : ∀ a b : ℚ, a < b → Set.Ioo a b ∈ infClosure Examples.intervalClass :=
    fun a b hab => ⟨{Set.Ioo a b}, Set.singleton_subset_iff.2 ⟨a, b, hab, rfl⟩,
      Set.singleton_nonempty _, Set.sInter_singleton _, Set.Ioo_infinite hab⟩
  intro r
  induction r with
  | zero =>
    intro a b hab
    exact ⟨hmem a b hab, show IsEmpty PEmpty from inferInstance⟩
  | succ r ih =>
    intro a b hab
    have h1 : a < (a + b) / 2 := left_lt_add_div_two.2 hab
    have h2 : (a + b) / 2 < b := add_div_two_lt_right.2 hab
    refine ⟨hmem a b hab, ⟨true⟩, le_top, fun (t : Bool) => ?_, ?_, fun (t : Bool) => ?_⟩
    · cases t
      · change (intervalTree r ((a + b) / 2) b).label ⊆ Set.Ioo a b
        rw [intervalTree_label]
        exact Set.Ioo_subset_Ioo h1.le le_rfl
      · change (intervalTree r a ((a + b) / 2)).label ⊆ Set.Ioo a b
        rw [intervalTree_label]
        exact Set.Ioo_subset_Ioo le_rfl h2.le
    · refine Set.finite_empty.subset fun z hz => ?_
      rw [Set.mem_iInter] at hz
      have hf := hz false
      have ht := hz true
      change z ∈ (intervalTree r ((a + b) / 2) b).label at hf
      change z ∈ (intervalTree r a ((a + b) / 2)).label at ht
      rw [intervalTree_label] at hf ht
      exact absurd (ht.2.trans hf.1) (lt_irrefl _)
    · cases t
      · exact ih _ _ h2
      · exact ih _ _ h1

/-- Two distinct spine languages meet only in the spine `{0} × [n]`. -/
theorem spineLanguage_inter_subset {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≠ m) :
    Examples.spineLanguage n ∩ Examples.spineLanguage m ⊆ {p | p.1 = 0 ∧ p.2 ≤ n} := by
  rintro p ⟨h1, h2⟩
  simp only [Examples.spineLanguage, Set.mem_setOf_eq] at h1 h2 ⊢
  omega

/-- The spine segment `{0} × [0, n]` is finite. -/
theorem finite_spine (n : ℕ) : {p : ℕ × ℕ | p.1 = 0 ∧ p.2 ≤ n}.Finite :=
  ((Set.finite_singleton 0).prod (Set.finite_Iic n)).subset fun p hp => ⟨hp.1, hp.2⟩

/-- Every spine language is infinite. -/
theorem spineLanguage_infinite (n : ℕ) : (Examples.spineLanguage n).Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun k : ℕ => (n, k))
    (fun a b h => by simpa using h) fun _ => Or.inr rfl

/-- Nested spine languages are equal. -/
theorem spineLanguage_subset_iff {n m : ℕ} (hm : 1 ≤ m)
    (h : Examples.spineLanguage m ⊆ Examples.spineLanguage n) : m = n := by
  have := h (show ((m, 0) : ℕ × ℕ) ∈ Examples.spineLanguage m from Or.inr rfl)
  simp only [Examples.spineLanguage, Set.mem_setOf_eq] at this
  omega

/-- `(C₂)∞∩ = C₂` for the spine class. -/
theorem infClosure_spineClass_subset :
    infClosure Examples.spineClass ⊆ Examples.spineClass := by
  rintro K ⟨F, hF, ⟨L0, hL0⟩, rfl, hinf⟩
  obtain ⟨n, hn, rfl⟩ := hF hL0
  have hall : ∀ L ∈ F, L = Examples.spineLanguage n := by
    intro L hL
    obtain ⟨m, hm, rfl⟩ := hF hL
    by_contra hne
    have hnm : n ≠ m := fun h => hne (h ▸ rfl)
    exact hinf ((finite_spine n).subset ((Set.subset_inter (Set.sInter_subset_of_mem hL0)
      (Set.sInter_subset_of_mem hL)).trans (spineLanguage_inter_subset hn hnm)))
  refine ⟨n, hn, Set.Subset.antisymm (Set.sInter_subset_of_mem hL0) fun x hx => ?_⟩
  exact Set.mem_sInter.2 fun L hL => (hall L hL) ▸ hx

/-- The rows outside a finite set `A`. -/
def rowsOutside (A : Finset ℕ) : Set (ℕ × ℕ) := {p | p.1 ∉ A}

/-- Remove one more row at each level (proof of Lemma C.1). -/
def omitRowTree : ℕ → Finset ℕ → LTree (ℕ × ℕ)
  | 0, A => LTree.leaf (rowsOutside A)
  | r + 1, A => LTree.mk (rowsOutside A) {i // i ∉ A} fun i => omitRowTree r (insert i.1 A)

/-- The root label of `omitRowTree`. -/
theorem omitRowTree_label (r : ℕ) (A : Finset ℕ) : (omitRowTree r A).label = rowsOutside A := by
  cases r <;> rfl

/-- `omitRowTree r A` is a nested branching tree of depth `r + 1`. -/
theorem isNBTree_omitRowTree :
    ∀ (r : ℕ) (A : Finset ℕ), A.Nonempty →
      IsNBTree Examples.omitRowClass ⊤ (r + 1) (omitRowTree r A) := by
  have hmem : ∀ A : Finset ℕ, A.Nonempty →
      rowsOutside A ∈ infClosure Examples.omitRowClass := by
    intro A hA
    refine ⟨Examples.omitRowLanguage '' ↑A, by rintro _ ⟨i, -, rfl⟩; exact ⟨i, rfl⟩,
      ?_, ?_, ?_⟩
    · obtain ⟨i, hi⟩ := hA
      exact ⟨_, i, hi, rfl⟩
    · ext p
      simp [rowsOutside, Examples.omitRowLanguage]
    · obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset A
      exact Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (m, n))
        (fun a b h => by simpa using h) fun n => hm
  intro r
  induction r with
  | zero =>
    intro A hA
    exact ⟨hmem A hA, show IsEmpty PEmpty from inferInstance⟩
  | succ r ih =>
    intro A hA
    obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset A
    refine ⟨hmem A hA, ⟨⟨m, hm⟩⟩, le_top, fun i => ?_, ?_, fun i => ih _ (Finset.insert_nonempty _ _)⟩
    · change (omitRowTree r (insert i.1 A)).label ⊆ _
      rw [omitRowTree_label]
      exact fun p hp h => hp (Finset.mem_insert_of_mem h)
    · refine Set.finite_empty.subset fun p hp => ?_
      rw [Set.mem_iInter] at hp
      by_cases hpA : p.1 ∈ A
      · have h := hp ⟨m, hm⟩
        change p ∈ (omitRowTree r (insert m A)).label at h
        rw [omitRowTree_label] at h
        exact h (Finset.mem_insert_of_mem hpA)
      · have h := hp ⟨p.1, hpA⟩
        change p ∈ (omitRowTree r (insert p.1 A)).label at h
        rw [omitRowTree_label] at h
        exact h (Finset.mem_insert_self _ _)

/-- The languages `B ∪ F` with `G ⊆ F ⊆ A` finite and `F` disjoint from `E`
shatter Littlestone trees of every depth (proof of Lemma C.2). -/
theorem finiteExtension_shatters {A B : Set X} (hA : A.Infinite) (hAB : Disjoint A B) :
    ∀ (m : ℕ) (G E : Set X), G.Finite → E.Finite → G ⊆ A → Disjoint G E →
      LiRamanTewari.HasShatteredLittlestoneTree
        {L | ∃ F ⊆ A, F.Finite ∧ G ⊆ F ∧ Disjoint F E ∧ L = B ∪ F} m := by
  intro m
  induction m with
  | zero =>
    intro G E hG _ hGA hGE
    exact ⟨.leaf, B ∪ G, G, hGA, hG, subset_rfl, hGE, rfl⟩
  | succ m ih =>
    intro G E hG hE hGA hGE
    obtain ⟨x, hxA, hx⟩ := (hA.diff (hG.union hE)).nonempty
    rw [Set.mem_union, not_or] at hx
    obtain ⟨Tl, hTl⟩ := ih G (insert x E) hG (hE.insert x) hGA
      (Set.disjoint_insert_right.2 ⟨hx.1, hGE⟩)
    obtain ⟨Tr, hTr⟩ := ih (insert x G) E (hG.insert x) hE (Set.insert_subset hxA hGA)
      (Set.disjoint_insert_left.2 ⟨hx.2, hGE⟩)
    refine ⟨.node x Tl Tr, LiRamanTewari.littlestoneShattered_mono ?_ hTl,
      LiRamanTewari.littlestoneShattered_mono ?_ hTr⟩
    · rintro _ ⟨F, hFA, hF, hGF, hFE, rfl⟩
      refine ⟨⟨F, hFA, hF, hGF, Set.disjoint_of_subset_right (Set.subset_insert _ _) hFE, rfl⟩, ?_⟩
      simp only [Bool.false_eq_true, iff_false, Set.mem_union, not_or]
      exact ⟨Set.disjoint_left.1 hAB hxA, fun hxF =>
        Set.disjoint_left.1 hFE hxF (Set.mem_insert _ _)⟩
    · rintro _ ⟨F, hFA, hF, hGF, hFE, rfl⟩
      refine ⟨⟨F, hFA, hF, (Set.subset_insert _ _).trans hGF, hFE, rfl⟩, ?_⟩
      simp only [iff_true]
      exact Or.inr (hGF (Set.mem_insert _ _))

/-- Pad a word of length at most `q` with `false` to a point of `{0,1}^q`. -/
def padWord (q : ℕ) (s : List Bool) : Fin q → Bool := fun i => s.getD i false

/-- A word is a prefix of its padding. -/
theorem prefix_padWord {q : ℕ} {s : List Bool} (hs : s.length ≤ q) :
    s <+: List.ofFn (padWord q s) := by
  rw [List.prefix_iff_eq_take]
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  simp [padWord, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]

/-- Every `L_s` is infinite. -/
theorem prefixLanguage_infinite {q : ℕ} {s : List Bool} (hs : s.length ≤ q) :
    (Examples.prefixLanguage q s).Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (padWord q s, n))
    (fun a b h => by simpa using h) fun _ => prefix_padWord hs

/-- Two prefix languages meeting in a point have comparable words. -/
theorem prefix_comparable {q : ℕ} {s t : List Bool} {p : (Fin q → Bool) × ℕ}
    (hs : p ∈ Examples.prefixLanguage q s) (ht : p ∈ Examples.prefixLanguage q t)
    (hst : t.length ≤ s.length) : t <+: s :=
  List.prefix_of_prefix_length_le ht hs hst

/-- Longer words give smaller languages. -/
theorem prefixLanguage_mono {q : ℕ} {s t : List Bool} (hts : t <+: s) :
    Examples.prefixLanguage q s ⊆ Examples.prefixLanguage q t :=
  fun _ hp => hts.trans hp

/-- A subfamily of `C_bin,q` with pairwise infinite intersections contains its
longest word's language in its intersection. -/
theorem prefixClass_sInter_of_pairwise {q : ℕ} {F : Set (Set ((Fin q → Bool) × ℕ))}
    (hF : F ⊆ Examples.prefixClass q) (hne : F.Nonempty)
    (hpair : ∀ L ∈ F, ∀ L' ∈ F, (L ∩ L').Nonempty) :
    ∃ s : List Bool, s.length ≤ q ∧ Examples.prefixLanguage q s ⊆ ⋂₀ F := by
  have hfin : {s : List Bool | s.length ≤ q ∧ Examples.prefixLanguage q s ∈ F}.Finite :=
    (List.finite_length_le Bool q).subset fun s hs => hs.1
  obtain ⟨L, hL⟩ := hne
  obtain ⟨s0, hs0, rfl⟩ := hF hL
  obtain ⟨s, ⟨hsq, hsF⟩, hmax⟩ := Set.exists_max_image _ List.length hfin ⟨s0, hs0, hL⟩
  refine ⟨s, hsq, fun p hp M hM => ?_⟩
  obtain ⟨t, htq, rfl⟩ := hF hM
  obtain ⟨p', hp1, hp2⟩ := hpair _ hsF _ hM
  exact prefixLanguage_mono (prefix_comparable hp1 hp2 (hmax t ⟨htq, hM⟩)) hp

/-- The complete binary prefix tree below `L_s`. -/
def prefixTree (q : ℕ) : ℕ → List Bool → LTree ((Fin q → Bool) × ℕ)
  | 0, s => LTree.leaf (Examples.prefixLanguage q s)
  | r + 1, s => LTree.mk (Examples.prefixLanguage q s) Bool fun b => prefixTree q r (s ++ [b])

/-- The root label of `prefixTree`. -/
theorem prefixTree_label (q r : ℕ) (s : List Bool) :
    (prefixTree q r s).label = Examples.prefixLanguage q s := by
  cases r <;> rfl

/-- The prefix tree below a word of length `|s| ≤ q - r` has depth `r + 1`. -/
theorem isNBTree_prefixTree {q : ℕ} :
    ∀ (r : ℕ) (s : List Bool), s.length + r ≤ q →
      IsNBTree (Examples.prefixClass q) ⊤ (r + 1) (prefixTree q r s) := by
  have hmem : ∀ s : List Bool, s.length ≤ q →
      Examples.prefixLanguage q s ∈ infClosure (Examples.prefixClass q) := fun s hs =>
    ⟨{Examples.prefixLanguage q s}, by simpa using ⟨s, hs, rfl⟩, by simp, by simp,
      prefixLanguage_infinite hs⟩
  intro r
  induction r with
  | zero =>
    intro s hs
    exact ⟨hmem s (by omega), show IsEmpty PEmpty from inferInstance⟩
  | succ r ih =>
    intro s hs
    refine ⟨hmem s (by omega), ⟨true⟩, le_top, fun (b : Bool) => ?_, ?_,
      fun (b : Bool) => ih (s ++ [b]) (by simp; omega)⟩
    · change (prefixTree q r (s ++ [b])).label ⊆ _
      rw [prefixTree_label]
      exact prefixLanguage_mono (List.prefix_append _ _)
    · refine Set.finite_empty.subset fun p hp => ?_
      rw [Set.mem_iInter] at hp
      have h1 := hp true
      have h0 := hp false
      change p ∈ (prefixTree q r (s ++ [true])).label at h1
      change p ∈ (prefixTree q r (s ++ [false])).label at h0
      rw [prefixTree_label] at h1 h0
      have := prefix_comparable h1 h0 (by simp)
      simp at this

/-- Distinct indices omit distinct rows. -/
theorem omitLanguage_injective (k : ℕ) : Function.Injective (Examples.omitLanguage k) := by
  intro i j h
  have : ((i, 0) : Fin k × ℕ) ∈ Examples.omitLanguage k j ↔ (i, 0) ∈ Examples.omitLanguage k i := by
    rw [h]
  simp only [Examples.omitLanguage, Set.mem_setOf_eq, ne_eq, not_true_eq_false, iff_false,
    not_not] at this
  exact this

/-- Members of `(C_omit,k)∞∩` are unions of rows, omit some row and contain some
row. -/
theorem omitClass_rows {k : ℕ} {K : Set (Fin k × ℕ)} (hK : K ∈ infClosure (Examples.omitClass k)) :
    (∀ p, p ∈ K ↔ (p.1, 0) ∈ K) ∧ (∃ i, (i, 0) ∉ K) ∧ ∃ i, (i, 0) ∈ K := by
  obtain ⟨F, hF, ⟨L, hL⟩, rfl, hinf⟩ := hK
  refine ⟨fun p => ?_, ?_, ?_⟩
  · simp only [Set.mem_sInter]
    refine forall₂_congr fun M hM => ?_
    obtain ⟨i, rfl⟩ := hF hM
    simp [Examples.omitLanguage]
  · obtain ⟨i, rfl⟩ := hF hL
    exact ⟨i, fun h => by simpa [Examples.omitLanguage] using h _ hL⟩
  · obtain ⟨p, hp⟩ := hinf.nonempty
    refine ⟨p.1, ?_⟩
    simp only [Set.mem_sInter] at hp ⊢
    intro M hM
    obtain ⟨i, rfl⟩ := hF hM
    simpa [Examples.omitLanguage] using hp _ hM

end GenLimit.PrivateUniformGeneration
