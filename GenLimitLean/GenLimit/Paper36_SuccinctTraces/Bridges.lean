import GenLimit.Paper36_SuccinctTraces.Proofs.ListIdentification
import GenLimit.Paper00A_PositiveDataInference.Semantic.Characterization
import GenLimit.Paper00_LanguageIdentification.Text.Superfinite
import GenLimit.Paper14_ListLanguageIdentification.Definitions
import GenLimit.Paper26_IdentificationWithComputationalTrace.DFA
import GenLimit.Paper26_IdentificationWithComputationalTrace.Edits
import GenLimit.Support.LeastCandidate
import Mathlib.Logic.Equiv.List

/-!
# Succinct traces: bridges to P00, P00A, P14 and P26

* **P00A (Angluin).** Identification with color traces is Angluin's semantic
  identification of the *annotated family* `{(x, trace_{c_L}(x)) : x ∈ L}`, and
  Theorem 1's condition is Angluin's Condition 2 for that family. Theorem 1 is
  then `Angluin.semanticallyInferrable_iff_conditionTwo`. With a one-color
  palette, identification with traces is plain identification (p. 5).
* **P00 (Gold).** Over the unary alphabet, one-color identification of a
  family of unary languages is Gold's text identification of the corresponding
  family of subsets of `ℕ` (lengths).
* **P14 (Charikar–Pabbaraju–Tewari).** `k`-list identifiability gives
  identifiability with `k` colors (p. 7); the cofinite collection is not
  `k`-list identifiable for any `k` (CPT25, Remark 3, quoted on p. 7).
* **P26 (Peng–Saberi–Velegkas).** P26's computational trace of a binary DFA is
  the state color trace with the identity coloring (color = state name), and a
  state coloring coarsens it (p. 5). A trace at Hamming distance `d` from the
  true trace is within edit distance `d` in P26's edit model.
-/

namespace GenLimit.SuccinctTraces.Bridges

open GenLimit.SuccinctTraces GenLimit.Generic

variable {σ P : Type}

/-! ## P00A: the annotated family -/

/-- The annotated family `i ↦ {(x, trace_{c_{F i}}(x)) : x ∈ F i}` over the
universe `List σ × List P`. -/
def annotatedFamily (F : Generic.LanguageFamily (List σ)) (c : ColoringScheme σ P) :
    Generic.LanguageFamily (List σ × List P) :=
  fun i => annotate (c (F i)) '' F i

theorem mem_annotatedFamily {F : Generic.LanguageFamily (List σ)} {c : ColoringScheme σ P}
    {i : ℕ} {p : List σ × List P} :
    p ∈ annotatedFamily F c i ↔ p.1 ∈ F i ∧ p.2 = trace (c (F i)) p.1 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, rfl⟩
  · rintro ⟨h1, h2⟩
    refine ⟨p.1, h1, ?_⟩
    rw [annotate, ← h2]

/-- Forgetting the traces recovers the language. -/
theorem fst_image_annotatedFamily (F : Generic.LanguageFamily (List σ))
    (c : ColoringScheme σ P) (i : ℕ) : Prod.fst '' annotatedFamily F c i = F i := by
  simp [annotatedFamily, Set.image_image, annotate]

theorem eq_of_annotatedFamily_eq {F : Generic.LanguageFamily (List σ)} {c : ColoringScheme σ P}
    {i j : ℕ} (h : annotatedFamily F c i = annotatedFamily F c j) : F i = F j := by
  rw [← fst_image_annotatedFamily F c i, ← fst_image_annotatedFamily F c j, h]

/-- The least index of the language `F i`, the library's
`GenLimit.Support.leastEquivalentIndex`; used to turn the paper's semantic
convergence into convergence to one fixed index. -/
noncomputable def canonicalIndex (F : Generic.LanguageFamily (List σ)) (i : ℕ) : ℕ :=
  GenLimit.Support.leastEquivalentIndex F i

theorem canonicalIndex_spec (F : Generic.LanguageFamily (List σ)) (i : ℕ) :
    F (canonicalIndex F i) = F i :=
  GenLimit.Support.leastEquivalentIndex_spec F i

theorem canonicalIndex_congr (F : Generic.LanguageFamily (List σ)) {i j : ℕ} (h : F i = F j) :
    canonicalIndex F i = canonicalIndex F j :=
  le_antisymm
    (GenLimit.Support.leastEquivalentIndex_minimal F i _
      ((GenLimit.Support.leastEquivalentIndex_spec F j).trans h.symm))
    (GenLimit.Support.leastEquivalentIndex_minimal F j _
      ((GenLimit.Support.leastEquivalentIndex_spec F i).trans h))

/-- Identification with color traces is Angluin's semantic identification of
the annotated family. The paper's success criterion (eventually every guess
denotes the target) and Core's strong one (eventually one fixed index) agree
for possibly noncomputable learners. -/
theorem identifiableWithTraces_iff_semanticallyInferrable
    (F : Generic.LanguageFamily (List σ)) (c : ColoringScheme σ P) :
    IdentifiableWithTraces F c ↔ Angluin.SemanticallyInferrable (annotatedFamily F c) := by
  constructor
  · rintro ⟨A, hA⟩
    refine ⟨fun h => canonicalIndex F (A h), fun z s hs => ?_⟩
    let x : Generic.Stream (List σ) := fun n => (s n).1
    have hmem : ∀ n, s n ∈ annotatedFamily F c z := fun n => hs ▸ Set.mem_range_self n
    have hseq : annotatedStream (c (F z)) x = s := by
      funext n
      obtain ⟨_, h2⟩ := mem_annotatedFamily.mp (hmem n)
      simp [annotatedStream, annotate, x, h2.symm]
    have hx : Generic.Presents x (F z) := by
      apply Set.Subset.antisymm
      · rintro _ ⟨n, rfl⟩
        exact (mem_annotatedFamily.mp (hmem n)).1
      · intro y hy
        have : annotate (c (F z)) y ∈ Set.range s := hs ▸ ⟨y, hy, rfl⟩
        obtain ⟨n, hn⟩ := this
        exact ⟨n, by simp [x, hn, annotate]⟩
    obtain ⟨T, hT⟩ := hA z x hx
    refine ⟨canonicalIndex F z, ?_, T, fun t ht => ?_⟩
    · show annotate (c (F (canonicalIndex F z))) '' F (canonicalIndex F z) =
        annotate (c (F z)) '' F z
      rw [canonicalIndex_spec F z]
    · have := hT t ht
      rw [hseq] at this
      exact canonicalIndex_congr F this
  · rintro ⟨M, hM⟩
    refine ⟨M, fun z x hx => ?_⟩
    have hs : Generic.Presents (annotatedStream (c (F z)) x) (annotatedFamily F c z) := by
      show Set.range (fun n => annotate (c (F z)) (x n)) = annotate (c (F z)) '' F z
      rw [← hx, ← Set.range_comp]
      rfl
    obtain ⟨name, hname, T, hT⟩ := hM z _ hs
    refine ⟨T, fun t ht => ?_⟩
    have e : M (textPrefix (annotatedStream (c (F z)) x) t) = name := hT t ht
    rw [e]
    exact eq_of_annotatedFamily_eq hname

/-- Theorem 1's condition is Angluin's Condition 2 (finite tell-tales) for the
annotated family. -/
theorem traceTellTaleCondition_iff_conditionTwo
    (F : Generic.LanguageFamily (List σ)) (c : ColoringScheme σ P) :
    TraceTellTaleCondition F c ↔ Angluin.ConditionTwo (annotatedFamily F c) := by
  classical
  constructor
  · intro h i
    obtain ⟨T, hTi, hT⟩ := h i
    refine ⟨T.image (annotate (c (F i))), ?_, ?_⟩
    · intro p hp
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hp
      obtain ⟨x, hx, rfl⟩ := hp
      exact ⟨x, hTi hx, rfl⟩
    · intro j hTj hji
      have hsub : F j ⊆ F i := by
        intro x hx
        exact (mem_annotatedFamily.mp (hji ⟨x, hx, rfl⟩)).1
      have hagree : ∀ x ∈ F j, trace (c (F j)) x = trace (c (F i)) x := by
        intro x hx
        exact (mem_annotatedFamily.mp (hji ⟨x, hx, rfl⟩)).2
      by_cases heq : F j = F i
      · show annotate (c (F i)) '' F i ⊆ annotate (c (F j)) '' F j
        rw [heq]
      · rcases hT j (HasSubset.Subset.ssubset_of_ne hsub heq) with hn | ⟨x, hx, hne⟩
        · exfalso
          apply hn
          intro x hx
          have hmem : annotate (c (F i)) x ∈ annotatedFamily F c j :=
            hTj (by simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]; exact ⟨x, hx, rfl⟩)
          exact (mem_annotatedFamily.mp hmem).1
        · exact absurd (hagree x hx) hne
  · intro h i
    obtain ⟨T', hT'i, hT'⟩ := h i
    refine ⟨T'.image Prod.fst, ?_, fun j hji => ?_⟩
    · intro x hx
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      exact (mem_annotatedFamily.mp (hT'i hp)).1
    · by_contra hcon
      push_neg at hcon
      obtain ⟨hTj, hagree⟩ := hcon
      have hGji : annotatedFamily F c j ⊆ annotatedFamily F c i := by
        rintro p hp
        obtain ⟨h1, h2⟩ := mem_annotatedFamily.mp hp
        exact mem_annotatedFamily.mpr ⟨hji.1 h1, h2.trans (hagree _ h1)⟩
      have hT'j : (↑T' : Set (List σ × List P)) ⊆ annotatedFamily F c j := by
        intro p hp
        obtain ⟨h1, h2⟩ := mem_annotatedFamily.mp (hT'i hp)
        have hxj : p.1 ∈ F j :=
          hTj (by simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]; exact ⟨p, hp, rfl⟩)
        exact mem_annotatedFamily.mpr ⟨hxj, h2.trans (hagree _ hxj).symm⟩
      have hGij := hT' j hT'j hGji
      apply hji.2
      intro x hx
      exact (mem_annotatedFamily.mp (hGij ⟨x, hx, rfl⟩)).1

/-- One color carries no information (p. 5): with a palette of at most one
color, identification with traces is Angluin's semantic identification of `F`
itself. -/
theorem identifiableWithTraces_subsingleton_iff [Subsingleton P]
    (F : Generic.LanguageFamily (List σ)) (c : ColoringScheme σ P) :
    IdentifiableWithTraces F c ↔ Angluin.SemanticallyInferrable F := by
  constructor
  · rintro ⟨A, hA⟩
    refine ⟨fun h => canonicalIndex F (A (h.map (annotate (c Set.univ)))), fun z x hx => ?_⟩
    obtain ⟨T, hT⟩ := hA z x hx
    refine ⟨canonicalIndex F z, canonicalIndex_spec F z, T, fun t ht => ?_⟩
    have hc : c Set.univ = c (F z) := funext fun _ => Subsingleton.elim _ _
    have e : (textPrefix x t).map (annotate (c Set.univ)) =
        textPrefix (annotatedStream (c (F z)) x) t := by
      simp [textPrefix, annotatedStream, hc, Function.comp_def]
    show canonicalIndex F (A ((textPrefix x t).map (annotate (c Set.univ)))) = canonicalIndex F z
    rw [e]
    exact canonicalIndex_congr F (hT t ht)
  · rintro ⟨M, hM⟩
    refine ⟨fun h => M (h.map Prod.fst), fun z x hx => ?_⟩
    obtain ⟨name, hname, T, hT⟩ := hM z x hx
    refine ⟨T, fun t ht => ?_⟩
    have e : (textPrefix (annotatedStream (c (F z)) x) t).map Prod.fst = textPrefix x t := by
      simp [textPrefix, annotatedStream, annotate, Function.comp_def]
    show F (M ((textPrefix (annotatedStream (c (F z)) x) t).map Prod.fst)) = F z
    rw [e]
    have e2 : M (textPrefix x t) = name := hT t ht
    rw [e2, hname]

/-! ## P00: Gold's model over the unary alphabet -/

/-- The unary language `{1^n : n ∈ L}` of a set of lengths `L ⊆ ℕ`. -/
def unaryLanguage (L : Set ℕ) : Set (List Unit) :=
  {x | x.length ∈ L}

theorem unit_list_eq_replicate (x : List Unit) : x = List.replicate x.length () :=
  List.eq_replicate_iff.mpr ⟨rfl, fun _ _ => rfl⟩

theorem replicate_mem_unaryLanguage {L : Set ℕ} {n : ℕ} :
    List.replicate n () ∈ unaryLanguage L ↔ n ∈ L := by
  simp [unaryLanguage]

theorem unaryLanguage_injective {A B : Set ℕ} (h : unaryLanguage A = unaryLanguage B) : A = B := by
  ext n
  rw [← replicate_mem_unaryLanguage, h, replicate_mem_unaryLanguage]

/-- With one color, identifying the unary languages of a family `F` of subsets
of `ℕ` is Gold's text identification of `F` with its indices as names. -/
theorem unary_oneColor_iff_gold (F : GenLimit.LanguageFamily) :
    IdentifiableWithTraces (fun i => unaryLanguage (F i)) (fun _ _ => () : ColoringScheme Unit Unit) ↔
      Gold.Text.IdentifiableWith (Gold.Text.familyNaming F) (Set.range F) := by
  rw [identifiableWithTraces_subsingleton_iff]
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨fun h => M (h.map (fun n => List.replicate n ())), ?_⟩
    rintro _ ⟨z, rfl⟩ stream hstream
    have hs : Generic.Presents (fun n => List.replicate (stream n) ()) (unaryLanguage (F z)) := by
      apply Set.Subset.antisymm
      · rintro _ ⟨n, rfl⟩
        rw [replicate_mem_unaryLanguage, ← hstream]
        exact ⟨n, rfl⟩
      · intro x hx
        have : x.length ∈ Set.range stream := hstream ▸ hx
        obtain ⟨n, hn⟩ := this
        refine ⟨n, ?_⟩
        show List.replicate (stream n) () = x
        rw [hn]
        exact (unit_list_eq_replicate x).symm
    obtain ⟨name, hname, T, hT⟩ := hM z _ hs
    refine ⟨name, unaryLanguage_injective hname, T, fun t ht => ?_⟩
    have e : (textPrefix stream t).map (fun n => List.replicate n ()) =
        textPrefix (fun n => List.replicate (stream n) ()) t := by
      simp [textPrefix, Function.comp_def]
    show M ((textPrefix stream t).map (fun n => List.replicate n ())) = name
    rw [e]
    exact hT t ht
  · rintro ⟨M, hM⟩
    refine ⟨fun h => M (h.map List.length), fun z x hx => ?_⟩
    have hs : GenLimit.Presents (fun n => (x n).length) (F z) := by
      apply Set.Subset.antisymm
      · rintro _ ⟨n, rfl⟩
        have hx' : Set.range x = unaryLanguage (F z) := hx
        have : x n ∈ unaryLanguage (F z) := hx' ▸ Set.mem_range_self n
        exact this
      · intro n hn
        have hx' : Set.range x = unaryLanguage (F z) := hx
        have : List.replicate n () ∈ Set.range x := hx' ▸ replicate_mem_unaryLanguage.mpr hn
        obtain ⟨m, hm⟩ := this
        exact ⟨m, by simp [hm]⟩
    obtain ⟨name, hname, T, hT⟩ := hM (F z) ⟨z, rfl⟩ _ hs
    refine ⟨name, congrArg unaryLanguage hname, T, fun t ht => ?_⟩
    have e : (textPrefix x t).map List.length = textPrefix (fun n => (x n).length) t := by
      simp [textPrefix, Function.comp_def]
    show M ((textPrefix x t).map List.length) = name
    rw [e]
    exact hT t ht

/-! ## P14: list identification -/

/-- Section 2 (pp. 6–7): if `F` is `k`-list identifiable, then it is
identifiable with `k` colors (color a language by a layer of the
decomposition of CPT25's Theorem 2 containing it). -/
theorem identifiableWithTraces_of_listIdentifiable
    (F : Generic.LanguageFamily (List σ))
    (hpres : ∀ i, ∃ x : Generic.Stream (List σ), Generic.Presents x (F i)) (k : ℕ)
    (h : ListIdentification.ListIdentifiable F k) :
    ∃ c : ColoringScheme σ (Fin k), IdentifiableWithTraces F c := by
  classical
  obtain ⟨c, hc⟩ := traceTellTaleCondition_of_stratification F
    (fun i => (hpres i).elim fun _ hx => nonempty_of_presents hx)
    ((ListIdentification.listIdentifiable_iff_stratification hpres k).mp h)
  exact ⟨c, (identifiableWithTraces_iff_semanticallyInferrable F c).mpr
    (Angluin.semanticallyInferrable_of_conditionTwo _
      ((traceTellTaleCondition_iff_conditionTwo F c).mp hc))⟩

/-- CPT25, Remark 3 (quoted on p. 7): over a nonempty alphabet, the cofinite
collection `{Σ* ∖ F : F finite}` is not `k`-list identifiable for any `k`. -/
theorem cofinite_not_listIdentifiable [Nonempty σ]
    (F : Generic.LanguageFamily (List σ)) (hF : Set.range F = cofiniteCollection σ)
    (k : ℕ) : ¬ ListIdentification.ListIdentifiable F k := by
  classical
  intro h
  exact not_stratification_cofinite F hF k
    ((ListIdentification.listIdentifiable_iff_stratification (cofinite_presentable F hF) k).mp h)

/-! ## P26: computational traces of a DFA -/

/-- A P26 binary DFA as a Mathlib DFA over `Bool`. -/
def ofBinaryDFA {Q : Type} (M : ComputationalTrace.BinaryDFA Q) : DFA Bool Q where
  step := M.step
  start := M.initial
  accept := {q | M.final q = true}

theorem ofBinaryDFA_evalFrom {Q : Type} (M : ComputationalTrace.BinaryDFA Q) (q : Q)
    (w : List Bool) : (ofBinaryDFA M).evalFrom q w = M.run q w :=
  rfl

/-- The translated DFA accepts P26's language. -/
theorem ofBinaryDFA_accepts {Q : Type} (M : ComputationalTrace.BinaryDFA Q) :
    ((ofBinaryDFA M).accepts : Set (List Bool)) = M.language :=
  rfl

theorem inits_map_evalFrom_ofBinaryDFA {Q : Type} (M : ComputationalTrace.BinaryDFA Q)
    (c : Q → P) (q : Q) (x : List Bool) :
    x.inits.map (fun w => c ((ofBinaryDFA M).evalFrom q w)) = (M.trace q x).map c := by
  induction x generalizing q with
  | nil => rfl
  | cons a xs ih =>
    rw [List.inits_cons, List.map_cons, List.map_map]
    simp only [ComputationalTrace.BinaryDFA.trace, List.map_cons]
    congr 1
    exact ih (M.step q a)

/-- A state coloring coarsens P26's computational trace: the state color trace
of `x` is P26's state sequence `M.trace` with every state recolored by `c`. -/
theorem dfaStateTrace_ofBinaryDFA {Q : Type} (M : ComputationalTrace.BinaryDFA Q)
    (c : Q → P) (x : List Bool) :
    dfaStateTrace (ofBinaryDFA M) c x = (M.trace M.initial x).map c :=
  inits_map_evalFrom_ofBinaryDFA M c M.initial x

/-- With the identity coloring (the color of a state is its name), the state
color trace is exactly P26's computational trace (p. 5). -/
theorem dfaStateTrace_ofBinaryDFA_id {Q : Type} (M : ComputationalTrace.BinaryDFA Q)
    (x : List Bool) :
    dfaStateTrace (ofBinaryDFA M) id x = M.trace M.initial x := by
  rw [dfaStateTrace_ofBinaryDFA, List.map_id]

/-! ## P26: Hamming corruption is a special case of edit corruption -/

/-- Two traces of equal length at Hamming distance `d` are related by a P26
edit script of cost `d` (substitutions only). -/
theorem editScript_traceDist {a b : List P} (h : a.length = b.length) :
    ComputationalTrace.EditScript (traceDist a b) a b := by
  classical
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact ComputationalTrace.EditScript.nil
    | cons _ _ => simp at h
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      have hab : a.length = b.length := by simpa using h
      by_cases hxy : x = y
      · subst hxy
        have e : traceDist (x :: a) (x :: b) = traceDist a b := by
          simp [traceDist]
        rw [e]
        exact ComputationalTrace.EditScript.keep x (ih hab)
      · have e : traceDist (x :: a) (y :: b) = traceDist a b + 1 := by
          simp [traceDist, hxy]
        rw [e]
        exact ComputationalTrace.EditScript.replace x y (ih hab)

end GenLimit.SuccinctTraces.Bridges
