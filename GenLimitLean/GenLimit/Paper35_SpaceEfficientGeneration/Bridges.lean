import GenLimit.Paper35_SpaceEfficientGeneration.Results.Overview
import GenLimit.Paper16_ComplexityBarriers.FiniteAutomata
import GenLimit.Paper16_ComplexityBarriers.BlockDFA
import GenLimit.Paper04_ExploringFacetsOfLanguageGeneration.RegularRayEncoding
import GenLimit.Paper05_HallucinationsBreadthAndStability.Uniqueness
import GenLimit.Bridges.Paper04ToPaper05
import GenLimit.Core.Text

/-!
# Space-efficient generation: bridges

* Mathlib: `DFAAtMost` and `Language.IsRegular`; a streaming learner is a
  Mathlib `DFA` over `Option σ` (`none` is the delimiter).
* P16 (`ComplexityBarriers`): the binary `DFAAtMost` is ours; a DFA bound
  gives P16's NFA bound; P16's pumping bound gives the length bound for finite
  DFA languages used on pp. 9–10.
* P31 (`BoundedMemory`): `≺₂` refines P31's strict almost-containment;
  `AlmostEquivalent` is a finite symmetric difference; the streaming traversal
  runs P31's last-guess learner; P31's Theorem 5.2 applies to `≺₂`-sorted
  lists.
* P04/P05: the regular rays of P04 have no approximate-breadth generator
  (P05, Theorem 3.8), so no learner, whatever its memory, generates all
  regular languages with a finite gap (the remark on p. 4 citing Kalavasis,
  Mehrotra and Velegkas, Theorem 3.10).
-/

namespace GenLimit.SpaceEfficientGeneration.Bridges

open GenLimit.SpaceEfficientGeneration GenLimit.SpaceEfficientGeneration.Results
open scoped symmDiff

universe u v

variable {σ : Type u}

/-! ## Mathlib -/

/-- A language in `C_{s,k}` is regular in Mathlib's sense. -/
theorem dfaAtMost_isRegular {s : ℕ} {L : Set (List σ)} (h : DFAAtMost s L) :
    Language.IsRegular (T := σ) L := by
  obtain ⟨n, -, M, hM⟩ := h
  exact ⟨Fin n, inferInstance, M, hM⟩

/-- Every regular language lies in some `C_{s,k}`. -/
theorem exists_dfaAtMost_of_isRegular {L : Set (List σ)} (h : Language.IsRegular (T := σ) L) :
    ∃ s, DFAAtMost s L := by
  obtain ⟨Q, hQ, M, hM⟩ := h
  refine ⟨Fintype.card Q, Fintype.card Q, le_rfl, DFA.reindex (Fintype.equivFin Q) M, ?_⟩
  simp only [langOf, DFA.accepts_reindex]
  exact hM

/-- A streaming learner is a DFA over `Option σ`: `some a` is the symbol `a`
and `none` the delimiter. Its accepting set plays no role. -/
def learnerDFA {Mem : Type v} (A : StreamingLearner σ Mem) : DFA (Option σ) Mem where
  step m a :=
    match a with
    | some x => A.readSymbol m x
    | none => A.endOfString m
  start := A.init
  accept := Set.univ

/-- The symbol stream of a list of strings, with a delimiter after each. -/
def encodeStream (xs : List (List σ)) : List (Option σ) :=
  xs.flatMap fun x => x.map some ++ [none]

theorem learnerDFA_evalFrom_map {Mem : Type v} (A : StreamingLearner σ Mem) (m : Mem)
    (x : List σ) : (learnerDFA A).evalFrom m (x.map some) = x.foldl A.readSymbol m := by
  induction x generalizing m with
  | nil => rfl
  | cons a x ih => exact ih (A.readSymbol m a)

/-- The memory after `t` strings is the left fold of `readString` over the
first `t` strings. -/
theorem memoryAt_eq_foldl {Mem : Type v} (A : StreamingLearner σ Mem) (stream : ℕ → List σ)
    (t : ℕ) : A.memoryAt stream t = (textPrefix stream t).foldl A.readString A.init := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [StreamingLearner.memoryAt, ih]
    simp [textPrefix, List.range_succ, List.foldl_append]

/-- The memory after `t` strings is the state of `learnerDFA A` after the
encoded symbol stream. -/
theorem memoryAt_eq_eval {Mem : Type v} (A : StreamingLearner σ Mem) (stream : ℕ → List σ)
    (t : ℕ) :
    A.memoryAt stream t = (learnerDFA A).eval (encodeStream (textPrefix stream t)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [StreamingLearner.memoryAt, ih]
    simp only [textPrefix, List.range_succ, List.map_append, List.map_cons, List.map_nil,
      encodeStream, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    simp only [DFA.eval, DFA.evalFrom_of_append, learnerDFA_evalFrom_map,
      StreamingLearner.readString, DFA.evalFrom_singleton]
    rfl

/-! ## P16 -/

/-- Over `Bool`, `DFAAtMost` is P16's `Blocks.DFAAtMost`. -/
theorem dfaAtMost_bool_iff (s : ℕ) (L : Set (List Bool)) :
    DFAAtMost s L ↔ ComplexityBarriers.Blocks.DFAAtMost s L :=
  Iff.rfl

/-- A DFA bound gives P16's NFA bound with the same number of states. -/
theorem nfaAtMost_of_dfaAtMost {s : ℕ} {L : Set (List σ)} (h : DFAAtMost s L) :
    ComplexityBarriers.Automata.NFAAtMost s L := by
  obtain ⟨n, hn, M, hM⟩ := h
  exact ⟨n, hn, M.toNFA, by rw [DFA.toNFA_correct]; exact hM⟩

/-- pp. 9–10: a finite DFA language has only strings shorter than the number of
states (P16's `short_of_finite`, applied to `M.toNFA`). -/
theorem dfa_finite_language_short {Q : Type v} [Fintype Q] (M : DFA σ Q)
    (hfin : (langOf M).Finite) (x : List σ) (hx : x ∈ langOf M) :
    x.length < Fintype.card Q := by
  refine ComplexityBarriers.Automata.short_of_finite M.toNFA ?_ x ?_
  · rw [DFA.toNFA_correct]
    exact hfin
  · rw [DFA.toNFA_correct]
    exact hx

/-! ## P31 -/

section P31

open GenLimit.BoundedMemory

variable {α : Type u} {N : ℕ}

/-- P31's strict almost-containment (`A \ B` finite, `B \ A` infinite) implies
`A ≺₂ B`. -/
theorem prec2_of_strictAlmostContained {A B : Set α} (h : StrictAlmostContained A B) :
    Prec2 A B := by
  refine ⟨h.1, ?_⟩
  rw [Set.encard_eq_top_iff.mpr h.2]
  exact h.1.encard_lt_top

/-- A `≺₂`-sorted list is sorted for P31's strict almost-containment. -/
theorem strictAlmostContained_lt_of_prec2_sorted {langs : Fin (N + 1) → Set α}
    (h : IsTopologicallySorted Prec2 langs) {i j : Fin (N + 1)}
    (hij : StrictAlmostContained (langs i) (langs j)) : i < j :=
  h i j (prec2_of_strictAlmostContained hij)

/-- P31's almost-equivalence is a finite symmetric difference (hyper-equivalence,
Appendix B). -/
theorem almostEquivalent_iff_symmDiff_finite {A B : Set α} :
    AlmostEquivalent A B ↔ (A ∆ B).Finite := by
  simp [AlmostEquivalent, AlmostContained, Set.symmDiff_def, Set.finite_union]

/-- P31's Theorem 5.2 (ordered form) applies to `≺₂`-sorted lists. -/
theorem incrementallyApproximatelyIdentifiable_of_prec2_sorted
    (langs : Fin (N + 1) → Set α) (h : IsTopologicallySorted Prec2 langs) :
    IncrementallyApproximatelyIdentifiable langs :=
  theorem_5_2_ordered langs (strictAlmostContained_lt_of_prec2_sorted h)

/-- The streaming traversal of Section 3.2 runs P31's last-guess learner: after
`t` strings its memory is the index of P31's run and the start state of that
automaton. -/
theorem traversalLearner_memoryAt {σ : Type u} (dfas out : Fin (N + 1) → FinDFA σ)
    (stream : ℕ → List σ) (t : ℕ) :
    (traversalLearner dfas out).memoryAt stream t =
      ⟨incrementalRun (orderedIncrementalLearner fun i => (dfas i).lang) 0 stream t,
        (dfas (incrementalRun (orderedIncrementalLearner fun i => (dfas i).lang) 0
          stream t)).dfa.start⟩ := by
  have hfold : ∀ (i : Fin (N + 1)) (q : Fin (dfas i).size) (x : List σ),
      x.foldl (traversalLearner dfas out).readSymbol ⟨i, q⟩ = ⟨i, (dfas i).dfa.evalFrom q x⟩ := by
    intro i q x
    induction x generalizing q with
    | nil => rfl
    | cons a x ih => exact ih _
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [StreamingLearner.memoryAt, ih]
    simp only [StreamingLearner.readString, hfold]
    rfl

end P31

/-! ## P04 and P05 -/

section Breadth

/-- P04's regular rays, indexed: `Σ*` and the rays `signedUnaryRay i`. -/
def regularRayFamily : Generic.LanguageFamily (List Bool)
  | 0 => Set.univ
  | i + 1 => CharikarPabbaraju.signedUnaryRay i

theorem regularRayFamily_isRegular (i : ℕ) :
    Language.IsRegular (T := Bool) (regularRayFamily i) := by
  cases i with
  | zero => exact CharikarPabbaraju.signedUnaryRayClass_regular (Or.inl rfl)
  | succ i => exact CharikarPabbaraju.signedUnaryRayClass_regular (Or.inr ⟨i, rfl⟩)

/-- The regular rays have no generator with approximate breadth (finite gap),
even with unbounded memory: P05's Theorem 3.8 and P04's failure of the weak
Angluin condition. -/
theorem regularRayFamily_not_approximateBreadthGeneratable :
    ¬ BreadthCharacterizations.ApproximateBreadthGeneratable regularRayFamily := by
  intro h
  have hne : ∀ i, (regularRayFamily i).Nonempty := by
    intro i
    cases i with
    | zero => exact ⟨[], trivial⟩
    | succ i => exact ⟨[], CharikarPabbaraju.nil_mem_signedUnaryRay i⟩
  rw [BreadthCharacterizations.theorem_3_8_semantic hne,
    Bridge.Paper04ToPaper05.paper05_weakAngluin_iff_paper04_range] at h
  have hrange : Set.range regularRayFamily = CharikarPabbaraju.signedUnaryRayClass := by
    ext K
    constructor
    · rintro ⟨i, rfl⟩
      cases i with
      | zero => exact Or.inl rfl
      | succ i => exact Or.inr ⟨i, rfl⟩
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨i + 1, rfl⟩
  rw [hrange] at h
  exact CharikarPabbaraju.signedUnaryRayClass_not_weakAngluinExistence h

/-- p. 4: no streaming learner, with any memory type, generates every regular
language with a bounded gap. -/
theorem no_learner_bounded_gap_all_regular {Mem : Type v} (A : StreamingLearner Bool Mem)
    (Δ : ℕ) : ¬ A.GeneratesWithGap (Set.range regularRayFamily) Δ := by
  intro h
  apply regularRayFamily_not_approximateBreadthGeneratable
  refine ⟨fun xs => (A.hypothesis (xs.foldl A.readString A.init)).lang, ?_⟩
  intro z stream hP
  obtain ⟨T, hT⟩ := h _ ⟨z, rfl⟩ stream hP
  refine ⟨T, fun t ht => ?_⟩
  obtain ⟨hsub, hgap⟩ := hT t ht
  have hmem : A.hypLang stream t =
      BreadthCharacterizations.supportAt
        (fun xs => (A.hypothesis (xs.foldl A.readString A.init)).lang) stream t := by
    simp [StreamingLearner.hypLang, StreamingLearner.hypothesisAt, memoryAt_eq_foldl,
      BreadthCharacterizations.supportAt]
  unfold BreadthCharacterizations.ApproximateBreadthCorrectAt
  rw [← hmem]
  exact ⟨hsub, Set.finite_of_encard_le_coe hgap⟩

end Breadth

end GenLimit.SpaceEfficientGeneration.Bridges
