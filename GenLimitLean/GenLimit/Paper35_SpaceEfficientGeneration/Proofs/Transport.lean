import GenLimit.Paper35_SpaceEfficientGeneration.Proofs.Automata

/-!
# P35 proofs: changing the alphabet

Blueprint ids `T1`–`T6`. A map `f : τ → σ` of alphabets pulls automata and
streaming learners over `σ` back to `τ`. For an equivalence this preserves
`C_{s,k}` and both generation objectives, so the lower bounds proved over
`Fin k` hold over every alphabet of size `k`.
-/

namespace GenLimit.SpaceEfficientGeneration.Proofs

open GenLimit.SpaceEfficientGeneration
open scoped symmDiff

universe u u' v

variable {σ : Type u} {τ : Type u'}

/-- T1. Pull an automaton back along `f`. -/
def dfaComap {Q : Type v} (f : τ → σ) (M : DFA σ Q) : DFA τ Q where
  step q a := M.step q (f a)
  start := M.start
  accept := M.accept

theorem langOf_dfaComap {Q : Type v} (f : τ → σ) (M : DFA σ Q) :
    langOf (dfaComap f M) = List.map f ⁻¹' langOf M := by
  have h : ∀ q x, (dfaComap f M).evalFrom q x = M.evalFrom q (x.map f) := by
    intro q x
    induction x generalizing q with
    | nil => rfl
    | cons a x ih => exact ih _
  ext x
  change (dfaComap f M).evalFrom M.start x ∈ M.accept ↔ M.evalFrom M.start (x.map f) ∈ M.accept
  rw [h]

/-- T1. Pull a `FinDFA` back along `f`. -/
def finDFAComap (f : τ → σ) (A : FinDFA σ) : FinDFA τ :=
  ⟨A.size, dfaComap f A.dfa⟩

/-- T2. Pull a streaming learner back along `f` (same memory). -/
def learnerComap {Mem : Type v} (f : τ → σ) (A : StreamingLearner σ Mem) :
    StreamingLearner τ Mem where
  init := A.init
  readSymbol m a := A.readSymbol m (f a)
  endOfString := A.endOfString
  hypothesis m := finDFAComap f (A.hypothesis m)

theorem learnerComap_memoryAt {Mem : Type v} (f : τ → σ) (A : StreamingLearner σ Mem)
    (stream : ℕ → List τ) (t : ℕ) :
    (learnerComap f A).memoryAt stream t = A.memoryAt (List.map f ∘ stream) t := by
  have hfold : ∀ (m : Mem) (x : List τ),
      x.foldl (learnerComap f A).readSymbol m = (x.map f).foldl A.readSymbol m := by
    intro m x
    induction x generalizing m with
    | nil => rfl
    | cons a x ih => exact ih _
  induction t with
  | zero => rfl
  | succ t ih =>
    show A.endOfString ((stream t).foldl (learnerComap f A).readSymbol
      ((learnerComap f A).memoryAt stream t)) = A.endOfString (((stream t).map f).foldl
        A.readSymbol (A.memoryAt (List.map f ∘ stream) t))
    rw [ih, hfold]

theorem learnerComap_hypLang {Mem : Type v} (f : τ → σ) (A : StreamingLearner σ Mem)
    (stream : ℕ → List τ) (t : ℕ) :
    (learnerComap f A).hypLang stream t = List.map f ⁻¹' A.hypLang (List.map f ∘ stream) t := by
  show langOf (dfaComap f (A.hypothesis ((learnerComap f A).memoryAt stream t)).dfa) = _
  rw [learnerComap_memoryAt, langOf_dfaComap]
  rfl

/-- T3. `C_{s,k}` is carried along an equivalence of alphabets. -/
theorem dfaAtMost_preimage_map (e : τ ≃ σ) {s : ℕ} {L : Set (List τ)} (h : DFAAtMost s L) :
    DFAAtMost s (List.map e.symm ⁻¹' L) := by
  obtain ⟨n, hn, M, rfl⟩ := h
  exact ⟨n, hn, dfaComap e.symm M, langOf_dfaComap _ _⟩

/-- T4. The hallucination-free objective transfers along an equivalence. -/
theorem generatesWithGap_comap {Mem : Type v} (e : τ ≃ σ) (A : StreamingLearner σ Mem)
    {s Δ : ℕ} (h : A.GeneratesWithGap (dfaClass σ s) Δ) :
    (learnerComap e A).GeneratesWithGap (dfaClass τ s) Δ := by
  intro K' hK' stream' hP'
  set K : Set (List σ) := List.map e.symm ⁻¹' K' with hKdef
  have hK : K ∈ dfaClass σ s := dfaAtMost_preimage_map e hK'
  have hP : Generic.Presents (List.map e ∘ stream') K := by
    unfold Generic.Presents at hP' ⊢
    ext w
    constructor
    · rintro ⟨t, rfl⟩
      show List.map e.symm (List.map e (stream' t)) ∈ K'
      rw [← hP']
      exact ⟨t, by simp [List.map_map]⟩
    · intro hw
      have hw' : List.map e.symm w ∈ Set.range stream' := by rw [hP']; exact hw
      obtain ⟨t, ht⟩ := hw'
      exact ⟨t, by simp [Function.comp, ht, List.map_map]⟩
  obtain ⟨T, hT⟩ := h K hK _ hP
  have hK'eq : K' = List.map e ⁻¹' K := by
    ext w; simp [hKdef, List.map_map]
  have hinj : Function.Injective (List.map e) := List.map_injective_iff.mpr e.injective
  have hrange : ∀ X : Set (List σ), X ⊆ Set.range (List.map e) := by
    intro X y _
    exact ⟨List.map e.symm y, by simp [List.map_map]⟩
  refine ⟨T, fun t ht => ?_⟩
  rw [learnerComap_hypLang]
  obtain ⟨hsub, hgap⟩ := hT t ht
  constructor
  · intro w hw
    rw [hK'eq]
    exact hsub hw
  · rw [hK'eq, ← Set.preimage_diff, Set.encard_preimage_of_injective_subset_range hinj (hrange _)]
    exact hgap

/-- T5. The relaxed objective transfers along an equivalence. -/
theorem generatesWithSymmDiff_comap {Mem : Type v} (e : τ ≃ σ) (A : StreamingLearner σ Mem)
    {s Δ : ℕ} (h : A.GeneratesWithSymmDiff (dfaClass σ s) Δ) :
    (learnerComap e A).GeneratesWithSymmDiff (dfaClass τ s) Δ := by
  intro K' hK' stream' hP'
  set K : Set (List σ) := List.map e.symm ⁻¹' K' with hKdef
  have hK : K ∈ dfaClass σ s := dfaAtMost_preimage_map e hK'
  have hP : Generic.Presents (List.map e ∘ stream') K := by
    unfold Generic.Presents at hP' ⊢
    ext w
    constructor
    · rintro ⟨t, rfl⟩
      show List.map e.symm (List.map e (stream' t)) ∈ K'
      rw [← hP']
      exact ⟨t, by simp [List.map_map]⟩
    · intro hw
      have hw' : List.map e.symm w ∈ Set.range stream' := by rw [hP']; exact hw
      obtain ⟨t, ht⟩ := hw'
      exact ⟨t, by simp [Function.comp, ht, List.map_map]⟩
  obtain ⟨T, hT⟩ := h K hK _ hP
  have hK'eq : K' = List.map e ⁻¹' K := by
    ext w; simp [hKdef, List.map_map]
  have hinj : Function.Injective (List.map e) := List.map_injective_iff.mpr e.injective
  have hrange : ∀ X : Set (List σ), X ⊆ Set.range (List.map e) := by
    intro X y _
    exact ⟨List.map e.symm y, by simp [List.map_map]⟩
  refine ⟨T, fun t ht => ?_⟩
  rw [learnerComap_hypLang]
  rw [hK'eq, ← Set.preimage_symmDiff, Set.encard_preimage_of_injective_subset_range hinj (hrange _)]
  exact hT t ht

end GenLimit.SpaceEfficientGeneration.Proofs
