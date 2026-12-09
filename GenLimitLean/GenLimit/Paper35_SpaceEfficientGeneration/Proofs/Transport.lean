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
  sorry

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
  sorry

theorem learnerComap_hypLang {Mem : Type v} (f : τ → σ) (A : StreamingLearner σ Mem)
    (stream : ℕ → List τ) (t : ℕ) :
    (learnerComap f A).hypLang stream t = List.map f ⁻¹' A.hypLang (List.map f ∘ stream) t := by
  sorry

/-- T3. `C_{s,k}` is carried along an equivalence of alphabets. -/
theorem dfaAtMost_preimage_map (e : τ ≃ σ) {s : ℕ} {L : Set (List τ)} (h : DFAAtMost s L) :
    DFAAtMost s (List.map e.symm ⁻¹' L) := by
  sorry

/-- T4. The hallucination-free objective transfers along an equivalence. -/
theorem generatesWithGap_comap {Mem : Type v} (e : τ ≃ σ) (A : StreamingLearner σ Mem)
    {s Δ : ℕ} (h : A.GeneratesWithGap (dfaClass σ s) Δ) :
    (learnerComap e A).GeneratesWithGap (dfaClass τ s) Δ := by
  sorry

/-- T5. The relaxed objective transfers along an equivalence. -/
theorem generatesWithSymmDiff_comap {Mem : Type v} (e : τ ≃ σ) (A : StreamingLearner σ Mem)
    {s Δ : ℕ} (h : A.GeneratesWithSymmDiff (dfaClass σ s) Δ) :
    (learnerComap e A).GeneratesWithSymmDiff (dfaClass τ s) Δ := by
  sorry

end GenLimit.SpaceEfficientGeneration.Proofs
