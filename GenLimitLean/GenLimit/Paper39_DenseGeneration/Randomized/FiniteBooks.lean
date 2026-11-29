import GenLimit.Paper39_DenseGeneration.Randomized.HistoryLaw

/-! # Finite partitions by pre-creation books

A finite time horizon has a finite tree of reachable histories whenever
each fixed book has finitely many possible next moves. The widths need
only be finite after the book is specified.
-/

namespace GenLimit.DenseGeneration.Randomized

open Blocks MeasureTheory
open scoped Classical

variable {O : OracleFamily} {Ω : Type*}

theorem finite_books (rules : Ω → Rule O) (a : ℕ → ℕ)
    (hstep : ∀ t (old : Book) d, (Set.range (fun ω => move (rules ω) a t old d)).Finite) (t : ℕ) :
    (Set.range (fun ω => run (rules ω) a t)).Finite := by
  induction t with
  | zero =>
    apply (Set.finite_singleton (⟨PatientMachine.initialState,[],∅⟩ : Book)).subset
    rintro _ ⟨ω,rfl⟩
    rfl
  | succ t ih =>
    let d (b : Book) := PatientMachine.decide O.language a t b.scopeState
    let next (b : Book) := (commit b (d b)) '' Set.range (fun ω => move (rules ω) a t b (d b))
    have hf := ih.biUnion (t := next) (fun b _ => (hstep t b (d b)).image _)
    apply hf.subset
    rintro _ ⟨ω,rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨run (rules ω) a t,⟨ω,rfl⟩,_,⟨ω,rfl⟩,rfl⟩

theorem single_finite_books (O : OracleFamily) (width : Language → Finset ℕ → ℕ)
    (hw : ∀ F b, 0 < width F b) (a : ℕ → ℕ) (t : ℕ) :
    (Set.range (fun ω => run (singleSampledRule O width hw ω) a t)).Finite := by
  apply finite_books
  intro t old d
  let b := sample a (t+1) ∪ old.used ∪ reserved old.blocks
  let r := old.blocks.length
  let m := width (O.language d.focus) b
  let rep (p : PriorityLaw.Draw m) : SingleSeed :=
    fun _ n => if he : n = m then he.symm ▸ p else default
  let val (p : PriorityLaw.Draw m) := move (singleSampledRule O width hw (rep p)) a t old d
  apply (Set.finite_range val).subset
  rintro _ ⟨ω,rfl⟩
  refine ⟨ω r m,?_⟩
  simp only [val,move]
  cases reply old.blocks (a t) (sample a (t+1) ∪ old.used) <;> simp [singleSampledRule,singleRule,rep,r,b,m]

theorem single_locality (O : OracleFamily) (width : Language → Finset ℕ → ℕ)
    (hw : ∀ F b, 0 < width F b) (ω ω' : SingleSeed) (r f : ℕ) (b : Finset ℕ) (h : ω r = ω' r) :
    singleSampledRule O width hw ω r f b = singleSampledRule O width hw ω' r f b := by
  simp [singleSampledRule,singleRule,h]

end GenLimit.DenseGeneration.Randomized
