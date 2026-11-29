import GenLimit.Paper39_DenseGeneration.Randomized.MeasurablePlay
import GenLimit.Paper39_DenseGeneration.Randomized.BlockMatching

/-! # Conditioning on a discrete pre-creation history

A specified book with r reservations is already determined by the first r
rows of the priority tape. Its event can therefore be used as a weight in
the finite uniform permutation estimates.
-/

namespace GenLimit.DenseGeneration.Randomized

open MeasureTheory Blocks ProbabilityTheory
open scoped Classical BigOperators

private theorem past_rules {O : OracleFamily} (rule rule' : Rule O) (a : ℕ → ℕ) (r : ℕ)
    (agree : ∀ j < r, ∀ f b, rule j f b = rule' j f b) (t : ℕ)
    (h : (run rule a t).blocks.length ≤ r) : run rule a t = run rule' a t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let old := run rule a t
    let d := PatientMachine.decide O.language a t old.scopeState
    let ban := sample a (t+1) ∪ old.used
    have hpre : old.blocks.length ≤ r := by
      change (commit old d (move rule a t old d)).blocks.length ≤ r at h
      cases hm : (move rule a t old d).newBlock <;> simp [commit,hm] at h <;> omega
    have hrun := ih hpre
    change commit old d (move rule a t old d) = commit (run rule' a t) _ _
    rw [← hrun]
    congr 1
    change move rule a t old d = move rule' a t old d
    cases he : reply old.blocks (a t) ban with
    | some x => simp only [move,show sample a (t+1) ∪ old.used = ban from rfl,he]
    | none =>
      have hc : old.blocks.length < r := by
        change (commit old d (move rule a t old d)).blocks.length ≤ r at h
        simp only [commit,move,show sample a (t+1) ∪ old.used = ban from rfl,he,List.length_cons] at h
        omega
      simp only [move,show sample a (t+1) ∪ old.used = ban from rfl,he,agree _ hc]

namespace PriorityLaw

variable {ι : Type*} (size : ι → ℕ)

/-- Extend a finite observed tape by arbitrary deterministic default draws. -/
def extend (r : ℕ) (p : (i : Finset.range r) → Row size) : Seed size :=
  fun i => if hi : i ∈ Finset.range r then p ⟨i,hi⟩ else default

theorem measurable_extend (r : ℕ) : Measurable (extend size r) := by
  apply measurable_pi_iff.mpr
  intro i
  by_cases h : i ∈ Finset.range r
  · simpa only [extend,dif_pos h] using (measurable_pi_apply (⟨i,h⟩ : Finset.range r))
  · simpa only [extend,dif_neg h] using (measurable_const : Measurable (fun _ : (i : Finset.range r) → Row size => (default : Row size)))

theorem past_measurable (r : ℕ) : Measurable (past size r) :=
  measurable_pi_iff.mpr (fun i => measurable_pi_apply i.val)

theorem mean_on_history (r : ℕ) (j : ι) (H : ((i : Finset.range r) → Row size) → ℝ)
    (hH : Measurable H) (f : Equiv.Perm (Fin (size j)) → ℝ) :
    (∫ ω, H (past size r ω) * f (draw size r j ω).perm ∂law size) =
      (∫ ω, H (past size r ω) ∂law size) * 𝔼 π, f π := by
  let g (x : Draw (size j)) := f x.perm
  have hg : Measurable g := measurable_of_countable g
  have hd := draw_uniform size r j
  have h := (independent_past size r j).integral_fun_comp_mul_comp (past_measurable size r).aemeasurable
    hd.measurable.aemeasurable hH.aestronglyMeasurable hg.aestronglyMeasurable
  have he : (∫ ω, g (draw size r j ω) ∂law size) = ∫ p, g p ∂uniform (size j) := by
    rw [← hd.map_eq]
    exact (integral_map hd.measurable.aemeasurable hg.aestronglyMeasurable).symm
  rw [he] at h
  exact h.trans (congrArg _ (uniform_integral f))

end PriorityLaw

/-- The event of any specified book factors through the rows preceding its
next creation number. This also applies if the current round has a reply. -/
theorem book_on_past {ι : Type*} {size : ι → ℕ} {O : OracleFamily}
    (rules : PriorityLaw.Seed size → Rule O) (h : MeasurableRule rules)
    (locality : ∀ (ω ω' : PriorityLaw.Seed size) j f b, ω j = ω' j → rules ω j f b = rules ω' j f b)
    (a : ℕ → ℕ) (t : ℕ) (book : Book) :
    let r := book.blocks.length
    ∃ H : Set ((i : Finset.range r) → PriorityLaw.Row size), MeasurableSet H ∧
      {ω | run (rules ω) a t = book} = PriorityLaw.past size r ⁻¹' H := by
  intro r
  let ext := PriorityLaw.extend size r
  let H := {p | run (rules (ext p)) a t = book}
  refine ⟨H,((measurable_run rules h a t).comp (PriorityLaw.measurable_extend size r)) (measurableSet_singleton book),?_⟩
  ext ω
  let ω' := ext (PriorityLaw.past size r ω)
  have hag (j : ℕ) (hj : j < r) (f : ℕ) (b : Finset ℕ) : rules ω j f b = rules ω' j f b := by
    apply locality
    simp [ω',ext,PriorityLaw.extend,PriorityLaw.past,Finset.mem_range.mpr hj]
  change run (rules ω) a t = book ↔ run (rules ω') a t = book
  constructor
  · intro he
    exact (past_rules _ _ a r hag t (he ▸ le_rfl)).symm.trans he
  · intro he
    exact (past_rules _ _ a r (fun j hj f b => (hag j hj f b).symm) t (he ▸ le_rfl)).symm.trans he

end GenLimit.DenseGeneration.Randomized
