import GenLimit.Paper39_DenseGeneration.Randomized.Density
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Algebra.BigOperators.Expect

/-! # Independent uniform priorities at successive creations

Each row supplies a fresh uniform permutation for every possible group.
The group key can include its identity and size. Conditioning on an event
determined by all preceding rows preserves the law of each draw in the new
row, even when those earlier rows contain infinitely many coordinates.
-/

namespace GenLimit.DenseGeneration.Randomized.PriorityLaw

open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators NNReal ENNReal

structure Draw (m : ℕ) where
  perm : Equiv.Perm (Fin m)
  deriving Fintype

instance (m : ℕ) : Inhabited (Draw m) := ⟨⟨Equiv.refl _⟩⟩
instance (m : ℕ) : MeasurableSpace (Draw m) := ⊤
instance (m : ℕ) : MeasurableSingletonClass (Draw m) := ⟨fun _ => trivial⟩

def decode (m : ℕ) : Draw m ≃ Equiv.Perm (Fin m) :=
  ⟨Draw.perm,Draw.mk,fun _ => rfl,fun _ => rfl⟩

noncomputable def uniform (m : ℕ) : Measure (Draw m) := (PMF.uniformOfFintype _).toMeasure

instance (m : ℕ) : IsProbabilityMeasure (uniform m) := inferInstanceAs (IsProbabilityMeasure (PMF.uniformOfFintype _).toMeasure)

variable {ι : Type*} (size : ι → ℕ)

abbrev Row := (j : ι) → Draw (size j)
abbrev Seed := ℕ → Row size

noncomputable def rowLaw : Measure (Row size) := Measure.infinitePi (fun j => uniform (size j))
instance : IsProbabilityMeasure (rowLaw size) := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
noncomputable def law : Measure (Seed size) := Measure.infinitePi (fun _ : ℕ => rowLaw size)
instance : IsProbabilityMeasure (law size) := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))

def past (r : ℕ) (ω : Seed size) (i : Finset.range r) := ω i
def draw (r : ℕ) (j : ι) (ω : Seed size) := ω r j

theorem draw_uniform (r : ℕ) (j : ι) : MeasurePreserving (draw size r j) (law size) (uniform (size j)) :=
  (measurePreserving_eval_infinitePi (fun j => uniform (size j)) j).comp
    (measurePreserving_eval_infinitePi (fun _ : ℕ => rowLaw size) r)

theorem independent_past (r : ℕ) (j : ι) : IndepFun (past size r) (draw size r j) (law size) := by
  have h : iIndepFun (fun r (ω : Seed size) => ω r) (law size) :=
    iIndepFun_infinitePi (μ := fun _ : ℕ => rowLaw size) (X := fun _ => id) (fun _ => measurable_id)
  have hdis : Disjoint (Finset.range r) ({r} : Finset ℕ) := by simp
  have hi := h.indepFun_finset _ _ hdis (fun r => measurable_pi_apply r)
  exact hi.comp measurable_id ((measurable_pi_apply j).comp
    (measurable_pi_apply (⟨r,Finset.mem_singleton_self r⟩ : ({r} : Finset ℕ))))

theorem uniform_integral {m : ℕ} (f : Equiv.Perm (Fin m) → ℝ) :
    ∫ p, f p.perm ∂uniform m = 𝔼 π : Equiv.Perm (Fin m), f π := by
  classical
  have h (p : Draw m) : (uniform m).real {p} = (Fintype.card (Draw m) : ℝ)⁻¹ := by
    rw [Measure.real,uniform,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),PMF.uniformOfFintype_apply]
    simp
  rw [integral_fintype (fun p : Draw m => f p.perm) (Integrable.of_finite)]
  simp only [h,smul_eq_mul,← Finset.mul_sum]
  rw [Fintype.card_congr (decode m)]
  rw [show ∑ p : Draw m, f p.perm = ∑ π, f π from Equiv.sum_comp (decode m) f]
  rw [Fintype.expect_eq_sum_div_card,div_eq_inv_mul]

end GenLimit.DenseGeneration.Randomized.PriorityLaw
