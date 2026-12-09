import GenLimit.Paper45_PrivateUniformGeneration.Proofs.Closure
import GenLimit.Paper45_PrivateUniformGeneration.Proofs.PrivacyTools

/-!
# Excluding the input examples (Theorem 5.17)

Wang and Ye (arXiv:2611.00797v1), Section 5.5, p. 20. Fix an injection
`e : X → ℕ`. For an infinite `K`, list its elements in the order of `e` as
`k₀, k₁, …`; the `j`-th residue class mod `b` is `{k_{j + r b} : r ≥ 0}`.
The kernel picks `j` uniformly from `[b]` and outputs that residue class
minus `Ŝ`. Between neighbouring inputs the outputs differ only for the at
most two classes that contain a point of `Ŝ Δ Ŝ'`, so each event moves by at
most `2/b`; with `b ≥ 2e^ε/η` the composite is `(ε, δ + η)`-private.
-/

namespace GenLimit.PrivateUniformGeneration

open MeasureTheory ProbabilityTheory GenLimit.Generic
open scoped ENNReal

universe u

variable {X : Type u}

open Classical in
/-- The position of `x` in `K` for the order given by `e`: the number of
elements of `K` with a smaller code. -/
noncomputable def rankIn (e : X → ℕ) (K : Set X) (x : X) : ℕ :=
  Nat.count (fun m => ∃ y ∈ K, e y = m) (e x)

/-- The `j`-th residue class of `K` mod `b`, `{k_{j + r b} : r ≥ 0}`. -/
def residueSet (e : X → ℕ) (K : Set X) (b j : ℕ) : Set X :=
  {x | x ∈ K ∧ rankIn e K x % b = j}

/-- EX1. -/
theorem residueSet_subset (e : X → ℕ) (K : Set X) (b j : ℕ) : residueSet e K b j ⊆ K :=
  fun _ hx => hx.1

/-- EX2. Every residue class of an infinite set is infinite. -/
theorem residueSet_infinite {e : X → ℕ} (he : Function.Injective e) {K : Set X}
    (hK : K.Infinite) {b j : ℕ} (hj : j < b) : (residueSet e K b j).Infinite := by
  sorry

/-- EX3. A point lies in at most one residue class. -/
theorem eq_of_mem_residueSet {e : X → ℕ} {K : Set X} {b j j' : ℕ} {x : X}
    (h : x ∈ residueSet e K b j) (h' : x ∈ residueSet e K b j') : j = j' :=
  h.2.symm.trans h'.2

/-- EX4. Each residue class depends measurably on `K` (membership of `x`
depends only on the finitely many points with code at most `e x`). -/
theorem measurable_residueSet [Countable X] {e : X → ℕ} (he : Function.Injective e) (b j : ℕ) :
    Measurable fun K : Set X => residueSet e K b j := by
  sorry

/-- EX5. The input-exclusion kernel: `j` uniform in `[b]`, output the `j`-th
residue class of `K` minus `Ŝ`. -/
noncomputable def exclusionKernel [Countable X] {e : X → ℕ} (he : Function.Injective e) (b : ℕ)
    {n : ℕ} (S : Fin n → X) : Kernel (Set X) (Set X) where
  toFun K := ∑ j : Fin b, (b : ℝ≥0∞)⁻¹ • Measure.dirac (residueSet e K b j \ Set.range S)
  measurable' := by
    sorry

/-- EX6. For `b ≥ 1` the exclusion kernel is a Markov kernel. -/
theorem isMarkovKernel_exclusionKernel [Countable X] {e : X → ℕ} (he : Function.Injective e)
    {b : ℕ} (hb : 1 ≤ b) {n : ℕ} (S : Fin n → X) :
    IsMarkovKernel (exclusionKernel he b S) := by
  sorry

/-- EX7. Between neighbouring inputs every event moves by at most `2/b`. -/
theorem exclusionKernel_le [Countable X] {e : X → ℕ} (he : Function.Injective e) {b : ℕ}
    (hb : 1 ≤ b) {n : ℕ} {S S' : Fin n → X} (hSS : Privacy.Neighbors S S') (K : Set X)
    {E : Set (Set X)} (hE : MeasurableSet E) :
    exclusionKernel he b S K E ≤ exclusionKernel he b S' K E + 2 / (b : ℝ≥0∞) := by
  sorry

/-- EX8. On an infinite `K` the kernel outputs an infinite subset of `K ∖ Ŝ`. -/
theorem exclusionKernel_good [Countable X] {e : X → ℕ} (he : Function.Injective e) {b : ℕ}
    (hb : 1 ≤ b) {n : ℕ} (S : Fin n → X) {K : Set X} (hK : K.Infinite) :
    exclusionKernel he b S K {Z | Z.Infinite ∧ Z ⊆ K \ Set.range S} = 1 := by
  sorry

/-- EX9 (Theorem 5.17). -/
theorem exclusion_exists [Countable X] {n : ℕ} {ε δ : ℝ} (A : SetMechanism X n)
    (hδ : 0 ≤ δ) (hp : IsPrivate ε δ A) (hinf : ∀ S, A.law S {Z | Z.Infinite} = 1)
    {η : ℝ} (hη : 0 < η) :
    ∃ (κ : (Fin n → X) → ProbabilityTheory.Kernel (Set X) (Set X)) (B : SetMechanism X n),
      (∀ S, ProbabilityTheory.IsMarkovKernel (κ S)) ∧
      (∀ S, B.law S = (A.law S).bind (κ S)) ∧
      (∀ S (K : Set X), K.Infinite → κ S K {Z | Z.Infinite ∧ Z ⊆ K \ Set.range S} = 1) ∧
      IsPrivate ε (δ + η) B := by
  sorry

end GenLimit.PrivateUniformGeneration
