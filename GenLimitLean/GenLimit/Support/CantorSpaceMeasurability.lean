import Mathlib.Data.Nat.Nth
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# Two Borel maps on Cantor space

`Set ℕ` carries Mathlib's product σ-algebra (`ℕ → Prop` with discrete
factors), which is the Borel σ-algebra of Cantor space `2^ℕ`. Two maps on it
are Borel:

* `A ↦ #{a ∈ A | a < m}`, the number of members of `A` below `m`;
* `A ↦ π(A)`, the image under an injective `π : ℕ → ℕ`.
-/

namespace GenLimit.Support.CantorSpace

open Classical in
/-- The number of members of `A` below `m` is a Borel function of `A ∈ 2^ℕ`. -/
theorem measurable_count_mem (m : ℕ) : Measurable fun A : Set ℕ => Nat.count (· ∈ A) m := by
  induction m with
  | zero => simp only [Nat.count_zero]; exact measurable_const
  | succ m ih =>
    simp only [Nat.count_succ]
    have hg : Measurable fun q : ℕ × Prop => q.1 + if q.2 then 1 else 0 := Measurable.of_discrete
    exact hg.comp (ih.prodMk (measurable_set_mem m))

/-- `A ↦ π(A)` is Borel on Cantor space for an injective `π : ℕ → ℕ`. -/
theorem measurable_image_of_injective {π : ℕ → ℕ} (hπ : Function.Injective π) :
    Measurable fun A : Set ℕ => π '' A := by
  refine measurable_set_iff.2 fun n => ?_
  by_cases hn : n ∈ Set.range π
  · obtain ⟨k, rfl⟩ := hn
    have : (fun A : Set ℕ => π k ∈ π '' A) = fun A => k ∈ A := by
      funext A
      exact propext hπ.mem_set_image
    rw [this]
    exact measurable_set_mem k
  · have : (fun A : Set ℕ => n ∈ π '' A) = fun _ => False := by
      funext A
      exact propext ⟨fun ⟨k, _, hk⟩ => hn ⟨k, hk⟩, False.elim⟩
    rw [this]
    exact measurable_const

end GenLimit.Support.CantorSpace
