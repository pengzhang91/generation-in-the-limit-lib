import GenLimit.Paper45_PrivateUniformGeneration.RobustClosure
import GenLimit.Paper45_PrivateUniformGeneration.Proofs.InteriorPointOne
import GenLimit.Paper45_PrivateUniformGeneration.Proofs.Cores
import GenLimit.Paper45_PrivateUniformGeneration.Proofs.Exclusion
import GenLimit.Paper45_PrivateUniformGeneration.Proofs.HellyObstruction
import GenLimit.Paper45_PrivateUniformGeneration.Proofs.BinaryBranching
import GenLimit.Paper45_PrivateUniformGeneration.Examples
import GenLimit.Paper02_LearningTheory.Prediction

/-!
# The barred profiles `Ξ_d` and the order `⪯_d`: recursion facts

Wang and Ye (arXiv:2611.00797v1), Section 5.1, p. 12. The recursion
`Ξ_{d+1} = Ξ_d ∪ (d+1) :: Ξ_d`, the behaviour of the Boolean comparison
`profLEb` under it, and `Ξ_d ⊆ Ξ_{d'}` for `d ≤ d'`. They feed the
`Results.Supporting` statements `Xi_ncard`, `profLE_total_order` and
`fact_5_6`.
-/

namespace GenLimit.PrivateUniformGeneration

open MeasureTheory GenLimit.Generic
open scoped ENNReal

universe u

variable {X : Type u}

theorem Xi_zero : Xi 0 = {[]} := by
  ext σ
  simp only [Xi, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨-, h⟩
    rcases σ with _ | ⟨a, σ⟩
    · rfl
    · have := h a (by simp)
      omega
  · rintro rfl
    simp

theorem Xi_succ (d : ℕ) : Xi (d + 1) = Xi d ∪ (List.cons (d + 1)) '' Xi d := by
  ext σ
  simp only [Xi, Set.mem_setOf_eq, Set.mem_union, Set.mem_image]
  constructor
  · rintro ⟨hp, hb⟩
    by_cases hmem : d + 1 ∈ σ
    · right
      rcases σ with _ | ⟨a, τ⟩
      · simp at hmem
      · rw [List.pairwise_cons] at hp
        have ha : a = d + 1 := by
          rcases List.mem_cons.1 hmem with h | h
          · exact h.symm
          · have h1 := hp.1 _ h
            have h2 := (hb a (by simp)).2
            omega
        subst ha
        refine ⟨τ, ⟨hp.2, fun x hx => ⟨(hb x (by simp [hx])).1, ?_⟩⟩, rfl⟩
        have := hp.1 x hx
        omega
    · left
      refine ⟨hp, fun x hx => ⟨(hb x hx).1, ?_⟩⟩
      have := (hb x hx).2
      have : x ≠ d + 1 := fun h => hmem (h ▸ hx)
      omega
  · rintro (⟨hp, hb⟩ | ⟨τ, ⟨hp, hb⟩, rfl⟩)
    · exact ⟨hp, fun x hx => ⟨(hb x hx).1, by have := (hb x hx).2; omega⟩⟩
    · refine ⟨List.pairwise_cons.2 ⟨fun x hx => ?_, hp⟩, fun x hx => ?_⟩
      · have := (hb x hx).2
        omega
      · rcases List.mem_cons.1 hx with rfl | hx
        · refine ⟨?_, ?_⟩ <;> omega
        · have := hb x hx
          refine ⟨?_, ?_⟩ <;> omega

/-- Members of `Ξ_d` do not start with `d + 1`. -/
theorem head_ne_of_mem_Xi {d : ℕ} {σ : List ℕ} (h : σ ∈ Xi d) : σ.head? ≠ some (d + 1) := by
  intro hh
  rcases σ with _ | ⟨a, σ⟩
  · simp at hh
  · simp only [List.head?_cons, Option.some.injEq] at hh
    have := (h.2 a (by simp)).2
    omega

/-- `⪯_{d+1}` restricted to `Ξ_d` is `⪯_d` (one step). -/
theorem profLEb_succ_of_mem {d : ℕ} {σ τ : List ℕ} (hσ : σ ∈ Xi d) (hτ : τ ∈ Xi d) :
    profLEb (d + 1) σ τ = profLEb d σ τ := by
  simp [profLEb, head_ne_of_mem_Xi hσ, head_ne_of_mem_Xi hτ]

/-- A sequence starting with `d + 1` precedes every member of `Ξ_d`. -/
theorem profLEb_succ_cons_left {d : ℕ} {a τ : List ℕ} (hτ : τ ∈ Xi d) :
    profLEb (d + 1) ((d + 1) :: a) τ = true := by
  simp [profLEb, head_ne_of_mem_Xi hτ]

/-- No member of `Ξ_d` precedes a sequence starting with `d + 1`. -/
theorem profLEb_succ_cons_right {d : ℕ} {σ b : List ℕ} (hσ : σ ∈ Xi d) :
    profLEb (d + 1) σ ((d + 1) :: b) = false := by
  simp [profLEb, head_ne_of_mem_Xi hσ]

/-- Two sequences starting with `d + 1`: the third case of the order. -/
theorem profLEb_succ_cons_cons {d : ℕ} {a b : List ℕ} :
    profLEb (d + 1) ((d + 1) :: a) ((d + 1) :: b) =
      (b.isEmpty || (!a.isEmpty && profLEb d b a)) := by
  simp [profLEb]

/-- `Ξ_d ⊆ Ξ_{d'}` for `d ≤ d'`. -/
theorem Xi_mono {d d' : ℕ} (h : d ≤ d') : Xi d ⊆ Xi d' :=
  fun _ hσ => ⟨hσ.1, fun a ha => ⟨(hσ.2 a ha).1, (hσ.2 a ha).2.trans h⟩⟩

end GenLimit.PrivateUniformGeneration
