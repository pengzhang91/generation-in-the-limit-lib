import GenLimit.Paper38_HallucinationRates.Rates
import GenLimit.Support.Fresh
import GenLimit.Support.Asymptotics.SparseSquares

/-!
# An exact adversary for the zero-breadth separation

We use squares as the common sparse core (instead of the paper's powers of
two). Even rounds enumerate its least unseen member. Odd rounds enumerate
the least natural number absent from both players' previous outputs.
The target contains the core, its increasing enumeration grows at most
linearly, and every correct generated string lies in the core.
-/

namespace GenLimit.HallucinationRates

open GenLimit.Generic GenLimit.Support GenLimit.KleinbergWei
open scoped Classical

def squareCore : Set ℕ := {n | SparseSquares.IsSquare n}

theorem squareCore_infinite : squareCore.Infinite := by
  apply (Set.infinite_range_of_injective (f := fun n : ℕ => n * n) ?_).mono
  · rintro _ ⟨n, rfl⟩
    exact ⟨n, rfl⟩
  · intro a b h
    nlinarith

/-- All outputs made in the rounds represented by a finite input history. -/
noncomputable def historyOutputs {α : Type*} (G : FreshGenerator α)
    {t : ℕ} (xs : Fin t → α) : Finset α :=
  Finset.univ.image fun i : Fin t =>
    G.run (i.val + 1) (fun j => xs ⟨j, by omega⟩)

theorem historyOutputs_card_le {α : Type*} (G : FreshGenerator α)
    {t : ℕ} (xs : Fin t → α) : (historyOutputs G xs).card ≤ t := by
  exact (Finset.card_image_le).trans (by simp)

theorem historySample_card_le {α : Type*} {t : ℕ} (xs : Fin t → α) :
    (sequenceSample xs).card ≤ t := by
  exact (Finset.card_image_le).trans (by simp)

theorem prediction_mem_historyOutputs {α : Type*} (G : FreshGenerator α)
    (x : Stream α) {n t : ℕ} (h : n < t) :
    prediction G x n ∈ historyOutputs G (fun i : Fin t => x i) := by
  exact Finset.mem_image.mpr ⟨⟨n, h⟩, Finset.mem_univ _, rfl⟩

theorem leastFresh_nat_le_card (s : Finset ℕ) :
    leastFreshFromInfinite Set.univ Set.infinite_univ s ≤ s.card := by
  obtain ⟨a, ha, has⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := s) (t := Finset.range (s.card + 1)) (by simp)
  exact (leastFreshFromInfinite_le Set.univ Set.infinite_univ s (Set.mem_univ a) has).trans
    (by have := Finset.mem_range.mp ha; omega)

noncomputable def breadthStep (G : FreshGenerator ℕ) (t : ℕ) (xs : Fin t → ℕ) : ℕ :=
  if t % 2 = 0 then
    leastFreshFromInfinite squareCore squareCore_infinite (sequenceSample xs)
  else
    leastFreshFromInfinite Set.univ Set.infinite_univ
      (sequenceSample xs ∪ historyOutputs G xs)

theorem breadthStep_fresh (G : FreshGenerator ℕ) (t : ℕ) (xs : Fin t → ℕ) :
    breadthStep G t xs ∉ sequenceSample xs := by
  unfold breadthStep
  split
  · exact leastFreshFromInfinite_not_mem _ _ _
  · intro h
    exact leastFreshFromInfinite_not_mem _ _ _ (Finset.mem_union_left _ h)

theorem breadthStep_odd_bound (G : FreshGenerator ℕ) (t : ℕ) (xs : Fin t → ℕ)
    (ht : t % 2 ≠ 0) : breadthStep G t xs ≤ 2 * t := by
  classical
  have hc := historySample_card_le xs
  rw [breadthStep, if_neg ht]
  calc
    _ ≤ (sequenceSample xs ∪ historyOutputs G xs).card := leastFresh_nat_le_card _
    _ ≤ (sequenceSample xs).card + (historyOutputs G xs).card := Finset.card_union_le _ _
    _ ≤ t + t := Nat.add_le_add
      hc (historyOutputs_card_le G xs)
    _ = _ := by omega

noncomputable def breadthStream (G : FreshGenerator ℕ) (t : ℕ) : ℕ :=
  breadthStep G t (fun i => breadthStream G i)
termination_by t

theorem breadthStream_fresh (G : FreshGenerator ℕ) (t : ℕ) :
    breadthStream G t ∉ Generic.sample (breadthStream G) t := by
  rw [breadthStream]
  simpa [Generic.sequenceSample_prefix] using
    breadthStep_fresh G t (fun i => breadthStream G i)

theorem breadthStream_injective (G : FreshGenerator ℕ) :
    Function.Injective (breadthStream G) := by
  intro a b h
  rcases lt_trichotomy a b with hab | hab | hab
  · exact False.elim (breadthStream_fresh G b
      (Generic.mem_sample_iff.mpr ⟨a, hab, h⟩))
  · exact hab
  · exact False.elim (breadthStream_fresh G a
      (Generic.mem_sample_iff.mpr ⟨b, hab, h.symm⟩))

theorem breadthStream_odd_le (G : FreshGenerator ℕ) (n : ℕ) :
    breadthStream G (2 * n + 1) ≤ 4 * n + 2 := by
  rw [breadthStream]
  have := breadthStep_odd_bound G (2 * n + 1)
    (fun i => breadthStream G i) (by omega)
  omega

def breadthTarget (G : FreshGenerator ℕ) : Set ℕ := Set.range (breadthStream G)

theorem breadthTarget_infinite (G : FreshGenerator ℕ) : (breadthTarget G).Infinite :=
  Set.infinite_range_of_injective (breadthStream_injective G)

theorem squareCore_subset_breadthTarget (G : FreshGenerator ℕ) :
    squareCore ⊆ breadthTarget G := by
  intro a ha
  by_contra hnot
  have hbound : ∀ n, breadthStream G (2 * n) ≤ a := by
    intro n
    rw [breadthStream, breadthStep, if_pos (by omega)]
    apply leastFreshFromInfinite_le _ _ _ ha
    intro hs
    obtain ⟨i, hi⟩ := Generic.mem_sequenceSample_iff.mp hs
    exact hnot ⟨i, hi⟩
  have hinj : Function.Injective (fun n => breadthStream G (2 * n)) := by
    intro a b h
    have := breadthStream_injective G h
    omega
  exact (Set.infinite_range_of_injective hinj)
    ((Set.finite_Iic a).subset (Set.range_subset_iff.mpr hbound))

/-- Every generated string that belongs to this target is a square. -/
theorem breadthTarget_correct_subset_core (G : FreshGenerator ℕ) :
    outputSet G (breadthStream G) ∩ breadthTarget G ⊆ squareCore := by
  rintro y ⟨⟨n, rfl⟩, m, hm⟩
  by_cases hmn : m < n + 1
  · exact False.elim (prediction_fresh G (breadthStream G) n
      (Generic.mem_sample_iff.mpr ⟨m, hmn, hm⟩))
  by_cases heven : m % 2 = 0
  · rw [← hm, breadthStream, breadthStep, if_pos heven]
    exact leastFreshFromInfinite_mem _ _ _
  · have hpast := prediction_mem_historyOutputs G (breadthStream G) (by omega : n < m)
    have havoid : breadthStream G m ∉
        sequenceSample (fun i : Fin m => breadthStream G i) ∪
          historyOutputs G (fun i : Fin m => breadthStream G i) := by
      rw [breadthStream, breadthStep, if_neg heven]
      exact leastFreshFromInfinite_not_mem _ _ _
    exact False.elim (havoid (Finset.mem_union_right _ (hm ▸ hpast)))

/-- Enough small odd-round inputs force a linear bound on target ranks. -/
theorem breadthTarget_nth_le (G : FreshGenerator ℕ) (n : ℕ) :
    Nat.nth (· ∈ breadthTarget G) n ≤ 4 * n + 2 := by
  have hc : n < Nat.count (· ∈ breadthTarget G) (4 * n + 3) := by
    rw [Nat.count_eq_card_filter_range]
    have hcard : (Finset.range (n + 1)).card ≤
        ((Finset.range (4 * n + 3)).filter (· ∈ breadthTarget G)).card := by
      apply Finset.card_le_card_of_injOn (fun i => breadthStream G (2 * i + 1))
      · intro i hi
        change breadthStream G (2 * i + 1) ∈
          (Finset.range (4 * n + 3)).filter (· ∈ breadthTarget G)
        simp only [Finset.mem_filter, Finset.mem_range]
        have hi' := Finset.mem_range.mp hi
        exact ⟨by have := breadthStream_odd_le G i; omega, ⟨2 * i + 1, rfl⟩⟩
      · intro a _ b _ hab
        have := breadthStream_injective G hab
        omega
    simpa using hcard
  have := Nat.nth_lt_of_lt_count hc
  omega

end GenLimit.HallucinationRates
