import Mathlib.Data.Nat.Nth
import Lean.Elab.Tactic.Omega

/-! # Infinite schedules indexed by a component's local occurrence count -/

namespace GenLimit.Support

/-- At a finite cutoff, scheduled occurrences inject into the local
schedule below the number of occurrences seen so far. -/
theorem count_occurrence_schedule_le (p q : ℕ → Prop) [DecidablePred p] [DecidablePred q]
    (n : ℕ) :
    Nat.count (fun t => p t ∧ q (Nat.count p t + 1)) n ≤
      Nat.count (fun k => q (k + 1)) (Nat.count p n) := by
  rw [Nat.count_eq_card_filter_range (p := fun t => p t ∧ q (Nat.count p t + 1)) n,
    Nat.count_eq_card_filter_range (p := fun k => q (k + 1)) (Nat.count p n)]
  apply Finset.card_le_card_of_injOn (Nat.count p)
  · intro t ht
    obtain ⟨htn, hpt, hqt⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.count_strict_mono hpt (Finset.mem_range.mp htn)), hqt⟩
  · intro a ha b hb hab
    exact Nat.count_injective (Finset.mem_filter.mp ha).2.1 (Finset.mem_filter.mp hb).2.1 hab

/-- An infinite local schedule fires infinitely often along any infinite
subsequence. Local counts start at one, so a possible scheduled zero is
discarded. No bound on the spacing of the subsequence is assumed. -/
theorem infinite_occurrence_schedule (p q : ℕ → Prop) [DecidablePred p]
    (hp : {n | p n}.Infinite) (hq : {n | q n}.Infinite) :
    {n | p n ∧ q (Nat.count p n + 1)}.Infinite := by
  have hpos := hq.diff (Set.finite_singleton 0)
  have hinj : Set.InjOn (fun k => Nat.nth p (k - 1)) ({k | q k} \ {0}) := by
    intro a ha b hb hab
    have he := Nat.nth_injective hp hab
    have ha0 : a ≠ 0 := by simpa only [Set.mem_singleton_iff] using ha.2
    have hb0 : b ≠ 0 := by simpa only [Set.mem_singleton_iff] using hb.2
    change a - 1 = b - 1 at he
    omega
  apply (hpos.image hinj).mono
  rintro _ ⟨k, hk, rfl⟩
  refine ⟨Nat.nth_mem_of_infinite hp _, ?_⟩
  rw [Nat.count_nth_of_infinite hp]
  have hk0 : k ≠ 0 := by simpa only [Set.mem_singleton_iff] using hk.2
  simpa only [Nat.sub_add_cancel (by omega : 1 ≤ k)] using hk.1

end GenLimit.Support
