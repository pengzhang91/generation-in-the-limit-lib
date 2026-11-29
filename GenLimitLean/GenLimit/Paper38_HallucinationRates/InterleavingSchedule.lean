import GenLimit.Support.Asymptotics.SparseSquares

/-! # Cleanup counts for the interleaved adversary

After a binned prediction, square local counts complete a base box and all
other local counts advance the binned input. Among base predictions, even
positive square roots advance the binned input; odd square roots complete a
base box. Thus either infinite output component supplies both kinds of
progress, while all interruptions have square-root counts.
-/

namespace GenLimit.HallucinationRates.InterleavingSchedule

open Filter GenLimit.SparseSquares
open scoped Classical Topology

def BaseCross (n : ℕ) : Prop := ∃ k, (2 * k + 2) * (2 * k + 2) = n
def BaseCleanup (n : ℕ) : Prop := GenLimit.SparseSquares.IsSquare n ∧ ¬BaseCross n

noncomputable def cleanupCount (n : ℕ) : ℕ := Nat.count (fun j => GenLimit.SparseSquares.IsSquare (j + 1)) n
noncomputable def binnedProgress (n : ℕ) : ℕ := Nat.count (fun j => ¬GenLimit.SparseSquares.IsSquare (j + 1)) n

@[simp] theorem cleanupCount_zero : cleanupCount 0 = 0 := rfl
@[simp] theorem binnedProgress_zero : binnedProgress 0 = 0 := rfl

theorem cleanupCount_succ (n : ℕ) :
    cleanupCount (n + 1) = cleanupCount n + if GenLimit.SparseSquares.IsSquare (n + 1) then 1 else 0 :=
  Nat.count_succ _ _

theorem binnedProgress_succ (n : ℕ) :
    binnedProgress (n + 1) = binnedProgress n + if GenLimit.SparseSquares.IsSquare (n + 1) then 0 else 1 := by
  unfold binnedProgress
  rw [Nat.count_succ]
  by_cases h : GenLimit.SparseSquares.IsSquare (n + 1) <;> simp only [h, not_true_eq_false, not_false_eq_true, if_true, if_false]

theorem cleanupCount_add_progress (n : ℕ) : cleanupCount n + binnedProgress n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cleanupCount_succ, binnedProgress_succ]
    split_ifs <;> omega

theorem cleanupCount_bound (n : ℕ) : cleanupCount n ≤ Nat.sqrt (n + 1) := by
  have hs := count_isSquare_le_sqrt_add_one (n + 1)
  have he := Nat.count_succ' GenLimit.SparseSquares.IsSquare n
  rw [if_pos (isSquare_mul_self 0)] at he
  change Nat.count GenLimit.SparseSquares.IsSquare (n + 1) = cleanupCount n + 1 at he
  omega

/-- The finite pools can accommodate the unprocessed final prediction too. -/
theorem binnedProgress_bound (n : ℕ) : n ≤ 2 * binnedProgress n + 2 := by
  have hc := cleanupCount_bound n
  have he := cleanupCount_add_progress n
  have hs := Nat.sqrt_le (n + 1)
  have htwo : 2 * Nat.sqrt (n + 1) ≤ n + 2 := by
    by_cases hr : 2 ≤ Nat.sqrt (n + 1)
    · have hm := Nat.mul_le_mul_right (Nat.sqrt (n + 1)) hr
      omega
    · omega
  omega

theorem binnedProgress_mono : Monotone binnedProgress := Nat.count_monotone _

theorem binnedProgress_tendsto : Tendsto binnedProgress atTop atTop := by
  apply tendsto_atTop.2
  intro N
  filter_upwards [eventually_ge_atTop (2 * N + 2)] with n hn
  have hb := binnedProgress_bound n
  omega

theorem baseCross_square {n : ℕ} (hn : BaseCross n) : GenLimit.SparseSquares.IsSquare n := by
  obtain ⟨k, hk⟩ := hn
  exact ⟨2 * k + 2, hk⟩

theorem baseCross_count_bound (n : ℕ) :
    Nat.count (fun j => BaseCross (j + 1)) n ≤ cleanupCount n :=
  Nat.count_mono_left (p := fun j => BaseCross (j + 1)) (q := fun j => GenLimit.SparseSquares.IsSquare (j + 1))
    (fun _ h => baseCross_square h)

theorem baseCleanup_count_bound (n : ℕ) :
    Nat.count (fun j => BaseCleanup (j + 1)) n ≤ cleanupCount n :=
  Nat.count_mono_left (p := fun j => BaseCleanup (j + 1)) (q := fun j => GenLimit.SparseSquares.IsSquare (j + 1))
    (fun _ h => h.1)

theorem even_square_cross (k : ℕ) : BaseCross ((2 * k + 2) * (2 * k + 2)) := ⟨k, rfl⟩

theorem odd_square_cleanup (k : ℕ) : BaseCleanup ((2 * k + 1) * (2 * k + 1)) := by
  refine ⟨⟨2 * k + 1, rfl⟩, ?_⟩
  rintro ⟨j, hj⟩
  have he : 2 * j + 2 = 2 * k + 1 := by
    have hh := congrArg Nat.sqrt hj
    simpa only [Nat.sqrt_eq] using hh
  omega

theorem baseCross_infinite : {n | BaseCross n}.Infinite := by
  apply (Set.infinite_range_of_injective (f := fun k => (2 * k + 2) * (2 * k + 2)) ?_).mono
  · rintro _ ⟨k, rfl⟩
    exact even_square_cross k
  · intro a b hab
    have hh := congrArg Nat.sqrt hab
    simp only [Nat.sqrt_eq] at hh
    omega

theorem baseCleanup_infinite : {n | BaseCleanup n}.Infinite := by
  apply (Set.infinite_range_of_injective (f := fun k => (2 * k + 1) * (2 * k + 1)) ?_).mono
  · rintro _ ⟨k, rfl⟩
    exact odd_square_cleanup k
  · intro a b hab
    have hh := congrArg Nat.sqrt hab
    simp only [Nat.sqrt_eq] at hh
    omega

theorem positiveSquares_infinite : {n | 0 < n ∧ GenLimit.SparseSquares.IsSquare n}.Infinite := by
  apply baseCross_infinite.mono
  intro n hn
  obtain ⟨k, rfl⟩ := hn
  exact ⟨by positivity, ⟨2 * k + 2, rfl⟩⟩

end GenLimit.HallucinationRates.InterleavingSchedule
