import GenLimit.Paper45_PrivateUniformGeneration.Definitions

/-!
# Arithmetic of the iterated logarithm

Facts about `logStar` used in Lemma 6.10 and Theorem 6.1 of Wang and Ye
(arXiv:2611.00797v1), pp. 25–26: the unfolding equation, monotonicity,
`log*(2^a) ≤ log* a + 1`, `log* d ≤ log* ⌊(d-1)/4⌋ + 2`, and unboundedness.
-/

namespace GenLimit.PrivateUniformGeneration

/-- `⌈log₂ n⌉ ≤ n - 1`. -/
theorem clog_two_le_pred (n : ℕ) : Nat.clog 2 n ≤ n - 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · apply (Nat.clog_le_iff_le_pow (by norm_num)).2
    have := Nat.lt_two_pow_self (n := n - 1)
    omega

/-- The fuel of `logStarAux` does not matter once it is at least the argument. -/
theorem logStarAux_fuel : ∀ (f g n : ℕ), n ≤ f → n ≤ g → logStarAux f n = logStarAux g n
  | 0, g, n, hf, _ => by
    obtain rfl : n = 0 := by omega
    cases g <;> simp [logStarAux]
  | f + 1, 0, n, _, hg => by
    obtain rfl : n = 0 := by omega
    simp [logStarAux]
  | f + 1, g + 1, n, hf, hg => by
    simp only [logStarAux]
    split_ifs with h1
    · rfl
    · have := clog_two_le_pred n
      rw [logStarAux_fuel f g (Nat.clog 2 n) (by omega) (by omega)]

/-- LS1. The unfolding equation of `log*`. -/
theorem logStar_eq (n : ℕ) :
    logStar n = if n ≤ 1 then 0 else 1 + logStar (Nat.clog 2 n) := by
  rcases n with _ | m
  · simp [logStar, logStarAux]
  · simp only [logStar, logStarAux]
    split_ifs with h
    · rfl
    · have := clog_two_le_pred (m + 1)
      rw [logStarAux_fuel m (Nat.clog 2 (m + 1)) (Nat.clog 2 (m + 1)) (by omega) le_rfl]

/-- LS2. `log*` is monotone. -/
theorem logStar_mono {a b : ℕ} (h : a ≤ b) : logStar a ≤ logStar b := by
  induction b using Nat.strong_induction_on generalizing a with
  | _ b ih =>
    rw [logStar_eq a, logStar_eq b]
    split_ifs with ha hb hb
    · exact le_rfl
    · exact Nat.zero_le _
    · omega
    · have hlt : Nat.clog 2 b < b := by have := clog_two_le_pred b; omega
      have := ih _ hlt (Nat.clog_mono_right 2 h)
      omega

/-- LS3. `log*(2^a) ≤ log* a + 1`. -/
theorem logStar_two_pow {a : ℕ} (ha : 1 ≤ a) : logStar (2 ^ a) = logStar a + 1 := by
  rw [logStar_eq (2 ^ a), Nat.clog_pow 2 a (by norm_num)]
  have : ¬ 2 ^ a ≤ 1 := by
    have := Nat.one_lt_two_pow (n := a) (by omega)
    omega
  rw [if_neg this]
  ring

theorem logStar_two_pow_le (a : ℕ) : logStar (2 ^ a) ≤ logStar a + 1 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [logStar, logStarAux]
  · exact (logStar_two_pow ha).le

/-- LS4. For `d ≥ 9`, `log* d ≤ log* ⌊(d - 1)/4⌋ + 2` (used with `s = ⌊(d-1)/4⌋`
in Lemma 6.10). -/
theorem logStar_le_quarter {d : ℕ} (hd : 9 ≤ d) : logStar d ≤ logStar ((d - 1) / 4) + 2 := by
  set s := (d - 1) / 4 with hs
  have hs2 : 2 ≤ s := by omega
  have key : ∀ t, 2 ≤ t → t + 2 ≤ 2 ^ t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => norm_num
    | succ k _ ih => rw [pow_succ]; omega
  have h2s : s + 2 ≤ 2 ^ s := key s hs2
  have hdle : d ≤ 2 ^ (2 ^ s) := by
    have h1 : 2 ^ (s + 2) ≤ 2 ^ (2 ^ s) := Nat.pow_le_pow_right (by norm_num) h2s
    have h2 : s + 1 < 2 ^ (s + 1) := Nat.lt_two_pow_self
    have h3 : 2 ^ (s + 2) = 2 * 2 ^ (s + 1) := by ring
    omega
  calc logStar d ≤ logStar (2 ^ (2 ^ s)) := logStar_mono hdle
    _ = logStar s + 2 := by
      rw [logStar_two_pow (Nat.one_le_two_pow), logStar_two_pow (by omega)]

/-- LS5. Small arguments. -/
theorem logStar_le_three {d : ℕ} (hd : d ≤ 8) : logStar d ≤ 3 := by
  calc logStar d ≤ logStar (2 ^ (2 ^ 2)) := logStar_mono (by norm_num; omega)
    _ = 3 := by
      have h2 : logStar 2 = 1 := by simp [logStar, logStarAux, Nat.clog_of_two_le]
      rw [logStar_two_pow (by norm_num), logStar_two_pow (by norm_num), h2]

/-- LS6. `log*` is unbounded. -/
theorem exists_lt_logStar (B : ℕ) : ∃ d, B < logStar d := by
  induction B with
  | zero => exact ⟨2, by rw [logStar_eq]; simp⟩
  | succ B ih =>
    obtain ⟨d, hd⟩ := ih
    have hd1 : 1 ≤ d := by
      by_contra h
      have : d = 0 := by omega
      subst this
      simp [logStar, logStarAux] at hd
    exact ⟨2 ^ d, by rw [logStar_two_pow hd1]; omega⟩

end GenLimit.PrivateUniformGeneration
