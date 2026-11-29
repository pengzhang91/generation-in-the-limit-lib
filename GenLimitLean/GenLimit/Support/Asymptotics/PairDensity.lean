import GenLimit.Support.Asymptotics.PrescribedDensity
import GenLimit.Core.NaturalDensity

/-! # Density bounds from one selected position per pair -/

namespace GenLimit.Support.PairDensity

open Filter GenLimit.KleinbergWei
open PrescribedDensity
open scoped Classical Topology

theorem count_pairs_lower (A : Set ℕ) (hA : ∀ i, 2 * i ∈ A ∨ 2 * i + 1 ∈ A) (n : ℕ) :
    n ≤ Nat.count (· ∈ A) (2 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.count_succ, Nat.count_succ]
    by_cases h0 : 2 * n ∈ A
    · simp only [if_pos h0]
      split_ifs <;> omega
    · have h1 := (hA n).resolve_left h0
      simp only [if_neg h0, if_pos h1]
      omega

theorem count_pairs_upper (A : Set ℕ) (hA : ∀ i, 2 * i ∉ A) (n : ℕ) :
    Nat.count (· ∈ A) (2 * n) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.count_succ, Nat.count_succ,
      if_neg (hA n)]
    split_ifs <;> omega

theorem count_lower_half (A : Set ℕ) (hA : ∀ i, 2 * i ∈ A ∨ 2 * i + 1 ∈ A) (n : ℕ) :
    n ≤ 2 * Nat.count (· ∈ A) n + 1 := by
  have h := count_pairs_lower A hA (n / 2)
  have hm := Nat.count_monotone (· ∈ A) (show 2 * (n / 2) ≤ n by omega)
  omega

theorem count_upper_half (A : Set ℕ) (hA : ∀ i, 2 * i ∉ A) (n : ℕ) :
    2 * Nat.count (· ∈ A) n ≤ n + 2 := by
  have h := count_pairs_upper A hA (n / 2 + 1)
  have hm := Nat.count_monotone (· ∈ A) (show n ≤ 2 * (n / 2 + 1) by omega)
  omega

theorem count_nth (H A : Set ℕ) (hH : H.Infinite) (n : ℕ) :
    Nat.count (fun j => Nat.nth (· ∈ H) j ∈ A) (Nat.count (· ∈ H) n) =
      Nat.count (· ∈ A ∩ H) n := by
  simpa only [OrderedLanguage.prefixCount, OrderedLanguage.increasing,
    Nat.count_eq_card_filter_range] using OrderedLanguage.increasing_prefixCount H hH A n

theorem ratio_nonneg (A : Set ℕ) (n : ℕ) : 0 ≤ ratio A n :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem ratio_le_one (A : Set ℕ) (n : ℕ) : ratio A n ≤ 1 := by
  by_cases hn : n = 0
  · simp [ratio, hn]
  · exact (div_le_one (by exact_mod_cast (show 0 < n by omega))).mpr
      (by exact_mod_cast (Nat.count_le (p := (· ∈ A)) (n := n)))

theorem lower_of_pairs (H A : Set ℕ) (hH : H.Infinite) (θ : ℝ)
    (hθ : Tendsto (ratio H) atTop (nhds θ))
    (hp : ∀ i, Nat.nth (· ∈ H) (2 * i) ∈ A ∨ Nat.nth (· ∈ H) (2 * i + 1) ∈ A) :
    θ / 2 ≤ liminf (ratio A) atTop := by
  have hlim : Tendsto (fun n : ℕ => ratio H n / 2 - 1 / n) atTop (nhds (θ / 2)) := by
    simpa using (hθ.div_const 2).sub tendsto_inverse_atTop_nhds_zero_nat
  have hbound : ∀ᶠ n : ℕ in atTop, ratio H n / 2 - 1 / n ≤ ratio A n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hp' := count_lower_half {j | Nat.nth (· ∈ H) j ∈ A} hp (Nat.count (· ∈ H) n)
    simp only [Set.mem_setOf_eq] at hp'
    rw [count_nth H A hH] at hp'
    have hc := Nat.count_mono_left (show A ∩ H ⊆ A from Set.inter_subset_left) (n := n)
    have hR : (Nat.count (· ∈ H) n : ℝ) ≤ 2 * Nat.count (· ∈ A) n + 1 := by
      exact_mod_cast hp'.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hc) 1)
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    dsimp [ratio]
    apply (le_div_iff₀ hnR).mpr
    field_simp
    nlinarith
  rw [← hlim.liminf_eq]
  exact liminf_le_liminf hbound hlim.isBoundedUnder_ge
    (isCoboundedUnder_ge_of_le atTop (ratio_le_one A))

theorem upper_of_pairs (H R A : Set ℕ) (hH : H.Infinite) (θ : ℝ)
    (hθ : Tendsto (ratio H) atTop (nhds θ))
    (hR : Tendsto (ratio R) atTop (nhds 0))
    (hsub : A ⊆ H ∪ R) (hp : ∀ i, Nat.nth (· ∈ H) (2 * i) ∉ A) :
    limsup (ratio A) atTop ≤ θ / 2 := by
  have hlim : Tendsto (fun n : ℕ => ratio H n / 2 + 1 / n + ratio R n)
      atTop (nhds (θ / 2)) := by
    simpa using ((hθ.div_const 2).add tendsto_inverse_atTop_nhds_zero_nat).add hR
  have hbound : ∀ᶠ n : ℕ in atTop, ratio A n ≤ ratio H n / 2 + 1 / n + ratio R n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hp' := count_upper_half {j | Nat.nth (· ∈ H) j ∈ A} hp (Nat.count (· ∈ H) n)
    simp only [Set.mem_setOf_eq] at hp'
    rw [count_nth H A hH] at hp'
    have hc := count_le_add_of_diff_subset A (A ∩ H) R (by
      intro k hk
      exact (hsub hk.1).resolve_left (fun hh => hk.2 ⟨hk.1, hh⟩)) n
    have hi : @Nat.count (· ∈ A ∩ H) (fun a => Classical.propDecidable (a ∈ A ∩ H)) n =
        Nat.count (· ∈ A ∩ H) n :=
      congrArg (fun d : DecidablePred (· ∈ A ∩ H) => @Nat.count (· ∈ A ∩ H) d n)
        (Subsingleton.elim _ _)
    rw [hi] at hc
    have hcount : 2 * Nat.count (· ∈ A) n ≤ Nat.count (· ∈ H) n + 2 + 2 * Nat.count (· ∈ R) n := by
      calc
        _ ≤ 2 * (Nat.count (· ∈ A ∩ H) n + Nat.count (· ∈ R) n) := Nat.mul_le_mul_left 2 hc
        _ = 2 * Nat.count (· ∈ A ∩ H) n + 2 * Nat.count (· ∈ R) n := Nat.mul_add _ _ _
        _ ≤ _ := Nat.add_le_add_right hp' _
    have hcR : (2 : ℝ) * Nat.count (· ∈ A) n ≤ Nat.count (· ∈ H) n + 2 + 2 * Nat.count (· ∈ R) n := by exact_mod_cast hcount
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    dsimp [ratio]
    apply (div_le_iff₀ hnR).mpr
    field_simp
    nlinarith
  exact (limsup_le_limsup hbound (isCoboundedUnder_le_of_le atTop (ratio_nonneg A))
    hlim.isBoundedUnder_le).trans_eq hlim.limsup_eq

end GenLimit.Support.PairDensity
