import GenLimit.Core.NaturalDensity
import GenLimit.Support.Asymptotics.PrescribedDensity

/-! # Density zero relative to a target of positive ambient density -/

namespace GenLimit.Support.RelativeDensity

open Filter GenLimit.KleinbergWei PrescribedDensity
open scoped Classical Topology

theorem increasing_upperDensity_eq_limsup (K : Set ℕ) (hK : K.Infinite) (A : Set ℕ) :
    (OrderedLanguage.increasing K hK).upperDensity A =
      limsup (fun n : ℕ => (Nat.count (· ∈ A ∩ K) n : ℝ) / Nat.count (· ∈ K) n) atTop := by
  have hratio : ∀ n,
      (OrderedLanguage.increasing K hK).prefixRatio A (Nat.count (· ∈ K) n) =
        (Nat.count (· ∈ A ∩ K) n : ℝ) / Nat.count (· ∈ K) n := by
    intro n
    by_cases hn : Nat.count (· ∈ K) n = 0
    · simp [hn]
    · simp only [OrderedLanguage.prefixRatio, hn, if_false, OrderedLanguage.increasing_prefixCount]
  calc
    _ = limsup ((OrderedLanguage.increasing K hK).prefixRatio A ∘ Nat.count (· ∈ K)) atTop := by
      rw [limsup_comp, OrderedLanguage.map_count_atTop K hK]
      rfl
    _ = _ := congrArg (fun f : ℕ → ℝ => limsup f atTop) (funext hratio)

theorem upperDensity_zero_of_ambient (K : Set ℕ) (hK : K.Infinite) (A : Set ℕ)
    (c : ℝ) (hc : 0 < c)
    (hKcount : ∀ᶠ n : ℕ in atTop, c * n ≤ (Nat.count (· ∈ K) n : ℝ))
    (hA : Tendsto (ratio (A ∩ K)) atTop (nhds 0)) :
    (OrderedLanguage.increasing K hK).upperDensity A = 0 := by
  rw [increasing_upperDensity_eq_limsup]
  have hb : ∀ᶠ n : ℕ in atTop,
      (Nat.count (· ∈ A ∩ K) n : ℝ) / Nat.count (· ∈ K) n ≤ ratio (A ∩ K) n / c := by
    filter_upwards [hKcount, eventually_gt_atTop 0] with n hn hnpos
    have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
    calc
      _ ≤ (Nat.count (· ∈ A ∩ K) n : ℝ) / (c * n) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hc hnR) hn
      _ = ratio (A ∩ K) n / c := by
        have he : @Nat.count (· ∈ A ∩ K) (fun a => Classical.propDecidable (a ∈ A ∩ K)) n =
            Nat.count (· ∈ A ∩ K) n :=
          congrArg (fun d : DecidablePred (· ∈ A ∩ K) => @Nat.count (· ∈ A ∩ K) d n)
            (Subsingleton.elim _ _)
        unfold ratio
        rw [he]
        ring
  have hz : Tendsto (fun n => ratio (A ∩ K) n / c) atTop (nhds 0) := by simpa using hA.div_const c
  exact (squeeze_zero' (Eventually.of_forall (fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) hb hz).limsup_eq

end GenLimit.Support.RelativeDensity
