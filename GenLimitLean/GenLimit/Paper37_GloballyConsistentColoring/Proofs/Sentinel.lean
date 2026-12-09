import GenLimit.Paper37_GloballyConsistentColoring.Definitions
import Mathlib.Data.Nat.Pairing

/-!
# Paper 37 proofs: Proposition 4.1 (sentinel strings)

The paper enumerates the pairs `(L_i, L_j)` and, for each pair with
`L_i ⊊ L_j`, picks a fresh "special" string `x_n ∈ L_i` of size larger than all
earlier ones, colored red in `L_i` and blue elsewhere. Here pair `n` is
`Nat.unpair n`. Every pair gets a sentinel `x_n ∈ F (unpair n).1`, chosen
strictly increasing in `n`, so sentinels are never reused. The scheme colors
`x` red in `L` iff `x` is the sentinel of a strict pair whose smaller member
is `L`.
-/

namespace GenLimit.GloballyConsistentColoring

/-- The sentinel strings `x₀ < x₁ < ⋯`, with `x_n ∈ F (unpair n).1`. -/
noncomputable def sentinel (F : Generic.LanguageFamily ℕ) (hF : AllInfinite F) : ℕ → ℕ
  | 0 => (hF (Nat.unpair 0).1).nonempty.some
  | n + 1 => Classical.choose ((hF (Nat.unpair (n + 1)).1).exists_gt (sentinel F hF n))

theorem sentinel_mem (F : Generic.LanguageFamily ℕ) (hF : AllInfinite F) (n : ℕ) :
    sentinel F hF n ∈ F (Nat.unpair n).1 := by
  cases n with
  | zero => exact (hF (Nat.unpair 0).1).nonempty.some_mem
  | succ n => exact (Classical.choose_spec ((hF (Nat.unpair (n + 1)).1).exists_gt _)).1

theorem sentinel_strictMono (F : Generic.LanguageFamily ℕ) (hF : AllInfinite F) :
    StrictMono (sentinel F hF) :=
  strictMono_nat_of_lt_succ fun n =>
    (Classical.choose_spec ((hF (Nat.unpair (n + 1)).1).exists_gt (sentinel F hF n))).2

open Classical in
/-- The collection-dependent 2-coloring of Proposition 4.1: `x` is red
(`true`) in `L` iff `x` is the sentinel of a pair `L ⊊ L'` of the collection. -/
noncomputable def sentinelScheme (F : Generic.LanguageFamily ℕ) (hF : AllInfinite F) :
    TerminalScheme Bool :=
  fun L x => decide (∃ n, sentinel F hF n = x ∧ F (Nat.unpair n).1 = L ∧
    F (Nat.unpair n).1 ⊂ F (Nat.unpair n).2)

/-- Proposition 4.1, distinguishable half. -/
theorem sentinelScheme_distinguishable (F : Generic.LanguageFamily ℕ) (hF : AllInfinite F) :
    DistinguishableColoring (Set.range F) (sentinelScheme F hF) := by
  rintro _ ⟨j, rfl⟩ _ ⟨i, rfl⟩ hss
  refine ⟨sentinel F hF (Nat.pair i j), ?_, ?_⟩
  · simpa [Nat.unpair_pair] using sentinel_mem F hF (Nat.pair i j)
  · have hred : sentinelScheme F hF (F i) (sentinel F hF (Nat.pair i j)) = true := by
      simp only [sentinelScheme, decide_eq_true_eq]
      exact ⟨Nat.pair i j, rfl, by simp [Nat.unpair_pair], by simpa [Nat.unpair_pair] using hss⟩
    have hblue : sentinelScheme F hF (F j) (sentinel F hF (Nat.pair i j)) = false := by
      simp only [sentinelScheme, decide_eq_false_iff_not, not_exists, not_and]
      intro m hm hFm _
      have hmn : m = Nat.pair i j := (sentinel_strictMono F hF).injective hm
      subst hmn
      simp only [Nat.unpair_pair] at hFm
      exact hss.ne hFm
    rw [hred, hblue]
    decide

end GenLimit.GloballyConsistentColoring
