import GenLimit.Paper38_HallucinationRates.NonrepeatingGenerator
import GenLimit.Support.FiniteBlocks
import GenLimit.Support.Asymptotics.SparseSquares
import Mathlib.Algebra.Order.Floor.Semiring

/-! # Finite boxes for generation without repetitions

Each box has `2q` words and every target omits exactly `p` of them. The
concrete sizes grow as square roots; logarithmic growth in the source is
unnecessary once the required sublinear bound is proved explicitly.
-/

namespace GenLimit.HallucinationRates

open GenLimit.Generic GenLimit.Support Filter
open scoped Classical Topology

structure BoxBudget where
  halfSize : ℕ → ℕ
  positive : ∀ i, 0 < halfSize i
  errors : ℕ → ℕ
  errors_pos : ∀ i, 0 < errors i
  errors_le : ∀ i, errors i ≤ halfSize i

abbrev BoxWord (Q : BoxBudget) := Σ i, Fin (2 * Q.halfSize i)

def box (Q : BoxBudget) (i : ℕ) : Finset (BoxWord Q) := Finset.univ.image (Sigma.mk i)

@[simp] theorem mem_box (Q : BoxBudget) (i : ℕ) (w : BoxWord Q) : w ∈ box Q i ↔ w.1 = i := by
  rcases w with ⟨j, k⟩
  constructor
  · intro hw
    obtain ⟨l, _, hl⟩ := Finset.mem_image.mp hw
    exact (congrArg Sigma.fst hl).symm
  · intro h
    change j = i at h
    subst j
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩

@[simp] theorem card_box (Q : BoxBudget) (i : ℕ) : (box Q i).card = 2 * Q.halfSize i := by
  rw [box, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    exact eq_of_heq (Sigma.mk.inj hab).2

noncomputable def boxWordEquivNat (Q : BoxBudget) : BoxWord Q ≃ ℕ :=
  FiniteBlocks.equivNat (fun i => 2 * Q.halfSize i) (fun i => Nat.mul_pos (by omega) (Q.positive i))

instance (Q : BoxBudget) : Infinite (BoxWord Q) := Infinite.of_injective
  (fun i => (⟨i, ⟨0, by have := Q.positive i; omega⟩⟩ : BoxWord Q))
  (fun _ _ h => congrArg Sigma.fst h)

def boxClass (Q : BoxBudget) : LanguageClass (BoxWord Q) :=
  {K | ∀ i, ((box Q i).filter (· ∈ K)).card = 2 * Q.halfSize i - Q.errors i}

theorem boxClass_nonempty_box (Q : BoxBudget) {K : Set (BoxWord Q)} (hK : K ∈ boxClass Q) (i : ℕ) :
    ∃ w ∈ K, w.1 = i := by
  have hc : 0 < ((box Q i).filter (· ∈ K)).card := by
    rw [hK i]
    have := Q.positive i
    have := Q.errors_le i
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hc
  obtain ⟨hb, hmem⟩ := Finset.mem_filter.mp hw
  exact ⟨w, hmem, (mem_box Q i w).mp hb⟩

theorem boxClass_infinite (Q : BoxBudget) {K : Set (BoxWord Q)} (hK : K ∈ boxClass Q) : K.Infinite := by
  choose w hw hi using boxClass_nonempty_box Q hK
  apply (Set.infinite_range_of_injective (f := w) ?_).mono
  · rintro _ ⟨i, rfl⟩
    exact hw i
  · intro i j hij
    simpa only [hi] using congrArg Sigma.fst hij

theorem boxClass_wrong_card (Q : BoxBudget) {K : Set (BoxWord Q)} (hK : K ∈ boxClass Q) (i : ℕ) :
    ((box Q i).filter (· ∉ K)).card = Q.errors i := by
  have hs := Finset.filter_card_add_filter_neg_card_eq_card (s := box Q i) (fun w => w ∈ K)
  rw [hK i, card_box] at hs
  have := Q.errors_le i
  omega

def slowBoxSize (i : ℕ) : ℕ := Nat.sqrt i + 1

noncomputable def slowBoxBudget (β : ℝ) (hβ : β ≤ 1) : BoxBudget where
  halfSize := slowBoxSize
  positive := fun _ => by simp [slowBoxSize]
  errors := fun i => max 1 ⌊β * slowBoxSize i⌋₊
  errors_pos := fun _ => lt_of_lt_of_le (by omega : 0 < 1) (le_max_left _ _)
  errors_le := by
    intro i
    apply max_le (by simp [slowBoxSize])
    apply Nat.floor_le_of_le
    have := mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg (slowBoxSize i) : (0 : ℝ) ≤ slowBoxSize i)
    simpa using this

theorem slowBoxBudget_upper (β : ℝ) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (i : ℕ) :
    ((slowBoxBudget β hβ₁).errors i : ℝ) ≤ β * slowBoxSize i + 1 := by
  change ((max 1 ⌊β * slowBoxSize i⌋₊ : ℕ) : ℝ) ≤ _
  rw [Nat.cast_max, Nat.cast_one, max_le_iff]
  have hp := mul_nonneg hβ₀ (Nat.cast_nonneg (slowBoxSize i) : (0 : ℝ) ≤ slowBoxSize i)
  exact ⟨by linarith, by have := Nat.floor_le hp; linarith⟩

theorem slowBoxBudget_lower (β : ℝ) (hβ₁ : β ≤ 1) (i : ℕ) :
    β * slowBoxSize i - 1 ≤ ((slowBoxBudget β hβ₁).errors i : ℝ) := by
  have hf := Nat.sub_one_lt_floor (β * slowBoxSize i)
  have hm : (⌊β * slowBoxSize i⌋₊ : ℝ) ≤ (slowBoxBudget β hβ₁).errors i := by
    exact_mod_cast le_max_right 1 ⌊β * slowBoxSize i⌋₊
  linarith

theorem slowBoxSize_tendsto : Tendsto slowBoxSize atTop atTop := by
  apply tendsto_atTop.2
  intro N
  filter_upwards [eventually_ge_atTop (N * N)] with i hi
  have h := Nat.le_sqrt.mpr hi
  dsimp [slowBoxSize]
  omega

theorem slowBoxSize_mono : Monotone slowBoxSize := fun _ _ h => Nat.add_le_add_right (Nat.sqrt_le_sqrt h) 1

theorem slowBoxSize_sublinear :
    Tendsto (fun n : ℕ => (slowBoxSize (2 * n + 2) : ℝ) / n) atTop (nhds 0) := by
  have hs : ∀ n, slowBoxSize (2 * n + 2) ≤ 2 * Nat.sqrt n + 3 := by
    intro n
    have h := Nat.lt_succ_sqrt n
    have hlt : Nat.sqrt (2 * n + 2) < 2 * Nat.sqrt n + 3 := by
      apply Nat.sqrt_lt.mpr
      nlinarith
    dsimp [slowBoxSize]
    omega
  have hlim : Tendsto (fun n : ℕ => 2 * ((Nat.sqrt n : ℝ) / n) + 3 / n) atTop (nhds 0) := by
    have h := (GenLimit.SparseSquares.natSqrt_div_self_tendsto_zero.const_mul 2).add
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop (a := (3 : ℝ)))
    simpa using h
  apply squeeze_zero (fun n => by positivity) (fun n => ?_) hlim
  have h := div_le_div_of_nonneg_right (by exact_mod_cast hs n :
    (slowBoxSize (2 * n + 2) : ℝ) ≤ 2 * Nat.sqrt n + 3) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  simpa only [add_div, mul_div_assoc] using h

end GenLimit.HallucinationRates
