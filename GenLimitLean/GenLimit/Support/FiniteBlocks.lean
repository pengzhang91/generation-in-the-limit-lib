import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Fin.Basic
import Mathlib.Logic.Equiv.Defs
import Lean.Elab.Tactic.Omega

/-!
# Encoding a sequence of finite nonempty blocks

Concatenating blocks of sizes `size i` gives an equivalence with `ℕ` which
places every member of an earlier block before every member of a later one.
The sizes need not be bounded. This is useful when a fixed ambient ordering
must respect finite fibers of a rank map.
-/

namespace GenLimit.Support.FiniteBlocks

open scoped BigOperators

def offset (size : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, size i

@[simp] theorem offset_zero (size : ℕ → ℕ) : offset size 0 = 0 := by simp [offset]

@[simp] theorem offset_succ (size : ℕ → ℕ) (n : ℕ) :
    offset size (n + 1) = offset size n + size n := by simp [offset, Finset.sum_range_succ]

theorem offset_mono (size : ℕ → ℕ) : Monotone (offset size) := by
  apply monotone_nat_of_le_succ
  intro n
  simp

theorem offset_ge (size : ℕ → ℕ) (hsize : ∀ i, 0 < size i) (n : ℕ) : n ≤ offset size n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [offset_succ]
    have := hsize n
    omega

def encode (size : ℕ → ℕ) (w : Σ i, Fin (size i)) : ℕ := offset size w.1 + w.2.val

theorem encode_ge (size : ℕ → ℕ) (w : Σ i, Fin (size i)) : offset size w.1 ≤ encode size w :=
  Nat.le_add_right _ _

theorem encode_lt (size : ℕ → ℕ) (w : Σ i, Fin (size i)) :
    encode size w < offset size (w.1 + 1) := by
  rw [offset_succ]
  exact Nat.add_lt_add_left w.2.isLt _

theorem encode_lt_of_index_lt (size : ℕ → ℕ) (a b : Σ i, Fin (size i)) (hab : a.1 < b.1) :
    encode size a < encode size b :=
  (encode_lt size a).trans_le ((offset_mono size (by omega)).trans (encode_ge size b))

theorem encode_injective (size : ℕ → ℕ) : Function.Injective (encode size) := by
  intro a b hab
  have hi : a.1 = b.1 := by
    rcases lt_trichotomy a.1 b.1 with h | h | h
    · exact False.elim ((encode_lt_of_index_lt size a b h).ne hab)
    · exact h
    · exact False.elim ((encode_lt_of_index_lt size b a h).ne hab.symm)
  rcases a with ⟨i, a⟩
  rcases b with ⟨j, b⟩
  dsimp at hi
  subst j
  congr 1
  apply Fin.ext
  change offset size i + a.val = offset size i + b.val at hab
  omega

theorem exists_interval (size : ℕ → ℕ) (hsize : ∀ i, 0 < size i) (n : ℕ) :
    ∃ i, offset size i ≤ n ∧ n < offset size (i + 1) := by
  have hex : ∃ i, n < offset size (i + 1) :=
    ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (offset_ge size hsize (n + 1))⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  cases heq : Nat.find hex with
  | zero => simp
  | succ i =>
    have hmin := Nat.find_min hex (show i < Nat.find hex by omega)
    exact Nat.le_of_not_gt hmin

theorem encode_surjective (size : ℕ → ℕ) (hsize : ∀ i, 0 < size i) :
    Function.Surjective (encode size) := by
  intro n
  obtain ⟨i, hlo, hhi⟩ := exists_interval size hsize n
  rw [offset_succ] at hhi
  refine ⟨⟨i, ⟨n - offset size i, by omega⟩⟩, ?_⟩
  dsimp [encode]
  omega

/-- Zero-sized blocks are harmless when the cumulative sizes are unbounded. -/
theorem exists_interval_of_unbounded (size : ℕ → ℕ)
    (hunbounded : ∀ n, ∃ i, n < offset size (i + 1)) (n : ℕ) :
    ∃ i, offset size i ≤ n ∧ n < offset size (i + 1) := by
  let hex := hunbounded n
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  cases heq : Nat.find hex with
  | zero => simp
  | succ i =>
    have hmin := Nat.find_min hex (show i < Nat.find hex by omega)
    exact Nat.le_of_not_gt hmin

theorem encode_surjective_of_unbounded (size : ℕ → ℕ)
    (hunbounded : ∀ n, ∃ i, n < offset size (i + 1)) :
    Function.Surjective (encode size) := by
  intro n
  obtain ⟨i, hlo, hhi⟩ := exists_interval_of_unbounded size hunbounded n
  rw [offset_succ] at hhi
  refine ⟨⟨i, ⟨n - offset size i, by omega⟩⟩, ?_⟩
  dsimp [encode]
  omega

theorem offset_ge_sub (size : ℕ → ℕ) (N : ℕ) (hsize : ∀ i, N ≤ i → 0 < size i) (n : ℕ) :
    n - N ≤ offset size n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [offset_succ]
    by_cases hn : N ≤ n
    · have := hsize n hn
      omega
    · omega

theorem unbounded_of_eventually_pos (size : ℕ → ℕ) (N : ℕ)
    (hsize : ∀ i, N ≤ i → 0 < size i) : ∀ n, ∃ i, n < offset size (i + 1) := by
  intro n
  refine ⟨N + n, ?_⟩
  have := offset_ge_sub size N hsize (N + n + 1)
  omega

noncomputable def equivNatOfUnbounded (size : ℕ → ℕ)
    (hunbounded : ∀ n, ∃ i, n < offset size (i + 1)) : (Σ i, Fin (size i)) ≃ ℕ :=
  Equiv.ofBijective (encode size)
    ⟨encode_injective size, encode_surjective_of_unbounded size hunbounded⟩

@[simp] theorem equivNatOfUnbounded_apply (size : ℕ → ℕ)
    (hunbounded : ∀ n, ∃ i, n < offset size (i + 1)) (w : Σ i, Fin (size i)) :
    equivNatOfUnbounded size hunbounded w = encode size w := rfl

/-- The encoding preserves the order between different finite blocks. -/
noncomputable def equivNat (size : ℕ → ℕ) (hsize : ∀ i, 0 < size i) :
    (Σ i, Fin (size i)) ≃ ℕ :=
  Equiv.ofBijective (encode size) ⟨encode_injective size, encode_surjective size hsize⟩

@[simp] theorem equivNat_apply (size : ℕ → ℕ) (hsize : ∀ i, 0 < size i)
    (w : Σ i, Fin (size i)) : equivNat size hsize w = encode size w := rfl

end GenLimit.Support.FiniteBlocks
