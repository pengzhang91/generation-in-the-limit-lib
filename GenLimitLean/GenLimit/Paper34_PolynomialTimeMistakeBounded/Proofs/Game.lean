import GenLimit.Paper34_PolynomialTimeMistakeBounded.Definitions

/-!
# Paper 34 proofs: the game with numbers (Lemma 12)

Source: Jimenez, Kozachinskiy, Opazo, arXiv:2606.16077v3, p. 8–9.

The paper's coin argument, made exact with the potential
`Λ(B) = Σ_{a ∈ B} (2^a − 1)`: a step raises `Λ` by at most one, so after `j`
steps `Λ ≤ j`, and a number `a` on the board forces `2^a − 1 ≤ Λ`.
-/

namespace GenLimit.PolynomialTimeMistakeBounded.Proofs

open GenLimit.PolynomialTimeMistakeBounded

/-- The potential `Σ_{a ∈ B} (2^a − 1)` of a board. -/
def gamePotential (B : Multiset ℕ) : ℕ :=
  (B.map fun a => 2 ^ a - 1).sum

/-- G1. A number on the board contributes `2^a − 1` to the potential. -/
theorem le_gamePotential_of_mem {B : Multiset ℕ} {a : ℕ} (ha : a ∈ B) :
    2 ^ a - 1 ≤ gamePotential B :=
  Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ ha)

/-- G2. A board of zeros has potential zero. -/
theorem gamePotential_eq_zero_of_forall {B : Multiset ℕ} (h : ∀ a ∈ B, a = 0) :
    gamePotential B = 0 := by
  unfold gamePotential
  rw [Multiset.sum_eq_zero]
  intro b hb
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
  simp [h a ha]

/-- G3. One step of the game raises the potential by at most one: the increment
adds `2^m`, and the erased numbers are all at least `m`, so they remove at
least `2^m − 1`. -/
theorem gameStep_potential_le {B B' : Multiset ℕ} {m : ℕ} (h : GameStep B m B') :
    gamePotential B' ≤ gamePotential B + 1 := by
  obtain ⟨hmB, hmin, E, Z, hE0, hEle, hZ, rfl⟩ := h
  have hadd : ∀ P Q : Multiset ℕ, gamePotential (P + Q) = gamePotential P + gamePotential Q := by
    intro P Q
    simp [gamePotential, Multiset.map_add, Multiset.sum_add]
  have hZ0 : gamePotential Z = 0 := gamePotential_eq_zero_of_forall hZ
  have hXE : gamePotential ((m + 1) ::ₘ B.erase m) =
      gamePotential ((m + 1) ::ₘ B.erase m - E) + gamePotential E := by
    rw [← hadd, tsub_add_cancel_of_le hEle]
  have hXv : gamePotential ((m + 1) ::ₘ B.erase m) =
      (2 ^ (m + 1) - 1) + gamePotential (B.erase m) := by
    simp [gamePotential]
  have hBv : gamePotential B = (2 ^ m - 1) + gamePotential (B.erase m) := by
    conv_lhs => rw [← Multiset.cons_erase hmB]
    simp [gamePotential]
  obtain ⟨e, he⟩ := Multiset.exists_mem_of_ne_zero hE0
  have heX : e ∈ (m + 1) ::ₘ B.erase m := Multiset.mem_of_le hEle he
  have hme : m ≤ e := by
    rw [Multiset.mem_cons] at heX
    rcases heX with rfl | h
    · omega
    · exact hmin e (Multiset.mem_of_mem_erase h)
  have hEge : 2 ^ m - 1 ≤ gamePotential E :=
    le_trans (Nat.sub_le_sub_right (Nat.pow_le_pow_right Nat.two_pos hme) 1)
      (le_gamePotential_of_mem he)
  have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  rw [hadd, hZ0]
  omega

/-- G4. Along a play the potential after `j` steps is at most `j`. -/
theorem gamePlay_potential_le {B : ℕ → Multiset ℕ} {pick : ℕ → ℕ} {s : ℕ}
    (h : IsGamePlay B pick s) : ∀ j ≤ s, gamePotential (B j) ≤ j := by
  intro j hj
  induction j with
  | zero => exact (gamePotential_eq_zero_of_forall h.1).le
  | succ j ih =>
      have := gameStep_potential_le (h.2 j (by omega))
      have := ih (by omega)
      omega

end GenLimit.PolynomialTimeMistakeBounded.Proofs
