import GenLimit.Paper35_SpaceEfficientGeneration.Proofs.Automata

/-!
# P35 proofs: the languages of the `INDEX_n` reduction

Blueprint ids `E1`–`E14`: encodings, blocks, the explicit automaton for
`Base(i, q)` with `2p + ℓ + 4 ≤ 2p + ℓ + 5` states, and the symmetric
difference of two targets (Appendix D).
-/

namespace GenLimit.SpaceEfficientGeneration.Proofs

open GenLimit.SpaceEfficientGeneration
open scoped symmDiff

universe u

variable (κ : ℕ) [NeZero κ]

/-- E1. `enc_k(j)` has `p` digits. -/
theorem enc_length (p j : ℕ) : (enc κ p j).length = p := by
  induction p generalizing j with
  | zero => rfl
  | succ p ih => simp [enc, ih]

/-- E2. Distinct numbers below `κ^p` have distinct encodings. -/
theorem enc_injective {p j j' : ℕ} (hj : j < κ ^ p) (hj' : j' < κ ^ p)
    (h : enc κ p j = enc κ p j') : j = j' := by
  sorry

/-- E3. Every block has exactly `κ^ℓ` strings. -/
theorem blockLanguage_encard (p ℓ j : ℕ) :
    (blockLanguage κ p ℓ j).encard = ((κ ^ ℓ : ℕ) : ℕ∞) := by
  sorry

/-- E4. Blocks are code strings. -/
theorem blockLanguage_subset_codeStrings (p ℓ j : ℕ) :
    blockLanguage κ p ℓ j ⊆ codeStrings κ p ℓ := by
  sorry

/-- E5. Blocks with distinct indices below `κ^p` are disjoint. -/
theorem blockLanguage_disjoint {p ℓ j j' : ℕ} (hj : j < κ ^ p) (hj' : j' < κ ^ p)
    (hne : j ≠ j') : Disjoint (blockLanguage κ p ℓ j) (blockLanguage κ p ℓ j') := by
  sorry

/-- E6. There are finitely many code strings. -/
theorem codeStrings_finite (p ℓ : ℕ) : (codeStrings κ p ℓ).Finite := by
  sorry

/-- E7. Strings starting with `0` are not code strings (`κ ≥ 2`). -/
theorem zeroStrings_disjoint_codeStrings (hκ : 1 < κ) (p ℓ : ℕ) :
    Disjoint (zeroStrings κ) (codeStrings κ p ℓ) := by
  sorry

/-- E8. `map(i, q) < κ n ≤ κ^p`. -/
theorem indexMap_lt_pow {n p i q : ℕ} (hp : 1 ≤ p) (hnp : n ≤ κ ^ (p - 1)) (hi : i < n)
    (hq : q < κ) : indexMap κ i q < κ ^ p := by
  sorry

/-- E9. `map` is injective on `[n] × [κ]`. -/
theorem indexMap_inj {i i' q q' : ℕ} (hq : q < κ) (hq' : q' < κ)
    (h : indexMap κ i q = indexMap κ i' q') : i = i' ∧ q = q' := by
  sorry

/-- E10. The automaton for `{0 ∘ u} ∪ ({1 ∘ v : |v| = p + ℓ} \ {1 ∘ c ∘ u : |u| = ℓ})`
for a code `c` of length `p`: states `start, accept-all, dead` (`Fin 3`),
`p` matching states and `p + ℓ + 1` counting states. -/
def baseDFA (p ℓ : ℕ) (c : List (Fin κ)) : DFA (Fin κ) (Fin 3 ⊕ Fin p ⊕ Fin (p + ℓ + 1)) where
  step q a :=
    match q with
    | Sum.inl z =>
        if z = 0 then
          (if a = 0 then Sum.inl 1
            else if a = 1 then
              (if h : 0 < p then Sum.inr (Sum.inl ⟨0, h⟩) else Sum.inl 2)
            else Sum.inl 2)
        else z |> Sum.inl
    | Sum.inr (Sum.inl j) =>
        if a = c.getD j.val 0 then
          (if h : j.val + 1 < p then Sum.inr (Sum.inl ⟨j.val + 1, h⟩) else Sum.inl 2)
        else Sum.inr (Sum.inr ⟨j.val + 1, by omega⟩)
    | Sum.inr (Sum.inr i) =>
        if h : i.val < p + ℓ then Sum.inr (Sum.inr ⟨i.val + 1, by omega⟩) else Sum.inl 2
  start := Sum.inl 0
  accept := {q | q = Sum.inl 1 ∨ q = Sum.inr (Sum.inr ⟨p + ℓ, by omega⟩)}

/-- E11. The language of `baseDFA` for the code of `map(i, q)` is
`Base(i, q)`. -/
theorem langOf_baseDFA (hκ : 1 < κ) (p ℓ i q : ℕ) :
    langOf (baseDFA κ p ℓ (enc κ p (indexMap κ i q))) = baseLanguage κ p ℓ i q := by
  sorry

/-- E12. p. 12 and Figure 1: `Base(i, q) ∈ C_{2p+ℓ+5, κ}`. -/
theorem baseLanguage_mem_dfaClass (hκ : 1 < κ) (p ℓ i q : ℕ) :
    baseLanguage κ p ℓ i q ∈ dfaClass (Fin κ) (2 * p + ℓ + 5) := by
  sorry

/-- E13. A block is recognized by a DFA with `p + ℓ + 3` states. -/
theorem blockLanguage_mem_dfaClass (hκ : 1 < κ) (p ℓ j : ℕ) :
    blockLanguage κ p ℓ j ∈ dfaClass (Fin κ) (p + ℓ + 3) := by
  sorry

/-- E14. Appendix D: `|Base(i, q) △ Base(i, q')| = 2κ^ℓ` for `q ≠ q'`. -/
theorem baseLanguage_symmDiff_encard (hκ : 1 < κ) {n p ℓ i q q' : ℕ} (hp : 1 ≤ p)
    (hnp : n ≤ κ ^ (p - 1)) (hi : i < n) (hq : q < κ) (hq' : q' < κ) (hne : q ≠ q') :
    (baseLanguage κ p ℓ i q ∆ baseLanguage κ p ℓ i q').encard = ((2 * κ ^ ℓ : ℕ) : ℕ∞) := by
  sorry

end GenLimit.SpaceEfficientGeneration.Proofs
