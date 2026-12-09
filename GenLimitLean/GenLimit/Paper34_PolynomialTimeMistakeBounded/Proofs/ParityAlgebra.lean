import GenLimit.Paper34_PolynomialTimeMistakeBounded.Examples
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Data.ZMod.Basic

/-!
# Paper 34 proofs: parities as affine hyperplanes over `𝔽₂`

Source: Jimenez, Kozachinskiy, Opazo, arXiv:2606.16077v3, Proposition 8 (p. 6).

A word is a vector over `ZMod 2`; a parity language is an affine hyperplane.
The rank used for Proposition 8 is the dimension of the affine span of the seen
words (`parityRank`, the finrank of their `vectorSpan`). It grows when an
unseen word outside the core is listed, and it is at most `n - 1` inside a
parity language. The two inclusions of `commonCore_parityFamily` (odd sums of
seen words, i.e. the affine span) are also here.
-/

namespace GenLimit.PolynomialTimeMistakeBounded.Proofs

open GenLimit.Generic GenLimit.PolynomialTimeMistakeBounded

variable {n : ℕ}

/-- A word as a vector over `ZMod 2`. -/
def toVec (x : Word n) : Fin n → ZMod 2 := fun j => if x j then 1 else 0

/-- The sum over `𝔽₂` of the words of `T`, as a word: bit `j` is the parity of
the number of words of `T` with a 1 at `j`. -/
def oddSumWord (T : Finset (Word n)) : Word n :=
  fun j => decide (Odd (T.filter fun s => s j = true).card)

/-- The dimension of the affine span of the seen words over `𝔽₂`. -/
noncomputable def parityRank (S : Finset (Word n)) : ℕ :=
  Module.finrank (ZMod 2) (vectorSpan (ZMod 2) (toVec '' (S : Set (Word n))))

/-- PA1. The parity `x_{i₁} ⊕ ⋯ ⊕ x_{i_k}` is the sum over `𝔽₂` of the
coordinates in `I`. -/
theorem xorOn_eq_true_iff (I : Finset (Fin n)) (x : Word n) :
    xorOn I x = true ↔ ∑ j ∈ I, toVec x j = 1 := by
  sorry

/-- PA2. The rank grows with the seen words. -/
theorem parityRank_mono {S T : Finset (Word n)} (h : S ⊆ T) : parityRank S ≤ parityRank T :=
  Submodule.finrank_mono (vectorSpan_mono (ZMod 2) (Set.image_mono (Finset.coe_subset.2 h)))

/-- PA3. Listing a word outside the core of the seen words raises the rank: some
parity language contains the seen words and not `y`, its linear part vanishes
on `vectorSpan S` but not on `y - s`, so the span grows strictly. -/
theorem parityRank_lt_insert {S : Finset (Word n)} {y : Word n} (hS : S.Nonempty)
    (hy : y ∉ commonCore (parityFamily n) S) : parityRank S < parityRank (insert y S) := by
  sorry

/-- PA4. Inside a parity language the rank is at most `n - 1`: the span lies in
the kernel of the nonzero functional `v ↦ ∑_{j ∈ I} v j`. -/
theorem parityRank_succ_le {S : Finset (Word n)} {L : Generic.Language (Word n)}
    (hL : L ∈ parityFamily n) (hS : (↑S : Set (Word n)) ⊆ L) : parityRank S + 1 ≤ n := by
  sorry

/-- PA5. A parity language containing the seen words contains every sum of an
odd number of them. -/
theorem oddSumWord_mem {I : Finset (Fin n)} {c : Bool} {S T : Finset (Word n)}
    (hS : (↑S : Set (Word n)) ⊆ parityLanguage I c) (hT : T ⊆ S) (hodd : Odd T.card) :
    oddSumWord T ∈ parityLanguage I c := by
  sorry

/-- PA6. A word that is not a sum of an odd number of seen words is separated
from them by a parity language (linear duality over `𝔽₂`; for no seen words
any parity of the right value works). -/
theorem exists_parity_separating (hn : 1 ≤ n) {S : Finset (Word n)} {y : Word n}
    (hy : ¬ ∃ T ⊆ S, Odd T.card ∧ y = oddSumWord T) :
    ∃ I c, I.Nonempty ∧ (↑S : Set (Word n)) ⊆ parityLanguage I c ∧ y ∉ parityLanguage I c := by
  sorry

/-- PA7. There are no parities of words of length 0. -/
theorem parityFamily_zero : parityFamily 0 = ∅ := by
  ext L
  simp only [parityFamily, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨I, c, hI, -⟩
  obtain ⟨j, -⟩ := hI
  exact j.elim0

end GenLimit.PolynomialTimeMistakeBounded.Proofs
