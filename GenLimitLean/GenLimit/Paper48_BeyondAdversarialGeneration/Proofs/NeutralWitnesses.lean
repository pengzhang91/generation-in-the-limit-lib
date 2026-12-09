import GenLimit.Paper48_BeyondAdversarialGeneration.Examples
import GenLimit.Paper04_ExploringFacetsOfLanguageGeneration.NonuniformNoRepetition

/-!
# Beyond adversarial generation: the witnesses of Theorems 3.5, 5.1 and 5.2

* Theorem 5.1: on `{L₀, L₁}` the `k`-th example (zero-based `k - 1`) of the
  natural-order enumeration is `k` or `k + 1` and tells the two languages
  apart; before it, both enumerations are `1, …, k - 1`, and `L₀ ∩ L₁` has no
  other point.
* Theorem 5.2: the countable collection `{ℕ₊ ∖ {i}}` is adversarially
  generatable without repetition (P04); on the prefix `1, …, k` the output `z`
  of a `k`-generator must exceed `k + 1`, and then it fails on `ℕ₊ ∖ {z}`.
* Theorem 3.5: in the rank coding, the natural-order enumeration of `L_a` is
  `p₀, p₁, m₀, p₂, m₁, …`; "hash the longest unhashed string seen" is correct
  from time `1`; a generator without repetition is defeated bit by bit.
-/

namespace GenLimit.BeyondAdversarialGeneration.Proofs

open GenLimit.BeyondAdversarialGeneration

universe u

variable {α : Type u}

/-- NW1: P04's theorem in the paper's no-repetition model: an indexed family
of infinite languages over a countably infinite universe is adversarially
generatable in the limit without repetition. -/
theorem adversariallyGeneratable_NR_of_family [Countable α] [Infinite α]
    (F : Generic.LanguageFamily α) (hF : ∀ i, (F i).Infinite) :
    AdversariallyGeneratable .NR (Set.range F) := by
  sorry

/-- NW2: Theorem 5.1's witness (statement of `Results.theorem_5_1_witness`). -/
theorem theorem_5_1_witness_proof (k : ℕ) (hk : 2 ≤ k) :
    Generic.UUS (twoTailClass k) ∧ NeutrallyKGeneratable .NR natOrder k (twoTailClass k) ∧
      ¬ NeutrallyKGeneratable .R natOrder (k - 1) (twoTailClass k) := by
  sorry

/-- NW3: Theorem 5.2's witness (statement of `Results.theorem_5_2_witness`, minus
the neutral part, which follows from the adversarial part). -/
theorem theorem_5_2_witness_proof :
    coSingletonClass.Countable ∧ Generic.UUS coSingletonClass ∧
      AdversariallyGeneratable .NR coSingletonClass ∧
      ∀ k, ¬ NeutrallyKGeneratable .R natOrder k coSingletonClass := by
  sorry

/-- The paper's enumeration `p₀, p₁, m₀, p₂, m₁, …` of `L_a` in rank coding. -/
def hashEnum (a : ℕ → Bool) : ℕ → ℕ
  | 0 => hashCode (bitPrefix a 0, false)
  | n + 1 => if n % 2 = 0 then hashCode (bitPrefix a (n / 2 + 1), false)
      else hashCode (bitPrefix a (n / 2), true)

/-- NW4: the two comparisons of the paper's order that the proof uses:
shorter strings come first, and `p b < p #` for a bit `b` (the first
difference is the last symbol, and `0, 1 < #`). -/
theorem hashCode_lt_hashCode {p q : List Bool} {b c : Bool} :
    (p.length + (if b then 1 else 0) < q.length + (if c then 1 else 0) →
      hashCode (p, b) < hashCode (q, c)) ∧
    ∀ d : Bool, hashCode (p ++ [d], false) < hashCode (p, true) := by
  sorry

/-- NW5: `hashEnum a` is the natural-order enumeration of `L_a`. -/
theorem hashEnum_isOrderedEnumeration (a : ℕ → Bool) :
    IsOrderedEnumeration natOrder (hashEnum a) (hashLanguage a) := by
  sorry

/-- NW6: the upper bound of Theorem 3.5. -/
theorem hashClass_neutrallyKGeneratable_R : NeutrallyKGeneratable .R natOrder 1 hashClass := by
  sorry

/-- NW7: the lower bound of Theorem 3.5. -/
theorem hashClass_not_neutrallyGeneratable_NR : ¬ NeutrallyGeneratable .NR natOrder hashClass := by
  sorry

/-- NW8: Theorem 3.5's witness (statement of `Results.theorem_3_5_witness`). -/
theorem theorem_3_5_witness_proof :
    Generic.UUS hashClass ∧ NeutrallyKGeneratable .R natOrder 1 hashClass ∧
      ¬ NeutrallyGeneratable .NR natOrder hashClass := by
  sorry

end GenLimit.BeyondAdversarialGeneration.Proofs
