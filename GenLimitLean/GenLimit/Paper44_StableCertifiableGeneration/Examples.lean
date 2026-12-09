import Mathlib.Data.Set.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Group.Nat

/-!
# Concrete collections named in the paper's proofs

These are the witnesses that the appendix proofs use for the existential
statements of Theorems 3.6, 5.7, 5.8, 5.10 and Propositions B.2, C.1.
The co-singleton class `{X} ∪ {X ∖ {w}}` over `ℕ` is the library's
`CharikarPabbaraju.coSingletonNatClass` and is not redefined here.

Where the paper indexes by `N = {1, 2, …}` and the index is only a label,
Lean indexes by `ℕ` (shift `k ↦ k − 1`). Where the numbers themselves are
the elements of the languages (the dyadic class and Proposition C.1), Lean
keeps the paper's numbers and the extra point `0 ∈ ℕ` lies in no language.
-/

namespace GenLimit.StableCertifiableGeneration.Examples

/-- Proof of Theorem 3.6 (p. 16): `A_i = {2^i (2k − 1) − 1 : k ∈ N}`. -/
def dyadicOddPart (i : ℕ) : Set ℕ :=
  {m | ∃ k : ℕ, 1 ≤ k ∧ m = 2 ^ i * (2 * k - 1) - 1}

/-- Proof of Theorem 3.6: `L_i = {2, 4, …, 2i} ∪ A_i`. -/
def dyadicLanguage (i : ℕ) : Set ℕ :=
  {m | ∃ j : ℕ, 1 ≤ j ∧ j ≤ i ∧ m = 2 * j} ∪ dyadicOddPart i

/-- Proof of Theorem 3.6: the collection `{L_i : i ∈ N}` (certifiable, not
uniform). -/
def dyadicClass : Set (Set ℕ) :=
  {L | ∃ i : ℕ, 1 ≤ i ∧ L = dyadicLanguage i}

/-- Proof of Theorem 3.6 (p. 17) and of Theorem 4.7: `{N ∖ {i} : i ∈ N}`,
relabelled to `ℕ` (stable, identifiable, certifiable with queries, not
certifiable). -/
def coSingletonClass : Set (Set ℕ) :=
  {L | ∃ i : ℕ, L = Set.univ \ {i}}

/-- Proposition B.2 (p. 21): on `X = A ⊔ M` with `A = range inl`,
`M = range inr`, the languages `K⋆ = A` and `K_j = (A ∖ {a_j}) ∪ {m_j}`. -/
def markedDeletionClass : Set (Set (ℕ ⊕ ℕ)) :=
  {L | L = Set.range Sum.inl ∨
    ∃ j : ℕ, L = (Set.range Sum.inl \ {Sum.inl j}) ∪ {Sum.inr j}}

/-- Proposition C.1 (p. 22): `L_{i,j} = {2k − 1 : 1 ≤ k < i} ∪ {2, 4, …, 2j}
∪ {2k − 1 : k ≥ j}`. -/
def oddTailLanguage (i j : ℕ) : Set ℕ :=
  {m | ∃ k : ℕ, 1 ≤ k ∧ k < i ∧ m = 2 * k - 1} ∪
    {m | ∃ k : ℕ, 1 ≤ k ∧ k ≤ j ∧ m = 2 * k} ∪
    {m | ∃ k : ℕ, j ≤ k ∧ m = 2 * k - 1}

/-- Proposition C.1: the collection `{L_{i,j} : 1 ≤ i < j}`. -/
def oddTailClass : Set (Set ℕ) :=
  {L | ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ L = oddTailLanguage i j}

/-- Proof of Theorem 5.8 (p. 26): on `X = A ⊔ B` with `A = range inl`,
`B = range inr`, `L_n = {X} ∪ {A ∪ F : F ⊆ B, |F| ≤ n − 1}
∪ {B ∪ F : F ⊆ A, |F| ≤ n − 1}`. -/
def twoBlockClass (n : ℕ) : Set (Set (ℕ ⊕ ℕ)) :=
  {L | L = Set.univ ∨
    (∃ F : Finset ℕ, F.card ≤ n - 1 ∧ L = Set.range Sum.inl ∪ Sum.inr '' ↑F) ∨
    (∃ F : Finset ℕ, F.card ≤ n - 1 ∧ L = Set.range Sum.inr ∪ Sum.inl '' ↑F)}

/-- Proof of Theorem 5.10(ii) (p. 28): `{Σ*} ∪ {Σ* ∖ {w} : |w| < ℓ}` over the
binary alphabet. -/
def punctureShortWordsFamily (ℓ : ℕ) : Set (Set (List Bool)) :=
  {L | L = Set.univ ∨ ∃ w : List Bool, w.length < ℓ ∧ L = Set.univ \ {w}}

end GenLimit.StableCertifiableGeneration.Examples
