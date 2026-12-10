import GenLimit.Paper48_BeyondAdversarialGeneration.Definitions
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Fin

/-!
# Beyond adversarial generation: the paper's witness collections

* `allInfinite`: all infinite subsets of `ℕ` (Theorems 3.2 and B.2).
* `hashClass`: prefixes `p_n` and hashed prefixes `p_n#` of an infinite
  binary sequence (Theorem 3.5), coded into `ℕ` by their rank in the paper's
  order, so that the paper's order becomes the natural order of `ℕ`.
* `blockClass k`: the block construction of Theorem 4.1 on the universe of
  finite sets of positive integers; `taggedBlockClass` is its tagged union
  (Theorem 4.2).
* `twoTailClass k`: `{L₀, L₁}` of Theorem 5.1.
* `coSingletonClass`: `{ℕ ∖ {i} : i ≥ 1}` of Theorem 5.2.
* `sumClass k`: the collection `C_k` of Appendix B; `IsCanonicalOn` and the
  named proposition `ErdosRado1950` (Theorem B.8, cited; no proof uses it).

The paper's `ℕ` is `{1, 2, …}`. Witnesses over Lean's `ℕ` keep `0` out of
every language where the paper's definition would otherwise change.
-/

namespace GenLimit.BeyondAdversarialGeneration

/-! ## Theorems 3.2 and B.2 -/

/-- All infinite subsets of `ℕ`. -/
def allInfinite : Generic.LanguageClass ℕ := {L | L.Infinite}

/-! ## Theorem 3.5: prefixes and hashed prefixes -/

/-- A string of Theorem 3.5's universe: a binary word `p` (flag `false`) or
the word `p#` (flag `true`). -/
abbrev HashString := List Bool × Bool

/-- The digit of a bit: `0 ↦ 0`, `1 ↦ 1` (and `#` is the digit `2`). -/
def bitDigit (b : Bool) : ℕ := if b then 1 else 0

/-- The rank of a string in the paper's order (first by length, then by the
first differing symbol with `0 < 1 < #`). The string is read as base-3 digits
(`#` = 2), most significant first, behind a leading digit `1` that records the
length. `Nat.ofDigits` takes the least significant digit first. -/
def hashCode (s : HashString) : ℕ :=
  Nat.ofDigits 3 ((if s.2 then [2] else []) ++ (s.1.map bitDigit).reverse ++ [1])

/-- `p_n`: the first `n` bits of `a`. -/
def bitPrefix (a : ℕ → Bool) (n : ℕ) : List Bool :=
  List.ofFn fun i : Fin n => a i

/-- The language `L_α = {p_n, m_n : n ≥ 0}` with `m_n = p_n#`, as ranks. -/
def hashLanguage (a : ℕ → Bool) : Set ℕ :=
  {m | ∃ n, m = hashCode (bitPrefix a n, false) ∨ m = hashCode (bitPrefix a n, true)}

/-- Theorem 3.5's collection `{L_α}` over all infinite binary sequences. -/
def hashClass : Generic.LanguageClass ℕ := Set.range hashLanguage

/-! ## Theorem 4.1: the block construction -/

/-- The `j`-th smallest element (zero-based) of a finite set of naturals. -/
def kth (A : Finset ℕ) (j : ℕ) : ℕ :=
  (A.sort (· ≤ ·)).getD j 0

/-- Column `j` (zero-based) of block `n` of a stream of sets: the `j`-th
smallest elements of the block's rows `x (n k), …, x (n k + k - 1)`. -/
def blockColumn (k : ℕ) (x : ℕ → Finset ℕ) (n j : ℕ) : Finset ℕ :=
  (Finset.range k).image fun i => kth (x (n * k + i)) j

/-- The paper's column `T_m` for `m ≥ 1` (one-based, numbered consecutively
over the blocks): column `(m - 1) % k` of block `(m - 1) / k`. -/
def column (k : ℕ) (x : ℕ → Finset ℕ) (m : ℕ) : Finset ℕ :=
  blockColumn k x ((m - 1) / k) ((m - 1) % k)

/-- The enumerations allowed in the proof of Theorem 4.1 (zero-based: block
`n` is `x (n k), …, x (n k + k - 1)`, the paper's `I_n`).
* every string is a `k`-set of positive integers;
* the rows of a block are pairwise disjoint;
* for `n ≥ 1` the first row of block `n` is the column `T_n`;
* for `n ≥ 1` the other rows of block `n` use only integers absent from all
  earlier strings. -/
structure IsBlockEnumeration (k : ℕ) (x : ℕ → Finset ℕ) : Prop where
  card : ∀ m, (x m).card = k
  pos : ∀ m, 0 ∉ x m
  rows_disjoint : ∀ n i j, i < k → j < k → i ≠ j → Disjoint (x (n * k + i)) (x (n * k + j))
  first_row : ∀ n, 1 ≤ n → x (n * k) = column k x n
  fresh_rows : ∀ n i, 1 ≤ n → 1 ≤ i → i < k → ∀ m, m < n * k → Disjoint (x (n * k + i)) (x m)

/-- The collection `C_k` of Theorem 4.1: all languages enumerated by an
allowed block enumeration. The universe is `Finset ℕ`; the paper's universe is
the `k`-subsets of the positive integers, and every other finite set is a
string outside every language. -/
def blockClass (k : ℕ) : Generic.LanguageClass (Finset ℕ) :=
  {L | ∃ x, IsBlockEnumeration k x ∧ L = Set.range x}

/-- Theorem 4.2's collection: the tagged union `⋃_{m ≥ 2} {{m} × L : L ∈ C_m}`. -/
def taggedBlockClass : Generic.LanguageClass (ℕ × Finset ℕ) :=
  {L | ∃ m, 2 ≤ m ∧ ∃ L' ∈ blockClass m, L = Prod.mk m '' L'}

/-! ## Theorem 5.1 -/

/-- `L₀ = {1, …, k - 1} ∪ {k, k + 2, k + 4, …}`. -/
def tailEven (k : ℕ) : Set ℕ :=
  {n | 1 ≤ n ∧ n < k} ∪ {n | k ≤ n ∧ Even (n - k)}

/-- `L₁ = {1, …, k - 1} ∪ {k + 1, k + 3, k + 5, …}`. -/
def tailOdd (k : ℕ) : Set ℕ :=
  {n | 1 ≤ n ∧ n < k} ∪ {n | k + 1 ≤ n ∧ Even (n - (k + 1))}

/-- Theorem 5.1's collection `{L₀, L₁}`. -/
def twoTailClass (k : ℕ) : Generic.LanguageClass ℕ := {tailEven k, tailOdd k}

/-! ## Theorem 5.2 -/

/-- `L_i = ℕ ∖ {i}` over the positive integers. -/
def coSingleton (i : ℕ) : Set ℕ := {n | 1 ≤ n ∧ n ≠ i}

/-- Theorem 5.2's collection `{L_i : i ≥ 1}`. -/
def coSingletonClass : Generic.LanguageClass ℕ := {L | ∃ i, 1 ≤ i ∧ L = coSingleton i}

/-! ## Appendix B -/

/-- Appendix B's `C_k`: infinite sets of positive integers containing distinct
`y₁, …, y_{k+1}` with `y₁ + ⋯ + y_k = y_{k+1}`. -/
def sumClass (k : ℕ) : Generic.LanguageClass ℕ :=
  {L | L.Infinite ∧ 0 ∉ L ∧ ∃ y : Fin (k + 1) → ℕ, Function.Injective y ∧ (∀ i, y i ∈ L) ∧
    ∑ i : Fin k, y i.castSucc = y (Fin.last k)}

/-- Theorem B.8's canonical form of a colouring `χ` of the `m`-subsets of
`M ⊆ ℕ`: either `χ` is constant on `[M]^m`, or there is a nonempty set `D` of
positions and a map `Γ`, injective on `[M]^{|D|}`, with
`χ {x₁ < ⋯ < x_m} = Γ {x_i : i ∈ D}`. -/
def IsCanonicalOn (m : ℕ) (χ : Finset ℕ → ℕ) (M : Set ℕ) : Prop :=
  (∃ c, ∀ X : Finset ℕ, X.card = m → ↑X ⊆ M → χ X = c) ∨
  ∃ D : Finset (Fin m), D.Nonempty ∧ ∃ Γ : Finset ℕ → ℕ,
    (∀ Y Z : Finset ℕ, Y.card = D.card → Z.card = D.card → ↑Y ⊆ M → ↑Z ⊆ M →
      Γ Y = Γ Z → Y = Z) ∧
    ∀ X : Finset ℕ, ∀ hX : X.card = m, ↑X ⊆ M →
      χ X = Γ (D.image fun i => X.orderEmbOfFin hX i)

/-- Theorem B.8, the Erdős–Rado canonical Ramsey theorem, as a named
proposition. This is a cited result, not proved here:
P. Erdős and R. Rado, *A combinatorial theorem*, J. London Math. Soc. 25
(1950), 249–255, Theorem I, in the form restated by the paper (p. 30), for
`V ⊆ ℕ` with the natural order (the only case used). Every colouring of the
`m`-subsets of an infinite `V` with arbitrarily many colours is canonical on
some infinite `M ⊆ V`. The paper uses it for Lemma B.6; the Lean proof of
Lemma B.6 (`Proofs.lemma_B_6_core`) does not, so no theorem assumes it. -/
def ErdosRado1950 : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ (V : Set ℕ), V.Infinite → ∀ (χ : Finset ℕ → ℕ),
    ∃ M ⊆ V, M.Infinite ∧ IsCanonicalOn m χ M

end GenLimit.BeyondAdversarialGeneration
