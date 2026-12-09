import GenLimit.Paper34_PolynomialTimeMistakeBounded.Definitions
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Logic.Equiv.Defs

/-!
# The families of Boolean functions in the paper

Source: Jimenez, Kozachinskiy, Opazo, arXiv:2606.16077v3, Sections 4–6 and 9.
A Boolean function `f : {0,1}ⁿ → {0,1}` is identified with the language of
words where it takes value 1 (Section 3).

* Conjunctions of literals over distinct variables (Proposition 7) are the
  subcubes given by partial assignments `ρ : Fin n → Option Bool`.
* Parities `x_{i₁} ⊕ ⋯ ⊕ x_{i_k} ⊕ c` with `k ≥ 1` (Proposition 8).
* Symmetric functions: invariant under every permutation of the variables
  (Proposition 9).
* 2-CNFs (Proposition 10): finite sets of clauses `ℓ₁ ∨ ℓ₂`; a clause with
  `ℓ₁ = ℓ₂` is a unit clause.
* Monotone functions with at most `q` maxterms (Theorem 11); monotone
  functions computed by decision trees with at most `s` leaves (Corollary 2).
* Disjunctions of 3 literals and 3-CNFs (Theorem 3, Lemma 13). A triple of
  literals may repeat a literal, so shorter disjunctions are included.
-/

namespace GenLimit.PolynomialTimeMistakeBounded

open GenLimit.Generic

variable {n : ℕ}

/-! ## Literals and conjunctions (Proposition 7, Corollary 24 a) -/

/-- The literal `x_j^b` of Section 4 is `(j, b)`: it is true at `x` iff `x j = b`. -/
abbrev Literal (n : ℕ) := Fin n × Bool

/-- Truth of a literal. -/
def Literal.Holds (l : Literal n) (x : Word n) : Prop := x l.1 = l.2

/-- The conjunction of the literals `x_j^b` with `ρ j = some b`; distinct
indices `i₁ < ⋯ < i_k` become a partial assignment. -/
def subcube (ρ : Fin n → Option Bool) : Generic.Language (Word n) :=
  {x | ∀ j b, ρ j = some b → x j = b}

/-- Proposition 7: the family of conjunctions of literals (`k ≥ 0`). -/
def conjunctionFamily (n : ℕ) : Generic.LanguageClass (Word n) :=
  Set.range (subcube (n := n))

/-- The conjunction of the variables `x_j`, `j ∈ T`. -/
def monotoneConjunction (T : Finset (Fin n)) : Generic.Language (Word n) :=
  {x | ∀ j ∈ T, x j = true}

/-- Corollary 24 a: the family of conjunctions of variables. -/
def monotoneConjunctionFamily (n : ℕ) : Generic.LanguageClass (Word n) :=
  Set.range (monotoneConjunction (n := n))

/-! ## Parities (Proposition 8, Corollary 24 e) -/

/-- The positions of the ones of a word. -/
def ones (x : Word n) : Finset (Fin n) := Finset.univ.filter fun j => x j = true

/-- The number of ones of a word. -/
def weight (x : Word n) : ℕ := (ones x).card

/-- `x_{i₁} ⊕ ⋯ ⊕ x_{i_k}` for `I = {i₁, …, i_k}`. -/
def xorOn (I : Finset (Fin n)) (x : Word n) : Bool := decide (Odd (I ∩ ones x).card)

/-- The language of `x_{i₁} ⊕ ⋯ ⊕ x_{i_k} ⊕ c`: the words where its value is 1,
i.e. where `xorOn I x ≠ c`. -/
def parityLanguage (I : Finset (Fin n)) (c : Bool) : Generic.Language (Word n) :=
  {x | xorOn I x ≠ c}

/-- Proposition 8: the family of parities of at least one variable. -/
def parityFamily (n : ℕ) : Generic.LanguageClass (Word n) :=
  {L | ∃ I c, I.Nonempty ∧ L = parityLanguage I c}

/-! ## Symmetric functions (Proposition 9, Corollary 24 c) -/

/-- Proposition 9: the family of symmetric Boolean functions, i.e. languages
invariant under every permutation of the variables. -/
def symmetricFamily (n : ℕ) : Generic.LanguageClass (Word n) :=
  {L | ∀ (σ : Equiv.Perm (Fin n)) (x : Word n), x ∘ σ ∈ L ↔ x ∈ L}

/-! ## 2-CNFs (Proposition 10, Corollary 24 d) -/

/-- A clause `ℓ₁ ∨ ℓ₂` of a 2-CNF; `ℓ₁ = ℓ₂` gives a unit clause. -/
abbrev Clause2 (n : ℕ) := Literal n × Literal n

/-- Truth of a 2-clause. -/
def Clause2.Holds (c : Clause2 n) (x : Word n) : Prop := c.1.Holds x ∨ c.2.Holds x

/-- The satisfying assignments of the 2-CNF with clause set `φ`. -/
def twoCNFLanguage (φ : Finset (Clause2 n)) : Generic.Language (Word n) :=
  {x | ∀ c ∈ φ, c.Holds x}

/-- Proposition 10: the family of 2-CNFs over `x₁, …, xₙ`. -/
def twoCNFFamily (n : ℕ) : Generic.LanguageClass (Word n) :=
  Set.range (twoCNFLanguage (n := n))

/-! ## 3-literal disjunctions and 3-CNFs (Theorem 3, Lemma 13) -/

/-- A disjunction of three literals `ℓ₁ ∨ ℓ₂ ∨ ℓ₃` (literals may repeat). -/
abbrev Clause3 (n : ℕ) := Literal n × Literal n × Literal n

/-- Truth of a 3-clause. -/
def Clause3.Holds (c : Clause3 n) (x : Word n) : Prop :=
  c.1.Holds x ∨ c.2.1.Holds x ∨ c.2.2.Holds x

/-- Theorem 3: the family of disjunctions of 3 literals. -/
def disjunction3Family (n : ℕ) : Generic.LanguageClass (Word n) :=
  Set.range fun c : Clause3 n => {x | c.Holds x}

/-- The satisfying assignments of the 3-CNF with clause set `φ`. -/
def threeCNFLanguage (φ : Finset (Clause3 n)) : Generic.Language (Word n) :=
  {x | ∀ c ∈ φ, c.Holds x}

/-- Lemma 13: the family of 3-CNFs. -/
def threeCNFFamily (n : ℕ) : Generic.LanguageClass (Word n) :=
  Set.range (threeCNFLanguage (n := n))

/-! ## Monotone functions, maxterms and decision trees (Section 5) -/

/-- The maxterms of the Boolean function of `L`: the maximal elements of
`f⁻¹(0)`, the complement of `L` (p. 7). -/
def maxterms (L : Generic.Language (Word n)) : Set (Word n) :=
  {x | Maximal (fun y => y ∉ L) x}

/-- Theorem 11: monotone Boolean functions (upward-closed languages) with at most
`q` maxterms. -/
def monotoneFamily (n q : ℕ) : Generic.LanguageClass (Word n) :=
  {L | IsUpperSet L ∧ (maxterms L).ncard ≤ q}

/-- The disjunction of the variables `x_j`, `j ∈ T` (p. 4: the monotone functions
with exactly one maxterm). -/
def variableDisjunction (T : Finset (Fin n)) : Generic.Language (Word n) :=
  {x | ∃ j ∈ T, x j = true}

/-- A decision tree over `x₁, …, xₙ`: a leaf with a value, or a node querying
`x_j` with one subtree for each answer. -/
inductive DecisionTree (n : ℕ) where
  | leaf (b : Bool) : DecisionTree n
  | node (j : Fin n) (ifFalse ifTrue : DecisionTree n) : DecisionTree n

namespace DecisionTree

/-- The Boolean function computed by a decision tree. -/
def eval : DecisionTree n → Word n → Bool
  | leaf b, _ => b
  | node j t₀ t₁, x => if x j then t₁.eval x else t₀.eval x

/-- The number of leaves, used as the size of the tree. -/
def leaves : DecisionTree n → ℕ
  | leaf _ => 1
  | node _ t₀ t₁ => t₀.leaves + t₁.leaves

/-- The number of leaves labelled 0. -/
def zeroLeaves : DecisionTree n → ℕ
  | leaf b => if b then 0 else 1
  | node _ t₀ t₁ => t₀.zeroLeaves + t₁.zeroLeaves

end DecisionTree

/-- Corollary 2: monotone Boolean functions computed by decision trees with at
most `s` leaves. -/
def decisionTreeMonotoneFamily (n s : ℕ) : Generic.LanguageClass (Word n) :=
  {L | IsUpperSet L ∧ ∃ T : DecisionTree n, T.leaves ≤ s ∧ L = {x | T.eval x = true}}

end GenLimit.PolynomialTimeMistakeBounded
