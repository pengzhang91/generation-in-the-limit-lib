import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Noise
import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Prompts
import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Feedback

/-!
# Concrete languages named in the paper

* Theorem 7 / Theorem 10: `countAtMost b s = {w | #_b(w) ≤ s - 1}` over the
  binary alphabet (`a = true`, `b = false`) and its PONFA `countNFA`.
* Theorem 6: the profiles `(ε, ε, {(j, = 1) : j ≠ i})` over `Fin n`.
* Theorem 9: the two profiles `P₁, P₂` of equations (10), (11).
* Example 1: a grammar description of `{aⁿbⁿ}`.
* Example 3: the two-language prompted counterexample.
* Theorem 13: the four languages `L₁, …, L₄` built from `A` and `B`, with
  blocks separated by a fresh symbol (`none` in `Option τ`).
-/

namespace GenLimit.SampleComplexityNPF

open GenLimit.ComplexityBarriers
open scoped Classical

/-! ## Theorems 7 and 10: counting one letter -/

/-- Theorem 7 (p. 16): words with at most `s - 1` occurrences of the letter
`b`. The paper's `L₁` is `countAtMost true s` (`a = true`) and `L₂` is
`countAtMost false s`. -/
def countAtMost (b : Bool) (s : ℕ) : Set (List Bool) :=
  {w | w.count b ≤ s - 1}

/-- Theorem 7 (p. 16): the PONFA with states `q₀, …, q_{s-1}`, initial
state `q₀`, all states accepting, a self-loop on the other letter and a
`b`-edge from `qᵢ` to `qᵢ₊₁`. -/
def countNFA (b : Bool) (s : ℕ) : NFA Bool (Fin s) where
  step q c := if c = b then {r | r.val = q.val + 1} else {q}
  start := {q | q.val = 0}
  accept := Set.univ

/-! ## Theorem 6: one unconstrained symbol -/

/-- Theorem 6 (p. 25): `Lᵢ = (ε, ε, {(j, = 1) : j ≠ i})`, every symbol other
than `i` occurs exactly once. -/
def exactlyOnceExcept (n : ℕ) (i : Fin n) : LTT.Profile (Fin n) where
  front := []
  back := []
  rules := ((List.finRange n).filter (· ≠ i)).map fun j => ⟨[j], .eq, 1⟩

/-- Theorem 6 (p. 25): the collection `{L₁, …, Lₙ}`. -/
noncomputable def exactlyOnceExceptClass (n : ℕ) : Finset (Set (List (Fin n))) :=
  Finset.univ.image fun i => (exactlyOnceExcept n i).language

/-! ## Theorem 9: the two parity profiles -/

/-- Theorem 9 (p. 17), equations (10) and (11). The paper's alphabet is
`{1, …, n}`; `Fin n` stands for it with `i ↦ i + 1`. With `oddCapped = true`
this is `P₁ = (ε, ε, {(i, ≤ 1) : i odd} ∪ {(i, ≥ 1) : i even})`; with
`oddCapped = false` it is `P₂`, the roles of odd and even swapped. -/
def parityProfile (n : ℕ) (oddCapped : Bool) : LTT.Profile (Fin n) where
  front := []
  back := []
  rules := (List.finRange n).map fun i =>
    if ((i.val + 1) % 2 = 1) = oddCapped then ⟨[i], .le, 1⟩ else ⟨[i], .ge, 1⟩

/-! ## Example 1 -/

/-- Example 1 (p. 13): the grammar `S → ε | a S b` as a P16 grammar
description, with terminal `a = 0`, terminal `b = 1` and start variable `0`. -/
def anbnGrammar : CFG.Description :=
  (0, [(0, []), (0, [.inl 0, .inr 0, .inl 1])])

/-! ## Example 3 -/

/-- Example 3 (p. 19): the alphabet `{1, #, a}`. -/
inductive ExampleThreeSymbol
  | one
  | hash
  | a
  deriving DecidableEq

/-- Example 3 (p. 19): the prompt `pₙ = 1ⁿ#`. -/
def exampleThreePrompt (n : ℕ) : List ExampleThreeSymbol :=
  List.replicate n .one ++ [.hash]

/-- Example 3 (p. 19): the prompt domain `P = {1#, 11#, 111#, …}`. -/
def exampleThreePrompts : Set (List ExampleThreeSymbol) :=
  {p | ∃ n, 1 ≤ n ∧ p = exampleThreePrompt n}

/-- Example 3 (p. 19): `Aₙ = {a^{n²+1}, …, a^{n²+n}}`. -/
def exampleThreeBlock (n : ℕ) : Set (List ExampleThreeSymbol) :=
  {x | ∃ j, n ^ 2 + 1 ≤ j ∧ j ≤ n ^ 2 + n ∧ x = List.replicate j .a}

/-- Example 3 (p. 19), equations (14) and (15): `L₁` for `parity = 0` and
`L₂` for `parity = 1`, the union over `n ≥ 1` of `pₙ · Aₙ` and of
`pₙ · aᵏ` for `k > n² + n` of the given parity. -/
def exampleThreeLanguage (parity : ℕ) : Set (List ExampleThreeSymbol) :=
  {w | ∃ n, 1 ≤ n ∧ ∃ x, w = exampleThreePrompt n ++ x ∧
    (x ∈ exampleThreeBlock n ∨
      ∃ k, n ^ 2 + n < k ∧ k % 2 = parity ∧ x = List.replicate k .a)}

/-! ## Theorem 13: four languages from two -/

section FourLanguages

variable {τ : Type*}

/-- Theorem 13 (p. 24): the word `w₁ $ w₂ $ w₃ $ w₄`, with `$ = none`. -/
def blocks4 (w₁ w₂ w₃ w₄ : List τ) : List (Option τ) :=
  w₁.map some ++ [none] ++ w₂.map some ++ [none] ++ w₃.map some ++ [none] ++
    w₄.map some

/-- Theorem 13: `L₁ = {w₁$w₂$w₃$w₄ : w₁ ∈ A, w₂ᴿ ∈ B, w₃ = w₄ᴿ}`. -/
def fourLanguageOne (A B : Set (List τ)) : Set (List (Option τ)) :=
  {u | ∃ w₁ w₂ w₃ w₄, u = blocks4 w₁ w₂ w₃ w₄ ∧ w₁ ∈ A ∧ w₂.reverse ∈ B ∧ w₃ = w₄.reverse}

/-- Theorem 13: `L₂ = {w₁$w₂$w₃$w₄ : w₁ = w₂ᴿ, w₃ ∈ A, w₄ᴿ ∈ B}`. -/
def fourLanguageTwo (A B : Set (List τ)) : Set (List (Option τ)) :=
  {u | ∃ w₁ w₂ w₃ w₄, u = blocks4 w₁ w₂ w₃ w₄ ∧ w₁ = w₂.reverse ∧ w₃ ∈ A ∧ w₄.reverse ∈ B}

/-- Theorem 13: `L₃ = {w₁$w₂$w₃$w₄ : w₁ = w₄ᴿ, w₂ = w₃ᴿ}`. -/
def fourLanguageThree : Set (List (Option τ)) :=
  {u | ∃ w₁ w₂ w₃ w₄, u = blocks4 w₁ w₂ w₃ w₄ ∧ w₁ = w₄.reverse ∧ w₂ = w₃.reverse}

/-- Theorem 13: `L₄ = {w₁$w₂$w₃$w₄ : w₁ ∈ B, w₂ᴿ ∈ A, w₃ ∈ B, w₄ᴿ ∈ A}`. -/
def fourLanguageFour (A B : Set (List τ)) : Set (List (Option τ)) :=
  {u | ∃ w₁ w₂ w₃ w₄, u = blocks4 w₁ w₂ w₃ w₄ ∧ w₁ ∈ B ∧ w₂.reverse ∈ A ∧ w₃ ∈ B ∧
    w₄.reverse ∈ A}

/-- Theorem 13: the collection `{L₁, L₂, L₃, L₄}`. -/
def fourLanguages (A B : Set (List τ)) : Set (Set (List (Option τ))) :=
  {fourLanguageOne A B, fourLanguageTwo A B, fourLanguageThree, fourLanguageFour A B}

/-- Theorem 13: `D = {x$xᴿ$x$xᴿ : x ∈ A ∩ B}`. -/
def fourLanguageDiagonal (A B : Set (List τ)) : Set (List (Option τ)) :=
  {u | ∃ x ∈ A ∩ B, u = blocks4 x x.reverse x x.reverse}

end FourLanguages

end GenLimit.SampleComplexityNPF
