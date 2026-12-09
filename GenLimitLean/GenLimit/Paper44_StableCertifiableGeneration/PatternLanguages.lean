import Mathlib.Data.Set.Basic


/-!
# Erasing pattern languages (Section 3.2)

The paper fixes a finite alphabet `Σ` with `|Σ| ≥ 2` (written `Γ` here, since
`Σ` is reserved Lean notation) and a countable set of variables (here `ℕ`).
A pattern is a nonempty word over `Γ ⊕ ℕ` containing at least one variable.
An erasing substitution fixes the terminal symbols and maps every variable to
an arbitrary word over `Γ`, possibly empty.

This mirrors the shape of P16's binary non-erasing patterns
(`ComplexityBarriers.Patterns`), generalized to an arbitrary alphabet and to
erasing substitutions.
-/

namespace GenLimit.StableCertifiableGeneration

universe u

variable {Γ : Type u}

/-- A word over terminals `Γ` and variables `ℕ`. -/
abbrev Pattern (Γ : Type u) := List (Γ ⊕ ℕ)

/-- The pattern contains at least one variable (footnote 3 excludes
variable-free patterns). -/
def Pattern.HasVariable (p : Pattern Γ) : Prop :=
  ∃ i : ℕ, Sum.inr i ∈ p

/-- The pattern contains no terminal symbol. -/
def Pattern.IsTerminalFree (p : Pattern Γ) : Prop :=
  ∀ a : Γ, Sum.inl a ∉ p

/-- The homomorphic extension of a substitution `h : ℕ → Γ*` to patterns;
terminals are fixed. -/
def eraseSubst (h : ℕ → List Γ) (p : Pattern Γ) : List Γ :=
  p.flatMap (Sum.elim (fun a => [a]) h)

/-- The erasing pattern language `L_E(p) = {h(p) : h erasing substitution}`. -/
def erasingLanguage (p : Pattern Γ) : Set (List Γ) :=
  {w | ∃ h : ℕ → List Γ, eraseSubst h p = w}

/-- `eP_Σ`: all erasing pattern languages of patterns with at least one
variable. -/
def ePClass (Γ : Type u) : Set (Set (List Γ)) :=
  {L | ∃ p : Pattern Γ, p.HasVariable ∧ L = erasingLanguage p}

/-- `eTFP_Σ`: erasing pattern languages of nonempty terminal-free patterns. -/
def eTFPClass (Γ : Type u) : Set (Set (List Γ)) :=
  {L | ∃ p : Pattern Γ, p ≠ [] ∧ p.IsTerminalFree ∧ L = erasingLanguage p}

end GenLimit.StableCertifiableGeneration
