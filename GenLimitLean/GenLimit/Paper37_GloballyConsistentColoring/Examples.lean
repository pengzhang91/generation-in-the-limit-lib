import GenLimit.Paper37_GloballyConsistentColoring.Definitions
import Mathlib.Logic.Equiv.Finset

/-!
# Paper 37: example schemes and collections

The schemes and collections used in the paper's constructions and in the
probes: the red/blue scheme of equation (3), the three-color extension of
Remarks 1 and 2, the finiteness scheme, a finite-prefix scheme with an
infinite palette, and the collection `{ℕ} ∪ {ℕ ∖ {i}}` behind the base case of
Lemma 5.2.
-/

namespace GenLimit.GloballyConsistentColoring

open Classical in
/-- Equation (3): color `x` red (`true`) in `L` when `x ∈ J_L`, blue otherwise. -/
noncomputable def redScheme (J : Set ℕ → Set ℕ) : TerminalScheme Bool :=
  fun L x => decide (x ∈ J L)

open Classical in
/-- Remarks 1 and 2: finite languages get the third color `2`; infinite
languages keep the colors of a two-color scheme (`false ↦ 0`, `true ↦ 1`). -/
noncomputable def extendScheme3 (c : TerminalScheme Bool) : TerminalScheme (Fin 3) :=
  fun L x => if L.Finite then 2 else if c L x then 1 else 0

open Classical in
/-- The two-color scheme that only records whether the language is finite. -/
noncomputable def finitenessScheme : TerminalScheme Bool :=
  fun L _ => decide L.Finite

/-- A finite-prefix scheme with the infinite palette `ℕ`: the color of `x` in
`L` encodes the whole prefix `L_{≤x}`. -/
noncomputable def prefixCodeScheme : TerminalScheme ℕ :=
  prefixScheme (fun S : Finset ℕ => Encodable.encode S)

/-- The collection `ℕ, ℕ ∖ {0}, ℕ ∖ {1}, …`: index `0` is `ℕ` and index `i + 1`
is `ℕ ∖ {i}` (the base case of Lemma 5.2 with `G = ∅`, `D = ℕ`). -/
def cofiniteChain : Generic.LanguageFamily ℕ
  | 0 => Set.univ
  | i + 1 => Set.univ \ {i}

/-- The even numbers. -/
def evens : Set ℕ := {n | Even n}

end GenLimit.GloballyConsistentColoring
