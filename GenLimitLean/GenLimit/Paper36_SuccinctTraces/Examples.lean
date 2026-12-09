import GenLimit.Paper36_SuccinctTraces.Colorings

/-!
# The paper's example collections

* `exampleOneFamily`: Example 1 (p. 8), `L_∞ = {0,1}*` and
  `L_i = {0,1}* ∖ 1^i{0,1}*`, with `0 = false` and `1 = true`.
* `propositionEightFamily`: the five languages of Proposition 8 (p. 10).
* `lowerBoundDFA`: the automata `M₀, …, M_k` of Lemma 4's lower bound (p. 12),
  over the alphabet `{1, …, k}` written as `Fin k` (letter `a` is `a.val + 1`).
* `cofiniteCollection`: the collection `{Σ* ∖ F : F finite}` of Section 2
  (p. 7).
* `blockPrefixLanguage`: the languages `{s₁, …, s_i}Σ*` of Claim 13 (p. 20).
-/

namespace GenLimit.SuccinctTraces

variable {σ : Type}

/-! ## Example 1 -/

/-- Example 1 (p. 8): index `0` is `L_∞ = {0,1}*`; index `i + 1` is
`L_{i+1} = {0,1}* ∖ 1^{i+1}{0,1}*`, the strings that do not start with `i + 1`
ones. -/
def exampleOneFamily : Generic.LanguageFamily (List Bool)
  | 0 => Set.univ
  | i + 1 => {x | ¬ List.replicate (i + 1) true <+: x}

/-! ## Proposition 8 -/

/-- Proposition 8 (p. 10): `L₁ = {ε}`, `L₂ = {ε, 0}`, `L₃ = {ε, 1}`,
`L₄ = {ε, 0, 1}`, `L₅ = {ε, 0, 1, 01}` (zero-based indices). -/
def propositionEightFamily : Fin 5 → Set (List Bool)
  | 0 => {[]}
  | 1 => {[], [false]}
  | 2 => {[], [true]}
  | 3 => {[], [false], [true]}
  | 4 => {[], [false], [true], [false, true]}

/-- The collection `C = {L₁, …, L₅}` of Proposition 8. -/
def propositionEightCollection : Set (Set (List Bool)) :=
  Set.range propositionEightFamily

/-! ## Lemma 4's lower bound -/

/-- The automaton `M_i` of Lemma 4 (p. 12) over `{1, …, k}` (as `Fin k`): state
`false` is `q₀` (initial and the only accepting state), state `true` is the
rejecting sink `q₁`; from `q₀` the letters `1, …, i` loop and the others go to
the sink. So `L(M_i) = {1, …, i}*`, and `L(M₀) = {ε}`. -/
def lowerBoundDFA (k i : ℕ) : DFA (Fin k) Bool where
  step q a := q || !decide (a.val < i)
  start := false
  accept := {false}

/-- The collection `M₀, …, M_k` of Lemma 4 as finite-state automata. -/
def lowerBoundFinDFA (k : ℕ) (i : Fin (k + 1)) : FinDFA (Fin k) where
  State := Bool
  dfa := lowerBoundDFA k i

/-! ## The cofinite collection of Section 2 -/

/-- The collection `{L_F = Σ* ∖ F : F ⊆ Σ* finite}` (p. 7). -/
def cofiniteCollection (σ : Type) : Set (Set (List σ)) :=
  {L | ∃ D : Finset (List σ), L = Set.univ \ ↑D}

/-! ## Claim 13 -/

/-- The language `L(M_i) = {w y : w ∈ {s₁, …, s_i}, y ∈ Σ*}` of equation (21),
for a list `S = [s₁, …, s_N]` of the strings of length `2ℓ - 1`. -/
def blockPrefixLanguage (S : List (List σ)) (i : ℕ) : Set (List σ) :=
  {x | ∃ w ∈ S.take i, w <+: x}

end GenLimit.SuccinctTraces
