import GenLimit.Paper35_SpaceEfficientGeneration.Definitions

/-!
# Space-efficient generation: concrete automata, learners and witness languages

* One-state automata and constant learners (used by the probes and by the
  refutation of Lemma 12 as printed).
* The length-threshold automaton `B` of the proof of Theorem 10.
* The languages of the `INDEX_n` reduction in the proof of Lemma 12, over the
  alphabet `Fin κ` (the paper's `Σ = [k] = {0, …, k-1}`, so `κ = k`):
  `enc_k(j)`, `map(i, q) = i·k + q`, the blocks `L_j` and the targets
  `Base(i, q)`.
-/

namespace GenLimit.SpaceEfficientGeneration

universe u

/-! ## One-state automata and constant learners -/

section Small

variable (σ : Type u)

/-- The one-state DFA that accepts every string (`acc = true`) or no string
(`acc = false`). -/
def oneStateDFA (acc : Bool) : FinDFA σ where
  size := 1
  dfa := { step := fun _ _ => 0, start := 0, accept := {_q | acc = true} }

variable {σ}

/-- The learner with a single memory state that always outputs `H`. -/
def constLearner (H : FinDFA σ) : StreamingLearner σ Unit where
  init := ()
  readSymbol _ _ := ()
  endOfString _ := ()
  hypothesis _ := H

variable (σ)

/-- The automaton `B` of the proof of Theorem 10 (p. 23) for threshold `n`:
states `0, …, n`, state `q` moves to `min (q + 1) n`, and only `n` accepts.
It accepts exactly the strings of length at least `n`; the paper uses
`n = 2s - 1`, i.e. `2s` states. -/
def lengthAtLeastDFA (n : ℕ) : FinDFA σ where
  size := n + 1
  dfa :=
    { step := fun q _ => ⟨min (q.val + 1) n, by omega⟩
      start := 0
      accept := {q | q.val = n} }

end Small

/-! ## The `INDEX_n` reduction (proof of Lemma 12, pp. 11–13, Figure 1) -/

section IndexReduction

variable (κ : ℕ) [NeZero κ]

/-- The base-`κ` digit `j mod κ`. -/
def digit (j : ℕ) : Fin κ :=
  ⟨j % κ, Nat.mod_lt _ (Nat.pos_of_neZero κ)⟩

/-- `enc_k(j)`: exactly `p` base-`κ` digits of `j`, most significant first
(leading zeros allowed). -/
def enc : ℕ → ℕ → List (Fin κ)
  | 0, _ => []
  | p + 1, j => enc p (j / κ) ++ [digit κ j]

/-- `map(i, q) = i·κ + q`, a bijection `[n] × [κ] → [κn]`. -/
def indexMap (i q : ℕ) : ℕ :=
  i * κ + q

/-- The block `L_j = {1 ∘ enc_k(j) ∘ u : u ∈ Σ^ℓ}`. -/
def blockLanguage (p ℓ j : ℕ) : Set (List (Fin κ)) :=
  {x | ∃ u : List (Fin κ), u.length = ℓ ∧ x = (1 : Fin κ) :: (enc κ p j ++ u)}

/-- `{1 ∘ v : v ∈ Σ^{p+ℓ}}`, the union of all blocks. -/
def codeStrings (p ℓ : ℕ) : Set (List (Fin κ)) :=
  {x | ∃ v : List (Fin κ), v.length = p + ℓ ∧ x = (1 : Fin κ) :: v}

/-- `{0 ∘ u : u ∈ Σ*}`, the infinite component of every target. -/
def zeroStrings : Set (List (Fin κ)) :=
  {x | ∃ u : List (Fin κ), x = (0 : Fin κ) :: u}

/-- `Base(i, q) = {0 ∘ u : u ∈ Σ*} ∪ ({1 ∘ u : u ∈ Σ^{p+ℓ}} \ L_{map(i,q)})`. -/
def baseLanguage (p ℓ i q : ℕ) : Set (List (Fin κ)) :=
  zeroStrings κ ∪ (codeStrings κ p ℓ \ blockLanguage κ p ℓ (indexMap κ i q))

end IndexReduction

end GenLimit.SpaceEfficientGeneration
