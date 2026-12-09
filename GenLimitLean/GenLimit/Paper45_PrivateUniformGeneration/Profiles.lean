import GenLimit.Paper45_PrivateUniformGeneration.NestedBranching

/-!
# Cores, profiles and iterated cores

Sections 5.1 and 5.3 of Wang and Ye (arXiv:2611.00797v1), pp. 11–16.

The paper defines `profile(K)` and `core*(K)` by recursion that terminates
because ranks are positive integers that strictly decrease (under
`NBDim(C) < ∞`). Lean uses the rank of `K` as explicit fuel; the
supporting lemma `profile_spec` states that the paper's recursive equations
hold whenever `NBDim(C) < ∞` and `K ∈ C∞∩`.

Profiles are lists of natural numbers (the ranks are finite there). The
total order `⪯_d` on `Ξ_d` is the Boolean function `profLEb d`.
-/

namespace GenLimit.PrivateUniformGeneration

open GenLimit.Generic

universe u

variable {X : Type u}

/-- Definition 5.1: `core(K)`, the intersection of all sets in `C∞∩`
contained in `K` with the same rank as `K`. -/
noncomputable def core (C : Set (Set X)) (K : Set X) : Set X :=
  ⋂₀ {T | T ∈ infClosure C ∧ T ⊆ K ∧ rank C T = rank C K}

/-- Fuelled form of Definition 5.4. -/
noncomputable def profileAux (C : Set (Set X)) : ℕ → Set X → List ℕ
  | 0, _ => []
  | f + 1, K =>
    if rank C (core C K) = rank C K then [(rank C K).toNat]
    else (rank C K).toNat :: profileAux C f (core C K)

/-- Definition 5.4: `profile(K)`, the sequence of ranks along repeated cores,
stopping at the first core that keeps the rank. -/
noncomputable def profile (C : Set (Set X)) (K : Set X) : List ℕ :=
  profileAux C (rank C K).toNat K

/-- Fuelled form of Definition 5.5. -/
noncomputable def iterCoreAux (C : Set (Set X)) : ℕ → Set X → Set X
  | 0, K => K
  | f + 1, K =>
    if rank C (core C K) = rank C K then core C K else iterCoreAux C f (core C K)

/-- Definition 5.5: the iterated core `core*(K)`, the final set of the
repeated-core process. -/
noncomputable def iteratedCore (C : Set (Set X)) (K : Set X) : Set X :=
  iterCoreAux C (rank C K).toNat K

/-- `Ξ_d`: strictly decreasing sequences with entries in `[d] = {1, …, d}`,
including the empty sequence. -/
def Xi (d : ℕ) : Set (List ℕ) :=
  {σ | σ.Pairwise (· > ·) ∧ ∀ a ∈ σ, 1 ≤ a ∧ a ≤ d}

/-- The order `⪯_d` of Section 5.1 (p. 12–13), as a Boolean test.
For `d ≥ 1`:
* if neither sequence starts with `d`, compare with `⪯_{d-1}`;
* if exactly one starts with `d`, that one comes first;
* if both start with `d`: every sequence precedes `(d)`, `(d)` precedes only
  itself, and otherwise the tails are compared in the reverse of `⪯_{d-1}`.
`⪯_0` relates everything (`Ξ_0 = {()}`); this base case reproduces the
paper's `(1) ⪯_1 ()`. -/
def profLEb : ℕ → List ℕ → List ℕ → Bool
  | 0, _, _ => true
  | d + 1, σ, τ =>
    if σ.head? = some (d + 1) then
      if τ.head? = some (d + 1) then
        (τ.tail.isEmpty || (!σ.tail.isEmpty && profLEb d τ.tail σ.tail))
      else true
    else if τ.head? = some (d + 1) then false
    else profLEb d σ τ

/-- `σ ⪯_d τ`. -/
def ProfLE (d : ℕ) (σ τ : List ℕ) : Prop := profLEb d σ τ = true

/-! ## Augmented profiles and cores (Section 5.3, pp. 15–16) -/

/-- `Ξ := Ξ_D ∪ {(D + 1)}` for `D = NBDim(C)`. -/
def XiAug (D : ℕ) : Set (List ℕ) := Xi D ∪ {[D + 1]}

open Classical in
/-- The barred profile: the profile on `C∞∩`, `()` on `∅`, and `(D + 1)` on
the whole space when it is not in `C∞∩`. Other sets get the junk value `()`. -/
noncomputable def augProfile (C : Set (Set X)) (D : ℕ) (K : Set X) : List ℕ :=
  if K ∈ infClosure C then profile C K
  else if K = Set.univ then [D + 1] else []

open Classical in
/-- The barred iterated core: `core*` on `C∞∩` and the whole space on `∅`
and on `X ∉ C∞∩`. Other sets get the junk value `Set.univ`. -/
noncomputable def augCore (C : Set (Set X)) (K : Set X) : Set X :=
  if K ∈ infClosure C then iteratedCore C K else Set.univ

end GenLimit.PrivateUniformGeneration
