import GenLimit.Paper45_PrivateUniformGeneration.Profiles

/-!
# Robust closures and profile blocks

Sections 5.2–5.3 of Wang and Ye (arXiv:2611.00797v1), pp. 14–16.

The paper fixes `c = CDim(C) ≥ 0`, `h = h_fin(C)`, `D = NBDim(C)` and a public
threshold `m > c`. These are explicit natural-number parameters here; the
supporting lemmas pin them with `HasClosureDimension C c`,
`(⋂₀ C).Finite`, `hfin C = h` and `NBDim C = D`.

All quantities depend on a dataset `S` only through `Ŝ = sequenceSample S`.
-/

namespace GenLimit.PrivateUniformGeneration

open GenLimit.Generic

universe u

variable {X : Type u}

/-- `R_t(S)`: subsets `T ⊆ Ŝ` with `|T| = |Ŝ| - t` contained in some language
of `C`. -/
def robustFamily (C : LanguageClass X) (Shat : Finset X) (t : ℕ) : Set (Finset X) :=
  {T | T ⊆ Shat ∧ T.card + t = Shat.card ∧ ∃ L ∈ C, (↑T : Set X) ⊆ L}

open Classical in
/-- Definition 5.9: the robust closure `Q_t(S)`. It is `∅` if
`|Ŝ| - h t ≤ c`, the intersection of the closures `⟨T⟩_C` over `R_t(S)` if
`|Ŝ| - h t > c` and `R_t(S) ≠ ∅`, and the whole space otherwise. -/
noncomputable def robustClosure (C : LanguageClass X) (c h : ℕ) (Shat : Finset X)
    (t : ℕ) : Set X :=
  if Shat.card ≤ c + h * t then ∅
  else if (robustFamily C Shat t).Nonempty then
    ⋂ T ∈ robustFamily C Shat t, commonCore C T
  else Set.univ

/-- `N(C, m) = ⌈(m - c) / h⌉`, the number of robust closures used. -/
noncomputable def robustLength (c h m : ℕ) : ℕ :=
  ⌈((m : ℝ) - c) / h⌉₊

open Classical in
/-- Definition 5.13: the block length `λ_S(σ)`, the number of indices
`0 ≤ t < N(C, m)` whose robust closure has barred profile `σ`. -/
noncomputable def blockLength (C : LanguageClass X) (c h D m : ℕ) {n : ℕ}
    (S : Fin n → X) (σ : List ℕ) : ℕ :=
  ((Finset.range (robustLength c h m)).filter fun t =>
    augProfile C D (robustClosure C c h (sequenceSample S) t) = σ).card

open Classical in
/-- Definition 5.13: the block core `γ_S(σ)`, the barred iterated core of
`Q_{t₀}(S)` for the least `t₀` with barred profile `σ`. When `λ_S(σ) = 0` it
is the junk value `Set.univ` (the paper leaves it undefined). -/
noncomputable def blockCore (C : LanguageClass X) (c h D m : ℕ) {n : ℕ}
    (S : Fin n → X) (σ : List ℕ) : Set X :=
  if hex : ∃ t, t < robustLength c h m ∧
      augProfile C D (robustClosure C c h (sequenceSample S) t) = σ then
    augCore C (robustClosure C c h (sequenceSample S) (Nat.find hex))
  else Set.univ

end GenLimit.PrivateUniformGeneration
