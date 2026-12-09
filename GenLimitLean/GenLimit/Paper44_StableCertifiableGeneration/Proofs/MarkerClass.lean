import GenLimit.Paper44_StableCertifiableGeneration.Proofs.Teaching

/-!
# Theorem C.2: `SGTD = 1` but `SNC⁺ = n`

Fix `n ≥ 1`, `r = n − 1`, `q = r²`, `N = (2q + 1)(q + 1)`, and let `F` range
over the `r`-element subsets of `[N] = Fin N`. The domain is
`(A ⊔ B) ⊔ (U ⊔ V)` with markers `A = Fin N`, `B = {F}`, and two copies `U`,
`V` of `ℕ`.

* `P i = {b_F : i ∉ F} ∪ A ∪ U ∪ V`, `Q F = {a_i : i ∈ F} ∪ B ∪ U ∪ V`;
* the collection: every `P i`, `P i ∖ {v}` (`v ∈ V`), `Q F`, `Q F ∖ {u}`
  (`u ∈ U`);
* the generator outputs `U` if some observed `a_i` is not covered by the
  sets `F` of the observed `b_F`, and `V` otherwise.

The lower bound `SNC⁺ ≥ n` is the counting argument of the paper: at most
`2q + 1` distinct witnesses among the `P i`, hence one witness shared by
`q + 1` of them, which is then shared by some `Q F` and spreads to all the
one-point deletions, making the common core finite.
-/

namespace GenLimit.StableCertifiableGeneration

namespace MarkerConstruction

/-- `r = n − 1`. -/
def r (n : ℕ) : ℕ := n - 1

/-- `q = r²`. -/
def q (n : ℕ) : ℕ := r n ^ 2

/-- `N = (2q + 1)(q + 1)`. -/
def N (n : ℕ) : ℕ := (2 * q n + 1) * (q n + 1)

/-- The `r`-element subsets of `[N]`. -/
abbrev RSubset (n : ℕ) : Type := {F : Finset (Fin (N n)) // F.card = r n}

/-- The domain `(A ⊔ B) ⊔ (U ⊔ V)`. -/
abbrev Dom (n : ℕ) : Type := (Fin (N n) ⊕ RSubset n) ⊕ (ℕ ⊕ ℕ)

/-- The marker `a_i`. -/
def a {n : ℕ} (i : Fin (N n)) : Dom n := .inl (.inl i)

/-- The marker `b_F`. -/
def b {n : ℕ} (F : RSubset n) : Dom n := .inl (.inr F)

/-- The infinite block `U`. -/
def U (n : ℕ) : Set (Dom n) := Set.range fun k : ℕ => .inr (.inl k)

/-- The infinite block `V`. -/
def V (n : ℕ) : Set (Dom n) := Set.range fun k : ℕ => .inr (.inr k)

/-- `P i = {b_F : i ∉ F} ∪ A ∪ U ∪ V`. -/
def P {n : ℕ} (i : Fin (N n)) : Set (Dom n) :=
  {x | ∃ F : RSubset n, i ∉ F.1 ∧ x = b F} ∪ Set.range a ∪ U n ∪ V n

/-- `Q F = {a_i : i ∈ F} ∪ B ∪ U ∪ V`. -/
def Q {n : ℕ} (F : RSubset n) : Set (Dom n) :=
  {x | ∃ i ∈ F.1, x = a i} ∪ Set.range b ∪ U n ∪ V n

/-- The collection `L_n`. -/
def markerClass (n : ℕ) : Set (Set (Dom n)) :=
  {L | ∃ i, L = P i ∨ ∃ v ∈ V n, L = P i \ {v}} ∪
    {L | ∃ F, L = Q F ∨ ∃ u ∈ U n, L = Q F \ {u}}

/-- `J(σ)`: indices of observed `a_i` that are not in any `F` with `b_F`
observed. -/
def J {n : ℕ} (σ : List (Dom n)) : Set (Fin (N n)) :=
  {i | a i ∈ σ ∧ ∀ F : RSubset n, b F ∈ σ → i ∉ F.1}

theorem U_infinite (n : ℕ) : (U n).Infinite := by
  sorry

theorem V_infinite (n : ℕ) : (V n).Infinite := by
  sorry

/-- The generator: `U` if `J(σ) ≠ ∅`, else `V`. -/
noncomputable def markerGenerator (n : ℕ) : Generator (Dom n) where
  toFun σ := by
    classical
    exact if (J σ).Nonempty then U n else V n
  infinite_toFun σ := by
    classical
    split_ifs
    · exact U_infinite n
    · exact V_infinite n

theorem markerClass_countable (n : ℕ) : (markerClass n).Countable := by
  sorry

theorem markerClass_infinite (n : ℕ) : (markerClass n).Infinite := by
  sorry

theorem markerClass_cofinite (n : ℕ) :
    ∀ L ∈ markerClass n, L.Infinite ∧ Lᶜ.Finite := by
  sorry

theorem markerClass_uus (n : ℕ) : Generic.UUS (markerClass n) :=
  fun L hL => (markerClass_cofinite n L hL).1

/-- Every target has a singleton stable generation teaching set (`{a_i}` for
the `P i` family, `{b_F}` for the `Q F` family). -/
theorem markerGenerator_teachingSet (n : ℕ) :
    ∀ L ∈ markerClass n, ∃ t : Dom n,
      IsStableGenerationTeachingSet (markerGenerator n) L {t} := by
  sorry

theorem markerClass_core_finite (n : ℕ) : (Generic.subclassCore (markerClass n)).Finite := by
  sorry

theorem markerGenerator_setDriven (n : ℕ) (σ τ : List (Dom n)) (h : supp σ = supp τ) :
    markerGenerator n σ = markerGenerator n τ := by
  sorry

theorem markerGenerator_range_ncard (n : ℕ) :
    (Set.range (markerGenerator n).toFun).ncard = 2 := by
  sorry

theorem markerClass_sncPlus_le (n : ℕ) (hn : 1 ≤ n) : SNCPlus (markerClass n) ≤ n := by
  sorry

/-- The counting lower bound `SNC⁺ ≥ n`. -/
theorem markerClass_le_sncPlus (n : ℕ) (hn : 1 ≤ n) : (n : ℕ∞) ≤ SNCPlus (markerClass n) := by
  sorry

theorem markerGenerator_sgtdWith (n : ℕ) :
    SGTDWith (markerClass n) (markerGenerator n) = 1 := by
  sorry

theorem markerClass_sgtd (n : ℕ) : SGTD (markerClass n) = 1 := by
  sorry

end MarkerConstruction

end GenLimit.StableCertifiableGeneration
