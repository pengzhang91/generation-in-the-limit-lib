import GenLimit.Core.VersionSpace
import GenLimit.Core.Text
import GenLimit.Core.ClassGeneration
import GenLimit.Support.Presentations
import GenLimit.Support.FiniteTellTale

/-!
# Stable and certifiable generation: definitions of Sections 2 and 3

Source: Farnam Mansouri, Alireza F. Pour, Grigoris Velegkas and Sandra Zilles,
*Query Feedback and Teaching for Stable and Certifiable Language Generation*,
arXiv:2610.28918v1.

Conventions of the paper (Section 2, p. 4), kept literally here:

* a **generator** maps every finite sequence to an *infinite* subset of the
  domain (an element of `B_X`); outputs may contain observed examples
  (no freshness requirement);
* an **enumeration** of a language is repetition-free and exact
  (`Support.InjectivePresentation`); the prefix `σ̄ₙ` of length `n` is
  `GenLimit.textPrefix e n`;
* finite sequences `σ ∈ X*` are lists, possibly with repetitions;
* computability is ignored.

The standing assumptions "countable domain" and "every language is infinite"
are not built into the definitions; theorems take them as hypotheses
(`[Countable X]`, `[Infinite X]`, `Generic.UUS H`).
-/

namespace GenLimit.StableCertifiableGeneration

universe u

variable {X : Type u}

/-! ## Section 2: sequences, generators, enumerations -/

/-- Section 2: `supp(σ)`, the set of elements occurring in a finite sequence.
A language `L` is consistent with `σ` when `supp σ ⊆ L`, and `σ` contains a
finite set `T` when `↑T ⊆ supp σ`. -/
def supp (σ : List X) : Set X := {x | x ∈ σ}

/-- Section 2: a generator `G = (Gₙ)`, `Gₙ : Xⁿ → B_X`. The length index is
the length of the list. Every output, on every finite sequence, is an
infinite subset of `X`. -/
structure Generator (X : Type u) where
  /-- The output on a finite sequence. -/
  toFun : List X → Set X
  /-- Every output is infinite (the codomain is `B_X`). -/
  infinite_toFun : ∀ σ, (toFun σ).Infinite

instance : CoeFun (Generator X) (fun _ => List X → Set X) := ⟨Generator.toFun⟩

/-- Section 2: a (repetition-free) enumeration of `K`. This is the library's
`Support.InjectivePresentation`: an injective stream whose range is `K`. -/
abbrev IsEnumeration (e : ℕ → X) (K : Set X) : Prop :=
  Support.InjectivePresentation e K

/-! ## Definition 2.1: generation in the limit -/

/-- Definition 2.1 for one generator: on every enumeration of every target,
all outputs from some round `n₀` on are contained in the target. -/
def IsLimitGenerator (G : Generator X) (H : Set (Set X)) : Prop :=
  ∀ K ∈ H, ∀ e : ℕ → X, IsEnumeration e K →
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → G (textPrefix e n) ⊆ K

/-- Definition 2.1: `H` is generatable in the limit. -/
def LimitGeneratable (H : Set (Set X)) : Prop :=
  ∃ G : Generator X, IsLimitGenerator G H

/-! ## Definition 2.2: uniform generation -/

/-- Definition 2.2 for one generator: every prefix of length at least `i` of
every enumeration of every target is mapped into the target. -/
def IsUniformGeneratorAt (G : Generator X) (H : Set (Set X)) (i : ℕ) : Prop :=
  ∀ K ∈ H, ∀ e : ℕ → X, IsEnumeration e K →
    ∀ n, i ≤ n → G (textPrefix e n) ⊆ K

/-- Definition 2.2: `H` is `i`-uniformly generatable. -/
def UniformlyGeneratableAt (H : Set (Set X)) (i : ℕ) : Prop :=
  ∃ G : Generator X, IsUniformGeneratorAt G H i

/-- Definition 2.2: `H` is uniformly generatable. -/
def UniformlyGeneratable (H : Set (Set X)) : Prop :=
  ∃ i : ℕ, UniformlyGeneratableAt H i

/-! ## Definition 2.3: identification in the limit -/

/-- Definition 2.3 for one mapping `A : X* → 2^X`: on every enumeration of
every target, the guess is eventually the target itself.

The paper types `A` as `X* → L`. Lean uses the codomain `Set X`. The two
readings agree whenever `H` is nonempty; for `H = ∅` the paper's literal
typing has no map at all (the empty sequence must be sent somewhere). -/
def IsIdentifier (A : List X → Set X) (H : Set (Set X)) : Prop :=
  ∀ K ∈ H, ∀ e : ℕ → X, IsEnumeration e K →
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → A (textPrefix e n) = K

/-- Definition 2.3: `H` is identifiable in the limit (no computability). -/
def IdentifiableInLimit (H : Set (Set X)) : Prop :=
  ∃ A : List X → Set X, IsIdentifier A H

/-! ## Definition 2.4: tell-tale and non-clashing assignments

An assignment `(T_L)_{L ∈ H}` is represented by a function
`T : Set X → Finset X`; its values outside `H` play no role. -/

/-- Definition 2.4(i): a tell-tale assignment. Each `T L` is a finite
tell-tale of `L` relative to `H` in the library's sense: `T L ⊆ L`, and
`T L ⊆ L' ⊆ L` with `L' ∈ H` forces `L' = L`. -/
def IsTellTaleAssignment (H : Set (Set X)) (T : Set X → Finset X) : Prop :=
  ∀ L ∈ H, Generic.IsFiniteTellTale H L (T L)

/-- Definition 2.4(ii): a non-clashing assignment: `T L ⊆ L`, and for distinct
`L, L' ∈ H`, `T L ⊄ L'` or `T L' ⊄ L`. -/
def IsNonClashingAssignment (H : Set (Set X)) (T : Set X → Finset X) : Prop :=
  (∀ L ∈ H, (↑(T L) : Set X) ⊆ L) ∧
    ∀ L ∈ H, ∀ L' ∈ H, L ≠ L' →
      ¬ (↑(T L) : Set X) ⊆ L' ∨ ¬ (↑(T L') : Set X) ⊆ L

/-! ## Definition 3.1: stable generation -/

/-- Definition 3.1 for one generator: on every enumeration of every target
there is a round `n₀` such that every later output equals the output at
`n₀`, and that output is contained in the target. -/
def IsStableGenerator (G : Generator X) (H : Set (Set X)) : Prop :=
  ∀ K ∈ H, ∀ e : ℕ → X, IsEnumeration e K →
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      G (textPrefix e n) = G (textPrefix e n₀) ∧ G (textPrefix e n₀) ⊆ K

/-- Definition 3.1: `H` is stably generatable. -/
def StablyGeneratable (H : Set (Set X)) : Prop :=
  ∃ G : Generator X, IsStableGenerator G H

/-! ## Definition 3.2: certifiable generation -/

/-- Definition 3.2(i), soundness: for **every** finite sequence `σ`
(repetitions allowed), if `c σ = true` then `G σ ⊆ L` for every `L ∈ H`
consistent with `σ`. -/
def IsSoundCertificate (H : Set (Set X)) (G : Generator X)
    (c : List X → Bool) : Prop :=
  ∀ σ : List X, c σ = true → ∀ L ∈ H, supp σ ⊆ L → G σ ⊆ L

/-- Definition 3.2(ii), eventual certification: every enumeration of every
target has a prefix on which the certificate is `true`. -/
def CertifiesEventually (H : Set (Set X)) (c : List X → Bool) : Prop :=
  ∀ K ∈ H, ∀ e : ℕ → X, IsEnumeration e K →
    ∃ n : ℕ, c (textPrefix e n) = true

/-- Definition 3.2 for a generator and a certificate `c : X* → {0,1}`. -/
def IsCertifiableGenerator (H : Set (Set X)) (G : Generator X)
    (c : List X → Bool) : Prop :=
  IsSoundCertificate H G c ∧ CertifiesEventually H c

/-- Definition 3.2: `H` is certifiably generatable. -/
def CertifiablyGeneratable (H : Set (Set X)) : Prop :=
  ∃ (G : Generator X) (c : List X → Bool), IsCertifiableGenerator H G c

/-! ## Remark 3.3: freezing a certified output -/

/-- Remark 3.3, certificate side: some prefix of `σ` (possibly empty, possibly
all of `σ`) is certified by `c`. -/
noncomputable def certifiedSomePrefix (c : List X → Bool) (σ : List X) : Bool := by
  classical
  exact decide (∃ k, k ≤ σ.length ∧ c (σ.take k) = true)

/-- Remark 3.3, generator side: once some prefix has been certified, keep the
output of the shortest certified prefix; before that, behave like `G`. -/
noncomputable def freezeAtCertification (G : Generator X) (c : List X → Bool) :
    Generator X where
  toFun σ := by
    classical
    exact if h : ∃ k, k ≤ σ.length ∧ c (σ.take k) = true then
      G (σ.take (Nat.find h)) else G σ
  infinite_toFun σ := by
    classical
    split_ifs
    · exact G.infinite_toFun _
    · exact G.infinite_toFun _

/-! ## Theorem 3.4: the two conditions on finite witnesses -/

/-- Condition (1) of Theorem 3.4: for every `L ∈ H`, the languages of `H`
assigned the same finite set as `L` have an infinite common intersection. -/
def EqualWitnessCoreInfinite (H : Set (Set X)) (T : Set X → Finset X) : Prop :=
  ∀ L ∈ H, (Generic.subclassCore {L' | L' ∈ H ∧ T L' = T L}).Infinite

/-- Condition (2) of Theorem 3.4: if `T L ⊆ L'` and `T L' ⊆ L`, then
`T L = T L'` (mutually consistent witnesses coincide). -/
def MutuallyConsistentWitnessesEqual (H : Set (Set X))
    (T : Set X → Finset X) : Prop :=
  ∀ L ∈ H, ∀ L' ∈ H, (↑(T L) : Set X) ⊆ L' → (↑(T L') : Set X) ⊆ L →
    T L = T L'

/-- Theorem 3.4 and Definition 5.5: `T ∈ A(H)`, an assignment of finite sets
`T L ⊆ L` satisfying conditions (1) and (2). -/
def IsStableWitnessAssignment (H : Set (Set X)) (T : Set X → Finset X) : Prop :=
  (∀ L ∈ H, (↑(T L) : Set X) ⊆ L) ∧
    EqualWitnessCoreInfinite H T ∧ MutuallyConsistentWitnessesEqual H T

/-! ## Theorem 3.5: certifying finite witnesses -/

/-- The condition of Theorem 3.5 (equation (4)): every target `K` contains a
finite set `T` such that the languages of `H` containing `T` have an
infinite common intersection (`Generic.commonCore H T`). -/
def HasCertifyingWitnesses (H : Set (Set X)) : Prop :=
  ∀ K ∈ H, ∃ T : Finset X, (↑T : Set X) ⊆ K ∧ (Generic.commonCore H T).Infinite

end GenLimit.StableCertifiableGeneration
