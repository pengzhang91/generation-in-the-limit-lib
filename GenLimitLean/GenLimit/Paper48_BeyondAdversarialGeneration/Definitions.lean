import GenLimit.Core.ClassGeneration
import GenLimit.Core.NaturalDensity
import GenLimit.Paper38_HallucinationRates.Definitions

/-!
# Language generation beyond adversarial examples: the three models

Source: Debmalya Panigrahi, Fan Wei and Ian Zhang, *Language Generation
Beyond Adversarial Examples*, arXiv:2612.00881v1 (1 Dec 2026), Section 2.

## Conventions shared by every file of this paper

* **Universe.** The example space `α` is an arbitrary type. The paper's
  universe is countably infinite (Section 2, p. 4); `[Countable α]` is added
  where countability is used. In the neutral model the global ordering is an
  injection `ord : α ↪ ℕ` (the rank of a string), which makes `α` countable.
* **Languages and collections.** A language is `Generic.Language α = Set α`
  and a collection is `Generic.LanguageClass α`. The paper's standing
  assumption that languages are infinite is the hypothesis `Generic.UUS C`.
* **Enumerations.** An enumeration of `L` is P38's
  `HallucinationRates.Enumeration x L`: an injective stream `x : ℕ → α` with
  range exactly `L` (the paper assumes enumerations have no repeated strings,
  p. 4).
* **Time.** The paper's time `t ≥ 1` is the number of examples seen. Lean
  uses Core's `Generic.Generator α = ∀ t, (Fin t → α) → α` and
  `Generic.output G x t = G t (x 0, …, x (t-1))`, so Lean time `t` is the
  paper's time `t`. The value at `t = 0` (empty history) is never used by the
  paper: it is excluded from every statement with `k ≥ 1` and from the
  no-repetition condition.
* **Correctness at time `t`** is Core's `Generic.CorrectAt G L x t`: the
  output is in `L` and not among `x 0, …, x (t-1)`.
* **Repetitions (Definition 2.7).** `Rep.R` allows the generator to repeat an
  earlier output. `Rep.NR` additionally requires the output at time `t` to
  differ from every earlier output at times `1 ≤ s < t`, correct or not.
* **No probability.** All three models are deterministic. "Beyond
  adversarial" means that the presentation order is existentially chosen
  (active) or fixed in advance by a global ordering (neutral).
-/

namespace GenLimit.BeyondAdversarialGeneration

open GenLimit.Generic

universe u

variable {α : Type u}

/-! ## Repetitions and correctness (Definition 2.7) -/

/-- Whether the generator may repeat an earlier output (the paper's
subscripts `R` and `NR`). -/
inductive Rep
  /-- Repetition of earlier outputs is allowed. -/
  | R
  /-- Every correct output must differ from all earlier outputs. -/
  | NR
  deriving DecidableEq

/-- Correctness at time `t`, in either repetition regime. For `Rep.NR` this is
Definition 2.7: the output is a fresh member of `L` and differs from the
outputs at all earlier times `1 ≤ s < t`. -/
def CorrectIn : Rep → Generic.Generator α → Generic.Language α → Generic.Stream α → ℕ → Prop
  | .R, G, L, x, t => Generic.CorrectAt G L x t
  | .NR, G, L, x, t => Generic.CorrectAt G L x t ∧ ∀ s, 0 < s → s < t → Generic.output G x s ≠ Generic.output G x t

/-- Generation in the limit along one stream: correct at all large times. -/
def EventuallyCorrect (r : Rep) (G : Generic.Generator α) (L : Generic.Language α) (x : Generic.Stream α) : Prop :=
  ∃ T, ∀ t, T ≤ t → CorrectIn r G L x t

/-- `k`-generation along one stream: correct at every time `t ≥ k`. -/
def CorrectFrom (r : Rep) (k : ℕ) (G : Generic.Generator α) (L : Generic.Language α) (x : Generic.Stream α) : Prop :=
  ∀ t, k ≤ t → CorrectIn r G L x t

/-! ## Active generation (Definitions 2.1, 2.2) -/

/-- Definition 2.1: `G` actively generates `C` in the limit. Every target has
some enumeration on which `G` is eventually correct. -/
def ActivelyGenerates (r : Rep) (G : Generic.Generator α) (C : Generic.LanguageClass α) : Prop :=
  ∀ L ∈ C, ∃ x, HallucinationRates.Enumeration x L ∧ EventuallyCorrect r G L x

def ActivelyGeneratable (r : Rep) (C : Generic.LanguageClass α) : Prop :=
  ∃ G : Generic.Generator α, ActivelyGenerates r G C

/-- Definition 2.2: `G` actively `k`-generates `C`. Every target has some
enumeration on which `G` is correct at every time `t ≥ k`. -/
def ActivelyKGenerates (r : Rep) (k : ℕ) (G : Generic.Generator α) (C : Generic.LanguageClass α) : Prop :=
  ∀ L ∈ C, ∃ x, HallucinationRates.Enumeration x L ∧ CorrectFrom r k G L x

def ActivelyKGeneratable (r : Rep) (k : ℕ) (C : Generic.LanguageClass α) : Prop :=
  ∃ G : Generic.Generator α, ActivelyKGenerates r k G C

/-- Definition 2.2: actively uniformly generatable (some finite `k`). -/
def ActivelyUniformlyGeneratable (r : Rep) (C : Generic.LanguageClass α) : Prop :=
  ∃ k, ActivelyKGeneratable r k C

/-! ## Neutral generation (Definitions 2.3, 2.4, 2.5) -/

/-- Definition 2.3: the global ordering. A string's position in the fixed
global order is its rank under an injection into `ℕ`; any order in which
every string has finitely many predecessors arises this way. -/
abbrev GlobalOrder (α : Type u) := α ↪ ℕ

/-- The natural ordering `0 ≺ 1 ≺ 2 ≺ ⋯` of `ℕ` (the paper's default when the
universe is the positive integers). -/
def natOrder : GlobalOrder ℕ := Function.Embedding.refl ℕ

/-- Definition 2.3: `x` is the enumeration of `L` induced by the global
ordering, i.e. an enumeration of `L` listed in increasing rank. For an
infinite `L` it exists and is unique (`Results.orderedEnumeration_existsUnique`). -/
def IsOrderedEnumeration (ord : GlobalOrder α) (x : Generic.Stream α) (L : Generic.Language α) : Prop :=
  HallucinationRates.Enumeration x L ∧ StrictMono (fun n => ord (x n))

/-- Definition 2.4: `G` neutrally generates `C` in the limit (with respect to
the global ordering `ord`). -/
def NeutrallyGenerates (r : Rep) (ord : GlobalOrder α) (G : Generic.Generator α)
    (C : Generic.LanguageClass α) : Prop :=
  ∀ L ∈ C, ∀ x, IsOrderedEnumeration ord x L → EventuallyCorrect r G L x

def NeutrallyGeneratable (r : Rep) (ord : GlobalOrder α) (C : Generic.LanguageClass α) : Prop :=
  ∃ G : Generic.Generator α, NeutrallyGenerates r ord G C

/-- Definition 2.5: `G` neutrally `k`-generates `C`. -/
def NeutrallyKGenerates (r : Rep) (ord : GlobalOrder α) (k : ℕ) (G : Generic.Generator α)
    (C : Generic.LanguageClass α) : Prop :=
  ∀ L ∈ C, ∀ x, IsOrderedEnumeration ord x L → CorrectFrom r k G L x

def NeutrallyKGeneratable (r : Rep) (ord : GlobalOrder α) (k : ℕ) (C : Generic.LanguageClass α) : Prop :=
  ∃ G : Generic.Generator α, NeutrallyKGenerates r ord k G C

/-- Definition 2.5: neutrally uniformly generatable (some finite `k`). -/
def NeutrallyUniformlyGeneratable (r : Rep) (ord : GlobalOrder α) (C : Generic.LanguageClass α) : Prop :=
  ∃ k, NeutrallyKGeneratable r ord k C

/-! ## Adversarial generation (Definition 2.6) -/

/-- Definition 2.6: `G` adversarially generates `C` in the limit. -/
def AdversariallyGenerates (r : Rep) (G : Generic.Generator α) (C : Generic.LanguageClass α) : Prop :=
  ∀ L ∈ C, ∀ x, HallucinationRates.Enumeration x L → EventuallyCorrect r G L x

def AdversariallyGeneratable (r : Rep) (C : Generic.LanguageClass α) : Prop :=
  ∃ G : Generic.Generator α, AdversariallyGenerates r G C

/-! ## Density of active generation (Appendix D, universe `ℕ`) -/

/-- The set `O(E, G)` of strings output at times `t ≥ 1` on the stream `x`. -/
def outputSet (G : Generic.Generator α) (x : Generic.Stream α) : Set α :=
  Set.range fun t => Generic.output G x (t + 1)

/-- Definition D.1, for a fixed enumeration: the lower density of the output
set inside the target `K ⊆ ℕ`, with `K` listed increasingly. -/
noncomputable def outputLowerDensity (G : Generic.Generator ℕ) (K : Set ℕ) (hK : K.Infinite)
    (x : Generic.Stream ℕ) : ℝ :=
  (KleinbergWei.OrderedLanguage.increasing K hK).lowerDensity (outputSet G x)

/-- Definition D.1: `G` actively generates `C` in the limit with lower density
`a`. One enumeration must give both eventual correctness (with repetition)
and lower density at least `a`. -/
def ActivelyGeneratesWithLowerDensity (G : Generic.Generator ℕ) (C : Generic.LanguageClass ℕ) (a : ℝ) : Prop :=
  ∀ K ∈ C, ∃ hK : K.Infinite, ∃ x, HallucinationRates.Enumeration x K ∧
    EventuallyCorrect .R G K x ∧ a ≤ outputLowerDensity G K hK x

/-- Theorem D.3's notion: active `k`-generation (with repetition) together
with lower density at least `a` on the same enumeration. -/
def ActivelyKGeneratesWithLowerDensity (k : ℕ) (G : Generic.Generator ℕ) (C : Generic.LanguageClass ℕ)
    (a : ℝ) : Prop :=
  ∀ K ∈ C, ∃ hK : K.Infinite, ∃ x, HallucinationRates.Enumeration x K ∧
    CorrectFrom .R k G K x ∧ a ≤ outputLowerDensity G K hK x

/-! ## Active identification (Appendix C.1) -/

/-- Definition C.1: `M` actively `k`-identifies the indexed collection `F`.
Every target `F i` has an enumeration on which, at every time `t ≥ k`, `M`
outputs an index of the same language. -/
def ActivelyKIdentifies (F : Generic.LanguageFamily α) (k : ℕ) (M : Generic.FiniteHistoryOperator α ℕ) : Prop :=
  ∀ i, ∃ x, HallucinationRates.Enumeration x (F i) ∧
    ∀ t, k ≤ t → F (Generic.historyOutput M x t) = F i

def ActivelyKIdentifiable (F : Generic.LanguageFamily α) (k : ℕ) : Prop :=
  ∃ M : Generic.FiniteHistoryOperator α ℕ, ActivelyKIdentifies F k M

end GenLimit.BeyondAdversarialGeneration
