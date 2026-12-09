import GenLimit.Paper44_StableCertifiableGeneration.Definitions
import Mathlib.Data.ENat.Lattice

/-!
# Teaching dimensions for generation (Section 5)

All dimensions take values in `ℕ∞`. An infimum over an empty family is `⊤`
(the paper's convention "the infimum over the empty set is ∞"), and a
supremum over an empty collection is `0`.
-/

namespace GenLimit.StableCertifiableGeneration

universe u

variable {X : Type u}

/-! ## Definition 5.1: generation teaching sets -/

/-- Definition 5.1: `T ⊆ K` is a generation teaching set for `K` with respect
to `G` when `G σ ⊆ K` for every `σ ∈ K*` containing `T`. Sequences may
repeat elements. -/
def IsGenerationTeachingSet (G : Generator X) (K : Set X) (T : Finset X) : Prop :=
  (↑T : Set X) ⊆ K ∧
    ∀ σ : List X, supp σ ⊆ K → (↑T : Set X) ⊆ supp σ → G σ ⊆ K

/-- Definition 5.1: `GTD(L, G) = sup_K inf_{T ∈ T_G(K)} |T|`. -/
noncomputable def GTDWith (H : Set (Set X)) (G : Generator X) : ℕ∞ :=
  ⨆ K ∈ H, ⨅ (T : Finset X) (_ : IsGenerationTeachingSet G K T), (T.card : ℕ∞)

/-- Definition 5.1: `GTD(L) = inf_G GTD(L, G)`. -/
noncomputable def GTD (H : Set (Set X)) : ℕ∞ :=
  ⨅ G : Generator X, GTDWith H G

/-! ## Definition 5.3: stable generation teaching sets -/

/-- Definition 5.3: `T ⊆ K` is a stable generation teaching set for `K` with
respect to `G` when, for every `σ ∈ K*` containing `T` and every
`σ' ∈ (K ∖ supp σ)*`, `G σ = G (σ · σ') ⊆ K`. -/
def IsStableGenerationTeachingSet (G : Generator X) (K : Set X)
    (T : Finset X) : Prop :=
  (↑T : Set X) ⊆ K ∧
    ∀ σ σ' : List X, supp σ ⊆ K → (↑T : Set X) ⊆ supp σ →
      supp σ' ⊆ K \ supp σ → G σ = G (σ ++ σ') ∧ G (σ ++ σ') ⊆ K

/-- Definition 5.3: `SGTD(L, G)`. -/
noncomputable def SGTDWith (H : Set (Set X)) (G : Generator X) : ℕ∞ :=
  ⨆ K ∈ H, ⨅ (T : Finset X) (_ : IsStableGenerationTeachingSet G K T),
    (T.card : ℕ∞)

/-- Definition 5.3: `SGTD(L) = inf_G SGTD(L, G)`. -/
noncomputable def SGTD (H : Set (Set X)) : ℕ∞ :=
  ⨅ G : Generator X, SGTDWith H G

/-! ## Definition 5.4: certifiable generation teaching sets -/

/-- Definition 5.4: `T ⊆ K` is a certifiable generation teaching set when the
languages of `H` containing `T` have an infinite common intersection. -/
def IsCertifiableTeachingSet (H : Set (Set X)) (K : Set X) (T : Finset X) :
    Prop :=
  (↑T : Set X) ⊆ K ∧ (Generic.commonCore H T).Infinite

/-- Definition 5.4: `CGTD(L)`. -/
noncomputable def CGTD (H : Set (Set X)) : ℕ∞ :=
  ⨆ K ∈ H, ⨅ (T : Finset X) (_ : IsCertifiableTeachingSet H K T), (T.card : ℕ∞)

/-! ## Definitions 2.6, 5.5 and 5.6: sizes of witness assignments -/

/-- `sup_{L ∈ H} |T_L|` for an assignment `T`. -/
noncomputable def assignmentSize (H : Set (Set X)) (T : Set X → Finset X) : ℕ∞ :=
  ⨆ L ∈ H, ((T L).card : ℕ∞)

/-- Definition 5.5: the stable non-clashing positive witness size
`SNC⁺(L) = inf_{T ∈ A(L)} sup_L |T_L|`. -/
noncomputable def SNCPlus (H : Set (Set X)) : ℕ∞ :=
  ⨅ (T : Set X → Finset X) (_ : IsStableWitnessAssignment H T), assignmentSize H T

/-- Definition 5.6: the teaching dimension for identification,
`ITD(L) = inf_T sup_L |T_L|` over tell-tale assignments. -/
noncomputable def ITD (H : Set (Set X)) : ℕ∞ :=
  ⨅ (T : Set X → Finset X) (_ : IsTellTaleAssignment H T), assignmentSize H T

/-- Definition 2.6: the positive non-clash teaching dimension
`NCTD⁺(L) = inf_T sup_L |T_L|` over non-clashing assignments. -/
noncomputable def NCTDPlus (H : Set (Set X)) : ℕ∞ :=
  ⨅ (T : Set X → Finset X) (_ : IsNonClashingAssignment H T), assignmentSize H T

end GenLimit.StableCertifiableGeneration
