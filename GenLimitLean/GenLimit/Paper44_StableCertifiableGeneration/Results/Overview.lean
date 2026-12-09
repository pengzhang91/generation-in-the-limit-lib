import GenLimit.Paper44_StableCertifiableGeneration.Definitions
import GenLimit.Paper44_StableCertifiableGeneration.QueryFeedback
import GenLimit.Paper44_StableCertifiableGeneration.TeachingDimensions
import GenLimit.Paper44_StableCertifiableGeneration.PatternLanguages
import GenLimit.Paper44_StableCertifiableGeneration.Figure1
import GenLimit.Paper44_StableCertifiableGeneration.Bridges
import GenLimit.Paper16_ComplexityBarriers.BlockDFA
import GenLimit.Paper44_StableCertifiableGeneration.Proofs.PatternStable
import GenLimit.Paper44_StableCertifiableGeneration.Proofs.Reidenbach
import GenLimit.Paper44_StableCertifiableGeneration.Proofs.Figure1Proof
import GenLimit.Paper44_StableCertifiableGeneration.Proofs.TwoBlock
import GenLimit.Paper44_StableCertifiableGeneration.Proofs.OddTail
import GenLimit.Paper44_StableCertifiableGeneration.Proofs.TaggedUnion
import GenLimit.Paper44_StableCertifiableGeneration.Proofs.Regular

/-!
# Paper 44: main-results overview

Public results facade for Farnam Mansouri, Alireza F. Pour, Grigoris Velegkas
and Sandra Zilles, *Query Feedback and Teaching for Stable and Certifiable
Language Generation*, arXiv:2610.28918v1.

Standing assumptions of the paper (Section 2): the domain is countable and
every language in a collection is infinite. They appear as `[Countable X]`
and `Generic.UUS H`. The paper's set `B_X` of infinite subsets is nonempty
only for infinite `X`; theorems that need a generator to exist therefore
also assume `[Infinite X]` (for finite `X` and `H = ∅` several printed
statements fail for this degenerate reason only).

Existential separations over `N = {1, 2, …}` are stated over `ℕ`.
-/

namespace GenLimit.StableCertifiableGeneration.Results

open GenLimit.StableCertifiableGeneration.Examples
open GenLimit.StableCertifiableGeneration.MarkerConstruction

universe u

variable {X : Type u}

/-! ## Section 3 -/

/-- Theorem 3.4 (p. 6). A collection is stably generatable iff it has an
assignment of finite sets `T L ⊆ L` such that (1) the languages sharing the
witness of `L` have an infinite intersection, and (2) mutually consistent
witnesses coincide. -/
theorem theorem_3_4 [Countable X] [Infinite X] {H : Set (Set X)}
    (hH : Generic.UUS H) :
    StablyGeneratable H ↔ ∃ T : Set X → Finset X, IsStableWitnessAssignment H T :=
  stablyGeneratable_iff_assignment hH

/-- Theorem 3.5 (p. 7). A collection is certifiably generatable iff every
target contains a finite set whose consistent languages have an infinite
common intersection. -/
theorem theorem_3_5 [Countable X] [Infinite X] {H : Set (Set X)}
    (hH : Generic.UUS H) :
    CertifiablyGeneratable H ↔ HasCertifyingWitnesses H :=
  certifiablyGeneratable_iff_witnesses hH

/-- Theorem 3.6 (p. 7). For collections of infinite languages,
uniform ⇒ certifiable ⇒ stable ⇒ generation in the limit, and every
implication is strict (witnessed by countable collections over `ℕ`). -/
theorem theorem_3_6 :
    (∀ {X : Type u} [Countable X] [Infinite X] (H : Set (Set X)), Generic.UUS H →
      (UniformlyGeneratable H → CertifiablyGeneratable H) ∧
      (CertifiablyGeneratable H → StablyGeneratable H) ∧
      (StablyGeneratable H → LimitGeneratable H)) ∧
    (∃ H : Set (Set ℕ), H.Countable ∧ Generic.UUS H ∧
      CertifiablyGeneratable H ∧ ¬ UniformlyGeneratable H) ∧
    (∃ H : Set (Set ℕ), H.Countable ∧ Generic.UUS H ∧
      StablyGeneratable H ∧ ¬ CertifiablyGeneratable H) ∧
    (∃ H : Set (Set ℕ), H.Countable ∧ Generic.UUS H ∧
      LimitGeneratable H ∧ ¬ StablyGeneratable H) :=
  ⟨fun H hH => ⟨certifiablyGeneratable_of_uniform hH, stablyGeneratable_of_certifiable,
      StablyGeneratable.limitGeneratable⟩,
    ⟨dyadicClass, dyadicClass_countable, dyadicClass_uus,
      ⟨_, _, certifiable_of_witnesses dyadicClass_hasCertifyingWitnesses⟩,
      dyadicClass_not_uniform⟩,
    ⟨coSingletonClass, coSingletonClass_countable, coSingletonClass_uus,
      coSingletonClass_stable, fun h => coSingletonClass_not_hasCertifyingWitnesses
        (witnesses_of_certifiable coSingletonClass_uus h)⟩,
    ⟨CharikarPabbaraju.coSingletonNatClass, coSingletonNatClass_countable,
      coSingletonNatClass_uus, coSingletonNatClass_limit, coSingletonNatClass_not_stable⟩⟩

/-- Theorem 3.7 (p. 8). Over a finite alphabet with at least two letters, the
erasing terminal-free pattern languages are certifiably and 2-uniformly
generatable, not 1-uniformly generatable, and, for a binary alphabet, not
identifiable in the limit.

The last conjunct is the paper's citation of Reidenbach (2006), which the
library does not formalize: it is taken as the explicit hypothesis
`Reidenbach2006 Γ` (see `Proofs/Reidenbach.lean`). -/
theorem theorem_3_7 (Γ : Type u) [Fintype Γ] (hΓ : 2 ≤ Fintype.card Γ)
    (hR06 : Reidenbach2006 Γ) :
    CertifiablyGeneratable (eTFPClass Γ) ∧
      UniformlyGeneratableAt (eTFPClass Γ) 2 ∧
      ¬ UniformlyGeneratableAt (eTFPClass Γ) 1 ∧
      (Fintype.card Γ = 2 → ¬ IdentifiableInLimit (eTFPClass Γ)) := by
  haveI : Nonempty Γ := Fintype.card_pos_iff.mp (by omega)
  exact ⟨⟨_, _, certifiable_of_witnesses eTFPClass_hasCertifyingWitnesses⟩,
    eTFPClass_uniformAt_two, eTFPClass_not_uniformAt_one,
    eTFPClass_not_identifiable_binary Γ hR06⟩

/-- Theorem 3.8 (p. 8). Over a finite alphabet with at least two letters, the
erasing pattern languages are stably generatable, not uniformly generatable,
and, for alphabets of size 2, 3 or 4, not identifiable in the limit.

The last conjunct is the paper's citation of Reidenbach (2006, binary case)
and Reidenbach (2008, sizes 3 and 4), which the library does not formalize:
they are taken as the explicit hypotheses `Reidenbach2006 Γ` and
`Reidenbach2008 Γ`. The paper's remark that Reidenbach's argument survives
the removal of variable-free patterns is proved
(`ePClass_not_identifiable_of_full`). -/
theorem theorem_3_8 (Γ : Type u) [Fintype Γ] (hΓ : 2 ≤ Fintype.card Γ)
    (hR06 : Reidenbach2006 Γ) (hR08 : Reidenbach2008 Γ) :
    StablyGeneratable (ePClass Γ) ∧
      ¬ UniformlyGeneratable (ePClass Γ) ∧
      (Fintype.card Γ = 2 ∨ Fintype.card Γ = 3 ∨ Fintype.card Γ = 4 →
        ¬ IdentifiableInLimit (ePClass Γ)) := by
  haveI : Nonempty Γ := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card Γ)
  exact ⟨ePClass_stablyGeneratable, ePClass_not_uniform hab,
    ePClass_not_identifiable Γ hR06 hR08⟩

/-! ## Section 4 -/

/-- Theorem 4.5 (p. 9). Stable generation with query feedback, generation in
the limit with query feedback, and the existence of a countable inner cover
(P27's `HasCountableInnerCover`) are equivalent. -/
theorem theorem_4_5 [Countable X] [Infinite X] {H : Set (Set X)}
    (hH : Generic.UUS H) :
    (StablyGeneratableWithQueries H ↔ LimitGeneratableWithQueries H) ∧
      (LimitGeneratableWithQueries H ↔ FeedbackQueries.HasCountableInnerCover H) :=
  stableQ_iff_limitQ_iff_innerCover hH

/-- Theorem 4.6 (p. 9). Certifiable generation with query feedback is
characterized by finite positive and negative witnesses with an infinite
signed-version-space intersection. -/
theorem theorem_4_6 [Countable X] [Infinite X] {H : Set (Set X)}
    (hH : Generic.UUS H) :
    CertifiablyGeneratableWithQueries H ↔ HasSignedCertifyingWitnesses H :=
  certQ_iff_signedWitnesses hH

/-- Theorem 4.7 (p. 9). Figure 1 is exact: there is a directed path from the
box of notion `A` to the box of notion `B` iff every collection of infinite
languages over a countably infinite domain that has a generator or learner of
type `A` also has one of type `B`. -/
theorem theorem_4_7 (A B : GenerationNotion) :
    FigurePath A.box B.box ↔
      ∀ (X : Type) [Countable X] [Infinite X] (H : Set (Set X)),
        Generic.UUS H → A.Holds H → B.Holds H :=
  figurePath_iff_implies A B

/-! ## Section 5 -/

/-- Theorem 5.7 (p. 11). `GTD ≤ SGTD ≤ SNC⁺ ≤ CGTD` for every collection, and
the three inequalities can be separated (`≤ 1` against `∞`) by countable
collections of infinite languages. -/
theorem theorem_5_7 :
    (∀ {X : Type u} [Countable X] [Infinite X] (H : Set (Set X)),
      GTD H ≤ SGTD H ∧ SGTD H ≤ SNCPlus H ∧ SNCPlus H ≤ CGTD H) ∧
    (∃ H : Set (Set ℕ), H.Countable ∧ Generic.UUS H ∧ GTD H ≤ 1 ∧ SGTD H = ⊤) ∧
    (∃ (Y : Type) (_ : Countable Y) (H : Set (Set Y)), H.Countable ∧ Generic.UUS H ∧
      SGTD H ≤ 1 ∧ SNCPlus H = ⊤) ∧
    (∃ H : Set (Set ℕ), H.Countable ∧ Generic.UUS H ∧ SNCPlus H ≤ 1 ∧ CGTD H = ⊤) :=
  ⟨fun H => ⟨gtd_le_sgtd H, sgtd_le_sncPlus H, sncPlus_le_cgtd H⟩,
    ⟨CharikarPabbaraju.coSingletonNatClass, coSingletonNatClass_countable,
      coSingletonNatClass_uus, coSingletonNatClass_gtd_le_one,
      coSingletonNatClass_sgtd_eq_top⟩,
    ⟨TaggedDom, inferInstance, taggedClass, taggedClass_countable, taggedClass_uus,
      taggedClass_sgtd.le, taggedClass_sncPlus⟩,
    ⟨oddTailClass, oddTailClass_countable, oddTailClass_uus, oddTailClass_sncPlus_le_one,
      oddTailClass_cgtd_eq_top⟩⟩

/-- Theorem 5.8 (p. 11). For every `n ≥ 1` some countable collection of
infinite languages over a countable domain has `SGTD = SNC⁺ = CGTD = n`. -/
theorem theorem_5_8 (n : ℕ) (hn : 1 ≤ n) :
    ∃ H : Set (Set (ℕ ⊕ ℕ)), H.Countable ∧ Generic.UUS H ∧
      SGTD H = n ∧ SNCPlus H = n ∧ CGTD H = n :=
  ⟨twoBlockClass n, twoBlockClass_countable n, twoBlockClass_uus n,
    twoBlockClass_dimensions n hn⟩

/-- Theorem 5.9 (p. 12). For a finite collection, `GTD`, `SGTD`, `SNC⁺` and
`CGTD` all equal `0` if the intersection of the collection is infinite, and
`1` otherwise. -/
theorem theorem_5_9 [Countable X] [Infinite X] {H : Set (Set X)}
    (hH : Generic.UUS H) (hfin : H.Finite) :
    ((Generic.subclassCore H).Infinite →
      GTD H = 0 ∧ SGTD H = 0 ∧ SNCPlus H = 0 ∧ CGTD H = 0) ∧
    ((Generic.subclassCore H).Finite →
      GTD H = 1 ∧ SGTD H = 1 ∧ SNCPlus H = 1 ∧ CGTD H = 1) :=
  finite_dimensions hH hfin

/-- Theorem 5.10(i) (p. 12). There is `k` such that for all `ℓ, n ≥ 1` some
family of `2^ℓ` infinite binary regular languages, each accepted by a DFA
with at most `k ℓ n` states, is not `2^(n^|F|)`-uniformly generatable, while
its certifiable generation teaching dimension is `1`. -/
theorem theorem_5_10_i :
    ∃ k : ℕ, ∀ ℓ n : ℕ, 1 ≤ ℓ → 1 ≤ n → ∃ F : Finset (Set (List Bool)),
      F.card = 2 ^ ℓ ∧
      (∀ L ∈ F, L.Infinite ∧ ComplexityBarriers.Blocks.DFAAtMost (k * ℓ * n) L) ∧
      ¬ UniformlyGeneratableAt (↑F : Set (Set (List Bool))) (2 ^ (n ^ F.card)) ∧
      CGTD (↑F : Set (Set (List Bool))) = 1 :=
  regular_lower_bound

/-- Theorem 5.10(ii) (p. 12). For every `ℓ ≥ 1` some family of `2^ℓ` infinite
binary regular languages, each accepted by a DFA with at most `ℓ + 1` states,
has `NCTD⁺ ≥ ITD ≥ |F| − 1`, while `CGTD = 0` and it is `0`-uniformly
generatable. -/
theorem theorem_5_10_ii (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ∃ F : Finset (Set (List Bool)),
      F.card = 2 ^ ℓ ∧
      (∀ L ∈ F, L.Infinite ∧ ComplexityBarriers.Blocks.DFAAtMost (ℓ + 1) L) ∧
      ITD (↑F : Set (Set (List Bool))) ≤ NCTDPlus (↑F : Set (Set (List Bool))) ∧
      ((F.card - 1 : ℕ) : ℕ∞) ≤ ITD (↑F : Set (Set (List Bool))) ∧
      CGTD (↑F : Set (Set (List Bool))) = 0 ∧
      UniformlyGeneratableAt (↑F : Set (Set (List Bool))) 0 :=
  regular_tellTale_family ℓ hℓ

end GenLimit.StableCertifiableGeneration.Results
