import GenLimit.Paper44_StableCertifiableGeneration.Results.Overview
import GenLimit.Paper44_StableCertifiableGeneration.Examples
import GenLimit.Paper04_ExploringFacetsOfLanguageGeneration.BreadthClaim52

/-!
# Paper 44: supporting results

Cited background theorems (2.5, 5.2), Remark 3.3, the appendix propositions
and Theorem C.2 with Corollary C.3, and concrete-witness forms of the
existential statements in `Results.Overview`.
-/

namespace GenLimit.StableCertifiableGeneration.Results

open GenLimit.StableCertifiableGeneration.Examples
open GenLimit.StableCertifiableGeneration.MarkerConstruction

universe u

variable {X : Type u}

/-! ## Cited background -/

/-- Theorem 2.5 (Angluin 1980; Mansouri--Zilles 2024; p. 4). For a countable
collection of infinite languages, identifiability in the limit, the existence
of a tell-tale assignment, and the existence of a non-clashing assignment are
equivalent. -/
theorem theorem_2_5 [Countable X] {H : Set (Set X)} (hH : Generic.UUS H)
    (hC : H.Countable) :
    (IdentifiableInLimit H ↔ ∃ T : Set X → Finset X, IsTellTaleAssignment H T) ∧
      ((∃ T : Set X → Finset X, IsTellTaleAssignment H T) ↔
        ∃ T : Set X → Finset X, IsNonClashingAssignment H T) :=
  identifiable_iff_tellTale_iff_nonClashing hH hC

/-- Theorem 5.2 (Li--Huang--Jiang--Gao 2026; p. 10). Generation in the limit
is equivalent to the existence of a generator with finite generation teaching
sets, and every countable collection has `GTD ≤ 1`. -/
theorem theorem_5_2 [Countable X] [Infinite X] {H : Set (Set X)}
    (hH : Generic.UUS H) :
    (LimitGeneratable H ↔
      ∃ G : Generator X, ∀ K ∈ H, ∃ T : Finset X, IsGenerationTeachingSet G K T) ∧
    (H.Countable → GTD H ≤ 1) :=
  ⟨limitGeneratable_iff_teachingSets hH, gtd_le_one_of_countable hH⟩

/-! ## Remark 3.3 -/

/-- Remark 3.3 (p. 5). Freezing the output at the first certified prefix keeps
a certifiable generator certifiable and makes it stable. -/
theorem remark_3_3 {H : Set (Set X)} {G : Generator X} {c : List X → Bool}
    (hG : IsCertifiableGenerator H G c) :
    IsCertifiableGenerator H (freezeAtCertification G c) (certifiedSomePrefix c) ∧
      IsStableGenerator (freezeAtCertification G c) H :=
  freeze_certifiable_and_stable hG

/-! ## Appendix B -/

/-- Proposition B.1 (p. 20). Certifiable generation with query feedback implies
stable generation without feedback. -/
theorem proposition_B_1 [Countable X] [Infinite X] {H : Set (Set X)}
    (hH : Generic.UUS H) :
    CertifiablyGeneratableWithQueries H → StablyGeneratable H :=
  stablyGeneratable_of_certQ hH

/-- Proposition B.2 (p. 21). Some countable collection of infinite languages is
stably generatable and identifiable in the limit, but not certifiably
generatable with query feedback. -/
theorem proposition_B_2 :
    ∃ H : Set (Set (ℕ ⊕ ℕ)), H.Countable ∧ Generic.UUS H ∧
      StablyGeneratable H ∧ IdentifiableInLimit H ∧
      ¬ CertifiablyGeneratableWithQueries H :=
  ⟨markedDeletionClass, markedDeletionClass_countable, markedDeletionClass_uus,
    markedDeletionClass_stable, markedDeletionClass_identifiable, markedDeletionClass_not_certQ⟩

/-- Proposition B.2, with the paper's witness `{A} ∪ {(A ∖ {a_j}) ∪ {m_j}}`. -/
theorem proposition_B_2_witness :
    markedDeletionClass.Countable ∧ Generic.UUS markedDeletionClass ∧
      StablyGeneratable markedDeletionClass ∧
      IdentifiableInLimit markedDeletionClass ∧
      ¬ CertifiablyGeneratableWithQueries markedDeletionClass :=
  ⟨markedDeletionClass_countable, markedDeletionClass_uus, markedDeletionClass_stable,
    markedDeletionClass_identifiable, markedDeletionClass_not_certQ⟩

/-! ## Appendix C -/

/-- Proposition C.1 (p. 22). Some countable collection of infinite languages
has `SNC⁺ = 1` and `CGTD = ∞`. -/
theorem proposition_C_1 :
    ∃ H : Set (Set ℕ), H.Countable ∧ Generic.UUS H ∧ SNCPlus H = 1 ∧ CGTD H = ⊤ :=
  ⟨oddTailClass, oddTailClass_countable, oddTailClass_uus,
    le_antisymm oddTailClass_sncPlus_le_one oddTailClass_one_le_sncPlus, oddTailClass_cgtd_eq_top⟩

/-- Proposition C.1, with the paper's witness `{L_{i,j} : 1 ≤ i < j}`. -/
theorem proposition_C_1_witness :
    oddTailClass.Countable ∧ Generic.UUS oddTailClass ∧
      SNCPlus oddTailClass = 1 ∧ CGTD oddTailClass = ⊤ :=
  ⟨oddTailClass_countable, oddTailClass_uus,
    le_antisymm oddTailClass_sncPlus_le_one oddTailClass_one_le_sncPlus, oddTailClass_cgtd_eq_top⟩

/-- Theorem C.2 (p. 23). For every `n ≥ 1` some countably infinite collection of
infinite cofinite languages over a countable domain has `SGTD = 1` and
`SNC⁺ = n`; the generator witnessing `SGTD = 1` depends only on the set of
observed examples and has exactly two outputs. -/
theorem theorem_C_2 (n : ℕ) (hn : 1 ≤ n) :
    ∃ (Y : Type) (_ : Countable Y) (H : Set (Set Y)),
      H.Countable ∧ H.Infinite ∧ (∀ L ∈ H, L.Infinite ∧ Lᶜ.Finite) ∧
      SGTD H = 1 ∧ SNCPlus H = n ∧
      ∃ G : Generator Y, SGTDWith H G = 1 ∧
        (∀ σ τ : List Y, supp σ = supp τ → G σ = G τ) ∧
        (Set.range G.toFun).ncard = 2 :=
  ⟨Dom n, inferInstance, markerClass n, markerClass_countable n, markerClass_infinite n,
    markerClass_cofinite n, markerClass_sgtd n,
    le_antisymm (markerClass_sncPlus_le n hn) (markerClass_le_sncPlus n hn),
    markerGenerator n, markerGenerator_sgtdWith n, markerGenerator_setDriven n,
    markerGenerator_range_ncard n⟩

/-- Corollary C.3 (p. 25). Some countably infinite collection of infinite
languages over a countable domain has `SGTD = 1` and `SNC⁺ = ∞`. -/
theorem corollary_C_3 :
    ∃ (Y : Type) (_ : Countable Y) (H : Set (Set Y)),
      H.Countable ∧ H.Infinite ∧ Generic.UUS H ∧ SGTD H = 1 ∧ SNCPlus H = ⊤ :=
  ⟨TaggedDom, inferInstance, taggedClass, taggedClass_countable, taggedClass_infinite,
    taggedClass_uus, taggedClass_sgtd, taggedClass_sncPlus⟩

/-! ## Concrete witnesses for Theorems 3.6, 4.7, 5.7, 5.8 and 5.10 -/

/-- Theorem 3.6, first separation: the dyadic class
`{{2, …, 2i} ∪ {2^i (2k − 1) − 1}}` is certifiably but not uniformly
generatable. -/
theorem theorem_3_6_dyadic :
    dyadicClass.Countable ∧ Generic.UUS dyadicClass ∧
      CertifiablyGeneratable dyadicClass ∧ ¬ UniformlyGeneratable dyadicClass :=
  ⟨dyadicClass_countable, dyadicClass_uus,
    ⟨_, _, certifiable_of_witnesses dyadicClass_hasCertifyingWitnesses⟩, dyadicClass_not_uniform⟩

/-- Theorem 3.6, second separation, and the identification remark in its
proof: `{ℕ ∖ {i}}` is stably generatable and identifiable but not certifiably
generatable. -/
theorem theorem_3_6_coSingleton :
    coSingletonClass.Countable ∧ Generic.UUS coSingletonClass ∧
      StablyGeneratable coSingletonClass ∧ IdentifiableInLimit coSingletonClass ∧
      ¬ CertifiablyGeneratable coSingletonClass :=
  ⟨coSingletonClass_countable, coSingletonClass_uus, coSingletonClass_stable,
    coSingletonClass_identifiable, fun h => coSingletonClass_not_hasCertifyingWitnesses
      (witnesses_of_certifiable coSingletonClass_uus h)⟩

/-- Theorem 3.6, third separation (Kalavasis--Mehrotra--Velegkas, Theorem 8.7):
`{ℕ} ∪ {ℕ ∖ {i}}` is generatable in the limit but not stably generatable. -/
theorem theorem_3_6_coSingletonNat :
    CharikarPabbaraju.coSingletonNatClass.Countable ∧
      Generic.UUS CharikarPabbaraju.coSingletonNatClass ∧
      LimitGeneratable CharikarPabbaraju.coSingletonNatClass ∧
      ¬ StablyGeneratable CharikarPabbaraju.coSingletonNatClass :=
  ⟨coSingletonNatClass_countable, coSingletonNatClass_uus, coSingletonNatClass_limit,
    coSingletonNatClass_not_stable⟩

/-- Proof of Theorem 4.7: `{ℕ ∖ {i}}` is certifiably generatable with query
feedback (take `P = ∅`, `N = {i}`). -/
theorem theorem_4_7_coSingleton_withQueries :
    CertifiablyGeneratableWithQueries coSingletonClass :=
  certQ_of_signedWitnesses coSingletonClass_hasSignedCertifyingWitnesses

/-- Theorem 5.7, first separation: `{ℕ} ∪ {ℕ ∖ {i}}` has `GTD ≤ 1` and
`SGTD = ∞`. -/
theorem theorem_5_7_coSingletonNat :
    GTD CharikarPabbaraju.coSingletonNatClass ≤ 1 ∧
      SGTD CharikarPabbaraju.coSingletonNatClass = ⊤ :=
  ⟨coSingletonNatClass_gtd_le_one, coSingletonNatClass_sgtd_eq_top⟩

/-- Theorem 5.8 with the paper's witness
`{X} ∪ {A ∪ F : F ⊆ B, |F| ≤ n − 1} ∪ {B ∪ F : F ⊆ A, |F| ≤ n − 1}`. -/
theorem theorem_5_8_witness (n : ℕ) (hn : 1 ≤ n) :
    (twoBlockClass n).Countable ∧ Generic.UUS (twoBlockClass n) ∧
      SGTD (twoBlockClass n) = n ∧ SNCPlus (twoBlockClass n) = n ∧
      CGTD (twoBlockClass n) = n :=
  ⟨twoBlockClass_countable n, twoBlockClass_uus n, twoBlockClass_dimensions n hn⟩

/-- Theorem 5.10(ii) with the paper's witness `{Σ*} ∪ {Σ* ∖ {w} : |w| < ℓ}`. -/
theorem theorem_5_10_ii_witness (ℓ : ℕ) :
    (punctureShortWordsFamily ℓ).ncard = 2 ^ ℓ ∧
      (∀ L ∈ punctureShortWordsFamily ℓ,
        L.Infinite ∧ ComplexityBarriers.Blocks.DFAAtMost (ℓ + 1) L) ∧
      ITD (punctureShortWordsFamily ℓ) ≤ NCTDPlus (punctureShortWordsFamily ℓ) ∧
      ((2 ^ ℓ - 1 : ℕ) : ℕ∞) ≤ ITD (punctureShortWordsFamily ℓ) ∧
      CGTD (punctureShortWordsFamily ℓ) = 0 ∧
      UniformlyGeneratableAt (punctureShortWordsFamily ℓ) 0 :=
  ⟨punctureShortWordsFamily_ncard ℓ, punctureShortWordsFamily_regular ℓ,
    itd_le_nctdPlus _, punctureShortWordsFamily_itd ℓ, punctureShortWordsFamily_cgtd ℓ,
    punctureShortWordsFamily_uniformAt_zero ℓ⟩

end GenLimit.StableCertifiableGeneration.Results
