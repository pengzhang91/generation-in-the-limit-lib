import GenLimit.Paper44_StableCertifiableGeneration.Proofs.StableWitness

/-!
# Theorem 3.5, Remark 3.3 and the implications of Theorem 3.6

* Theorem 3.5: the standardized certifiable generator outputs the common core
  of the languages consistent with the observed examples, and certifies
  exactly when that core is infinite.
* Remark 3.3: freezing at the first certified prefix.
* Theorem 3.6, implications. The printed certificate for
  uniform ⇒ certifiable (`c(σ) = 1` iff `|σ| ≥ i`) is unsound on sequences
  with repetitions; the certificate used here also requires `σ` to be
  repetition-free.
-/

namespace GenLimit.StableCertifiableGeneration

universe u

variable {X : Type u}

/-! ## Theorem 3.5 -/

/-- The certificate of the if direction of Theorem 3.5: the common core of
the languages consistent with `σ` is infinite. -/
noncomputable def coreCertificate (H : Set (Set X)) (σ : List X) : Bool := by
  classical
  exact decide (Generic.commonCore H σ.toFinset).Infinite

/-- The generator of the if direction of Theorem 3.5: the common core of the
languages consistent with `σ`, or `X` if that core is finite. -/
noncomputable def coreGenerator [Infinite X] (H : Set (Set X)) : Generator X :=
  Generator.ofFun fun σ => by
    classical
    exact Generic.commonCore H σ.toFinset

theorem certifiable_of_witnesses [Infinite X] {H : Set (Set X)}
    (h : HasCertifyingWitnesses H) :
    IsCertifiableGenerator H (coreGenerator H) (coreCertificate H) := by
  sorry

theorem witnesses_of_certifiable [Countable X] {H : Set (Set X)} (hH : Generic.UUS H)
    (h : CertifiablyGeneratable H) : HasCertifyingWitnesses H := by
  sorry

/-- Theorem 3.5. -/
theorem certifiablyGeneratable_iff_witnesses [Countable X] [Infinite X]
    {H : Set (Set X)} (hH : Generic.UUS H) :
    CertifiablyGeneratable H ↔ HasCertifyingWitnesses H :=
  ⟨witnesses_of_certifiable hH, fun h => ⟨_, _, certifiable_of_witnesses h⟩⟩

/-! ## Remark 3.3 -/

/-- Remark 3.3: freezing at the first certified prefix keeps certification
and gives a stable generator. -/
theorem freeze_certifiable_and_stable {H : Set (Set X)} {G : Generator X}
    {c : List X → Bool} (hG : IsCertifiableGenerator H G c) :
    IsCertifiableGenerator H (freezeAtCertification G c) (certifiedSomePrefix c) ∧
      IsStableGenerator (freezeAtCertification G c) H := by
  sorry

theorem stablyGeneratable_of_certifiable {H : Set (Set X)}
    (h : CertifiablyGeneratable H) : StablyGeneratable H :=
  let ⟨G, c, hG⟩ := h
  ⟨_, (freeze_certifiable_and_stable hG).2⟩

/-! ## Uniform ⇒ certifiable (repaired certificate) -/

/-- The repaired certificate: certify a sequence when it is repetition-free
and has at least `i` entries. -/
noncomputable def thresholdCertificate (i : ℕ) (σ : List X) : Bool := by
  classical
  exact decide (σ.Nodup ∧ i ≤ σ.length)

theorem certifiable_of_uniformAt [Countable X] {H : Set (Set X)} (hH : Generic.UUS H)
    {G : Generator X} {i : ℕ} (hG : IsUniformGeneratorAt G H i) :
    IsCertifiableGenerator H G (thresholdCertificate i) := by
  sorry

theorem certifiablyGeneratable_of_uniform [Countable X] {H : Set (Set X)}
    (hH : Generic.UUS H) (h : UniformlyGeneratable H) : CertifiablyGeneratable H :=
  let ⟨_, G, hG⟩ := h
  ⟨G, _, certifiable_of_uniformAt hH hG⟩

/-- The printed certificate `c(σ) = 1` iff `|σ| ≥ i` (proof of Theorem 3.6)
is unsound for some uniform generators. On `{ℕ ∖ {0}}`, the generator that
outputs `ℕ ∖ {0}` on repetition-free sequences and `ℕ` otherwise is
`2`-uniform, but the length-threshold certificate accepts `[1, 1]`, which is
consistent with `ℕ ∖ {0}`, while the output `ℕ` is not contained in it. -/
theorem printed_threshold_certificate_unsound :
    ∃ (H : Set (Set ℕ)) (G : Generator ℕ) (i : ℕ),
      IsUniformGeneratorAt G H i ∧
        ¬ IsSoundCertificate H G (fun σ => decide (i ≤ σ.length)) := by
  sorry

end GenLimit.StableCertifiableGeneration
