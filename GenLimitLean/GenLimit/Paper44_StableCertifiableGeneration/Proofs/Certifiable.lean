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

open Classical in
theorem commonCore_mono {H : Set (Set X)} {S S' : Finset X} (h : S ⊆ S') :
    Generic.commonCore H S ⊆ Generic.commonCore H S' := by
  intro x hx L hL
  exact hx L ⟨hL.1, fun y hy => hL.2 (Finset.coe_subset.2 h hy)⟩

open Classical in
theorem coreCertificate_eq_true {H : Set (Set X)} {σ : List X} :
    coreCertificate H σ = true ↔ (Generic.commonCore H σ.toFinset).Infinite := by
  classical
  simp [coreCertificate]

open Classical in
theorem coreGenerator_apply [Infinite X] {H : Set (Set X)} {σ : List X}
    (h : (Generic.commonCore H σ.toFinset).Infinite) :
    coreGenerator H σ = Generic.commonCore H σ.toFinset := by
  classical
  exact Generator.ofFun_apply_of_infinite (f := fun σ => Generic.commonCore H σ.toFinset) h

theorem textPrefix_take {Y : Type*} (e : ℕ → Y) {k n : ℕ} (h : k ≤ n) :
    (textPrefix e n).take k = textPrefix e k := by
  have := List.prefix_iff_eq_take.1 (textPrefix_prefix e h)
  simpa using this.symm

theorem certifiable_of_witnesses [Infinite X] {H : Set (Set X)}
    (h : HasCertifyingWitnesses H) :
    IsCertifiableGenerator H (coreGenerator H) (coreCertificate H) := by
  classical
  constructor
  · intro σ hc L hL hσ
    have hinf := coreCertificate_eq_true.1 hc
    rw [coreGenerator_apply hinf]
    intro x hx
    exact hx L ⟨hL, fun y hy => hσ (List.mem_toFinset.1 hy)⟩
  · intro K hK e he
    obtain ⟨T, hTK, hinf⟩ := h K hK
    obtain ⟨n, hn⟩ := he.eventually_subset T hTK
    refine ⟨n, coreCertificate_eq_true.2 ?_⟩
    refine hinf.mono (commonCore_mono ?_)
    intro x hx
    exact List.mem_toFinset.2 (hn n le_rfl hx)

theorem witnesses_of_certifiable [Countable X] {H : Set (Set X)} (hH : Generic.UUS H)
    (h : CertifiablyGeneratable H) : HasCertifyingWitnesses H := by
  classical
  obtain ⟨G, c, hs, hc⟩ := h
  intro K hK
  obtain ⟨e, he⟩ := exists_enumeration (hH K hK)
  obtain ⟨n, hn⟩ := hc K hK e he
  refine ⟨(textPrefix e n).toFinset, fun x hx => he.supp_textPrefix_subset n
    (List.mem_toFinset.1 hx), ?_⟩
  refine (G.infinite_toFun (textPrefix e n)).mono ?_
  intro x hx L hL
  exact hs _ hn L hL.1 (fun y hy => hL.2 (List.mem_toFinset.2 hy)) hx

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
  classical
  obtain ⟨hs, hc⟩ := hG
  have hfr : ∀ σ : List X, ∀ h : ∃ k, k ≤ σ.length ∧ c (σ.take k) = true,
      freezeAtCertification G c σ = G (σ.take (Nat.find h)) := by
    intro σ h
    exact dif_pos h
  have hcert : ∀ σ : List X, certifiedSomePrefix c σ = true ↔
      ∃ k, k ≤ σ.length ∧ c (σ.take k) = true := by
    intro σ
    simp [certifiedSomePrefix]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro σ hσ L hL hσL
    have h := (hcert σ).1 hσ
    rw [hfr σ h]
    have hspec := Nat.find_spec h
    exact hs _ hspec.2 L hL (fun x hx => hσL (supp_take_subset σ _ hx))
  · intro K hK e he
    obtain ⟨n, hn⟩ := hc K hK e he
    refine ⟨n, (hcert _).2 ⟨n, by simp, ?_⟩⟩
    rw [textPrefix_take e le_rfl]
    exact hn
  · intro K hK e he
    obtain ⟨m, hm⟩ := hc K hK e he
    have hex : ∃ k, c (textPrefix e k) = true := ⟨m, hm⟩
    set k0 := Nat.find hex with hk0
    have hk0spec : c (textPrefix e k0) = true := Nat.find_spec hex
    have hk0le : k0 ≤ m := Nat.find_min' hex hm
    have key : ∀ n, m ≤ n → freezeAtCertification G c (textPrefix e n) =
        G (textPrefix e k0) := by
      intro n hn
      have h : ∃ k, k ≤ (textPrefix e n).length ∧ c ((textPrefix e n).take k) = true :=
        ⟨m, by simpa using hn, by rw [textPrefix_take e hn]; exact hm⟩
      rw [hfr _ h]
      have hspec := Nat.find_spec h
      have hle : Nat.find h ≤ n := by simpa using hspec.1
      rw [textPrefix_take e hle] at hspec
      have h1 : k0 ≤ Nat.find h := Nat.find_min' hex hspec.2
      have h2 : Nat.find h ≤ k0 := by
        apply Nat.find_min' h
        exact ⟨by simpa using hk0le.trans hn, by rw [textPrefix_take e (hk0le.trans hn)]; exact hk0spec⟩
      rw [le_antisymm h2 h1, textPrefix_take e (hk0le.trans hn)]
    refine ⟨m, fun n hn => ?_⟩
    rw [key n hn, key m le_rfl]
    exact ⟨rfl, hs _ hk0spec K hK (he.supp_textPrefix_subset k0)⟩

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
  classical
  constructor
  · intro σ hσ L hL hσL
    have : σ.Nodup ∧ i ≤ σ.length := by simpa [thresholdCertificate] using hσ
    exact hG.subset_of_nodup hL (hH L hL) this.1 hσL this.2
  · intro K hK e he
    refine ⟨i, ?_⟩
    simpa [thresholdCertificate] using he.textPrefix_nodup i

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
  classical
  have hinf : (Set.univ \ {0} : Set ℕ).Infinite :=
    Set.infinite_univ.diff (Set.finite_singleton 0)
  let G : Generator ℕ :=
    { toFun := fun σ => if σ.Nodup then Set.univ \ {0} else Set.univ
      infinite_toFun := fun σ => by
        split_ifs
        · exact hinf
        · exact Set.infinite_univ }
  refine ⟨{Set.univ \ {0}}, G, 2, ?_, ?_⟩
  · intro K hK e he n hn
    rw [Set.mem_singleton_iff] at hK
    subst hK
    show (if (textPrefix e n).Nodup then Set.univ \ {0} else Set.univ) ⊆ _
    rw [if_pos (he.textPrefix_nodup n)]
  · intro h
    have := h [1, 1] (by simp) (Set.univ \ {0}) rfl (by
      intro x hx
      simp only [mem_supp, List.mem_cons, List.not_mem_nil, or_false, or_self] at hx
      subst hx
      simp)
    have h0 : (0 : ℕ) ∈ G [1, 1] := by
      show (0 : ℕ) ∈ (if ([1, 1] : List ℕ).Nodup then Set.univ \ {0} else Set.univ)
      rw [if_neg (by decide)]
      trivial
    exact (this h0).2 rfl

end GenLimit.StableCertifiableGeneration
