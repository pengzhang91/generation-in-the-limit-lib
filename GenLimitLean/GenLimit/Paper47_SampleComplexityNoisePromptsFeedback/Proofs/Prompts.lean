import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Proofs.Common

/-!
# Paper 47 proofs: prompts (Section 7, Appendix E)

Blueprint ids P1–P9.
-/

namespace GenLimit.SampleComplexityNPF.Proofs

open GenLimit.Generic GenLimit.ComplexityBarriers GenLimit.SampleComplexityNPF
open scoped Classical

variable {σ : Type*}

/-- P1: `w` is an observed continuation of `p` iff `p ++ w` was observed. -/
theorem mem_observedContinuations {S : Finset (List σ)} {p w : List σ} :
    w ∈ observedContinuations S p ↔ p ++ w ∈ S := by
  unfold observedContinuations
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨u, ⟨hu, v, rfl⟩, rfl⟩
    simpa using hu
  · intro h
    exact ⟨p ++ w, ⟨h, List.prefix_append _ _⟩, by simp⟩

/-- P2: observed continuations are monotone in the sample. -/
theorem observedContinuations_mono {S S' : Finset (List σ)} (h : S ⊆ S') (p : List σ) :
    observedContinuations S p ⊆ observedContinuations S' p := by
  intro w hw
  rw [mem_observedContinuations] at hw ⊢
  exact h hw

/-- P3: one more observation adds at most one continuation. -/
theorem observedContinuations_insert_card_le (S : Finset (List σ)) (x p : List σ) :
    (observedContinuations (insert x S) p).card ≤ (observedContinuations S p).card + 1 := by
  have hsub : observedContinuations (insert x S) p ⊆
      insert (x.drop p.length) (observedContinuations S p) := by
    intro w hw
    rw [mem_observedContinuations, Finset.mem_insert] at hw
    rw [Finset.mem_insert, mem_observedContinuations]
    rcases hw with h | h
    · left
      rw [← h]
      simp
    · exact Or.inr h
  exact (Finset.card_le_card hsub).trans
    (by convert Finset.card_insert_le (x.drop p.length) (observedContinuations S p))

/-- P4: the number of observed continuations passes through every value. -/
theorem exists_observedContinuations_card_eq_of_le {stream : Generic.Stream (List σ)} {p : List σ}
    {t k : ℕ} (hk : k ≤ (observedContinuations (Generic.sample stream t) p).card) :
    ∃ r ≤ t, (observedContinuations (Generic.sample stream r) p).card = k := by
  set f : ℕ → ℕ := fun r => (observedContinuations (Generic.sample stream r) p).card with hf
  have h0 : f 0 = 0 := by
    simp only [hf, Finset.card_eq_zero]
    ext w
    simp [mem_observedContinuations, Generic.mem_sample_iff]
  have hstep : ∀ r, f (r + 1) ≤ f r + 1 := by
    intro r
    have hsub : Generic.sample stream (r + 1) ⊆ insert (stream r) (Generic.sample stream r) := by
      intro x hx
      obtain ⟨u, hu, rfl⟩ := Generic.mem_sample_iff.mp hx
      rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu | rfl
      · have : stream u ∈ Generic.sample stream r := Generic.mem_sample_iff.mpr ⟨u, hu, rfl⟩
        simp [this]
      · simp
    exact (Finset.card_le_card (observedContinuations_mono hsub p)).trans
      (observedContinuations_insert_card_le _ _ _)
  change k ≤ f t at hk
  change ∃ r ≤ t, f r = k
  induction t with
  | zero => exact ⟨0, le_rfl, by omega⟩
  | succ t ih =>
    by_cases hkt : k ≤ f t
    · obtain ⟨r, hr, hrk⟩ := ih hkt
      exact ⟨r, hr.trans (Nat.le_succ t), hrk⟩
    · have := hstep t
      exact ⟨t + 1, le_rfl, by omega⟩

/-- P5: observed continuations of a stream inside `K` lie in `K^p`. -/
theorem observedContinuations_subset_quotient {stream : Generic.Stream (List σ)} {K : Set (List σ)}
    (hK : Generic.StreamIn stream K) (p : List σ) (t : ℕ) :
    (↑(observedContinuations (Generic.sample stream t) p) : Set (List σ)) ⊆ quotient K p := by
  intro x hx
  have hx' := mem_observedContinuations.mp (Finset.mem_coe.mp hx)
  obtain ⟨u, -, hu⟩ := Generic.mem_sample_iff.mp hx'
  exact hK ⟨u, hu⟩

/-- P6: thresholds for every quotient collection give a prompted threshold
(Theorem 4 without its unused hypotheses). -/
theorem promptedMGeneratable_of_quotient (C : Set (Set (List σ))) (P : Set (List σ)) (m : ℕ)
    (hm : ∀ p ∈ P, MGeneratable (quotientClass C p) m) : PromptedMGeneratable C P m := by
  have hG : ∀ p, ∃ G : Finset (List σ) → List σ, p ∈ P → ∀ L ∈ quotientClass C p,
      ∀ X : Finset (List σ), (X : Set (List σ)) ⊆ L → m ≤ X.card → G X ∈ L \ (X : Set _) := by
    intro p
    by_cases hp : p ∈ P
    · obtain ⟨G, hG⟩ := hm p hp
      exact ⟨G, fun _ => hG⟩
    · exact ⟨fun _ => [], fun h => absurd h hp⟩
  choose Gp hGp using hG
  refine ⟨fun t xs p => Gp p (observedContinuations (Generic.sequenceSample xs) p), ?_⟩
  intro p hp K hK stream hs t ht s hts
  have hout : promptedOutput
      (fun t xs p => Gp p (observedContinuations (Generic.sequenceSample xs) p)) stream s p =
      Gp p (observedContinuations (Generic.sample stream s) p) := by
    simp only [promptedOutput, Generic.sequenceSample_prefix]
  rw [hout]
  have hX : (↑(observedContinuations (Generic.sample stream s) p) : Set (List σ)) ⊆
      quotient K p :=
    observedContinuations_subset_quotient (Generic.streamIn_of_presents hs) p s
  have hc : m ≤ (observedContinuations (Generic.sample stream s) p).card :=
    ht ▸ Finset.card_le_card (observedContinuations_mono (Generic.sample_mono hts) p)
  have := hGp p hp (quotient K p) ⟨K, hK, rfl⟩ _ hX hc
  exact ⟨this.1, fun h => this.2 (mem_observedContinuations.mpr h)⟩

/-- P7: a prompted threshold is a threshold for each quotient collection. -/
theorem mGeneratable_quotientClass_of_prompted [Countable σ] {C : Set (Set (List σ))}
    {P : Set (List σ)} {m : ℕ} (h : PromptedMGeneratable C P m) {p : List σ} (hp : p ∈ P)
    (hne : ∀ L ∈ C, (quotient L p).Nonempty) : MGeneratable (quotientClass C p) m := by
  obtain ⟨G, hG⟩ := h
  refine ⟨fun X => G (X.toList.map (p ++ ·)).length (X.toList.map (p ++ ·)).get p, ?_⟩
  rintro _ ⟨L, hL, rfl⟩ X hX hm
  have hl : ∀ x ∈ X.toList.map (p ++ ·), x ∈ L := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact hX (Finset.mem_toList.mp hy)
  obtain ⟨y, hy⟩ := hne L hL
  obtain ⟨stream, hpres, hpre, hsam⟩ := exists_presents_list _ hl ⟨_, hy⟩
  have hobs : observedContinuations
      (Generic.sample stream (X.toList.map (p ++ ·)).length) p = X := by
    ext w
    rw [mem_observedContinuations, hsam]
    simp
  obtain ⟨r, hr, hrc⟩ := exists_observedContinuations_card_eq_of_le
    (stream := stream) (p := p) (t := (X.toList.map (p ++ ·)).length) (k := m)
    (by rw [hobs]; exact hm)
  have hc := hG p hp L hL stream hpres r hrc _ hr
  have hout : promptedOutput G stream (X.toList.map (p ++ ·)).length p =
      G (X.toList.map (p ++ ·)).length (X.toList.map (p ++ ·)).get p := by
    simp only [promptedOutput]
    rw [hpre]
  rw [hout] at hc
  refine ⟨hc.1, fun hmem => hc.2 ?_⟩
  rw [hsam, List.mem_map]
  exact ⟨_, Finset.mem_toList.mpr hmem, rfl⟩

/-- P8: the quotient collection of a finite collection is the image finset. -/
theorem quotientClass_coe_finset (F : Finset (Set (List σ))) (p : List σ) :
    quotientClass (F : Set (Set (List σ))) p = ↑(F.image fun L => quotient L p) := by
  ext L
  simp [quotientClass]

/-- P9 (helper): prefixing with `p` and then taking the quotient by `p`. -/
theorem quotient_prefix_image (L : Set (List σ)) (p : List σ) :
    quotient ((p ++ ·) '' L) p = L := by
  ext w
  change p ++ w ∈ (p ++ ·) '' L ↔ w ∈ L
  constructor
  · rintro ⟨v, hv, he⟩
    rw [List.append_cancel_left he] at hv
    exact hv
  · intro h
    exact ⟨w, h, rfl⟩

/-- P9: prefixing with `p` and then taking the quotient by `p` is the identity. -/
theorem quotientClass_prefix_image (C : Set (Set (List σ))) (p : List σ) :
    quotientClass ((fun L => (p ++ ·) '' L) '' C) p = C := by
  ext L
  simp only [quotientClass, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨L', hL', rfl⟩, rfl⟩
    rw [quotient_prefix_image]
    exact hL'
  · intro hL
    exact ⟨_, ⟨L, hL, rfl⟩, quotient_prefix_image L p⟩

/-- P10 (Theorem 11, ⇒): a prompted generator with threshold `m` cannot face,
at a prompt of `P`, at least `m` observed continuations whose prompted
closure contains only observed continuations. -/
theorem not_promptedCore_subset_of_generator [Countable σ] {C : Set (Set (List σ))}
    (hC : ∀ L ∈ C, L.Nonempty) {P : Set (List σ)} {G : PromptedGenerator σ} {m : ℕ}
    (hG : IsPromptedUniformGeneratorAt G C P m) {p : List σ} (hp : p ∈ P)
    {K : Set (List σ)} (hK : K ∈ C) {stream : Generic.Stream (List σ)}
    (hs : Generic.Presents stream K) {t : ℕ}
    (ht : m ≤ (observedContinuations (Generic.sample stream t) p).card)
    (hcore : promptedCore C (Generic.sample stream t) p ⊆
      ↑(observedContinuations (Generic.sample stream t) p)) : False := by
  obtain ⟨t₀, ht₀, hcard⟩ := exists_observedContinuations_card_eq_of_le ht
  set a := promptedOutput G stream t p with ha
  have haS : p ++ a ∉ Generic.sample stream t := (hG p hp K hK stream hs t₀ hcard t ht₀).2
  have hacore : a ∉ promptedCore C (Generic.sample stream t) p := fun h =>
    haS (mem_observedContinuations.mp (hcore h))
  simp only [promptedCore, Set.mem_setOf_eq, not_forall] at hacore
  obtain ⟨L', hL', haL'⟩ := hacore
  obtain ⟨hL'C, hSL', -⟩ := hL'
  let xs : Fin t → List σ := fun i => stream i
  have hxs : ∀ i, xs i ∈ L' := fun i =>
    hSL' (Generic.mem_sample_iff.mpr ⟨i, i.isLt, rfl⟩)
  let stream' := Support.prefixThenPresentation xs L' hxs (hC L' hL'C)
  have hs' : Generic.Presents stream' L' := Support.prefixThenPresentation_presents _ _ _ _
  have hpre : ∀ i, i < t → stream' i = stream i := fun i hi =>
    Support.prefixThenPresentation_apply_of_lt _ _ _ _ hi
  have hsam : ∀ r, r ≤ t → Generic.sample stream' r = Generic.sample stream r := fun r hr =>
    Generic.sample_eq_of_eq_on_prefix fun n hn => hpre n (by omega)
  have hout : promptedOutput G stream' t p = a := by
    simp only [ha, promptedOutput]
    congr 1
    funext i
    exact hpre i i.isLt
  have := (hG p hp L' hL'C stream' hs' t₀ (by rw [hsam t₀ ht₀]; exact hcard) t ht₀).1
  rw [hout] at this
  exact haL' this

/-- P11 (Theorem 11, ⇐): if at every prompt of `P` the prompted closure keeps
a fresh continuation once `m ≥ 1` continuations are observed, outputting
such a continuation gives threshold `m`. -/
theorem promptedMGeneratable_of_core_not_subset (C : Set (Set (List σ))) (P : Set (List σ))
    (m : ℕ) (hm : 0 < m)
    (h : ∀ p ∈ P, ∀ K ∈ C, ∀ stream : Generic.Stream (List σ), Generic.Presents stream K →
      ∀ t, m ≤ (observedContinuations (Generic.sample stream t) p).card →
        ¬ promptedCore C (Generic.sample stream t) p ⊆
          ↑(observedContinuations (Generic.sample stream t) p)) :
    PromptedMGeneratable C P m := by
  let G : PromptedGenerator σ := fun t xs p =>
    if hne : (promptedCore C (Generic.sequenceSample xs) p \
        ↑(observedContinuations (Generic.sequenceSample xs) p)).Nonempty then hne.some else []
  refine ⟨G, fun p hp K hK stream hs t ht s hts => ?_⟩
  have hc : m ≤ (observedContinuations (Generic.sample stream s) p).card :=
    ht ▸ Finset.card_le_card (observedContinuations_mono (Generic.sample_mono hts) p)
  have hne : (promptedCore C (Generic.sample stream s) p \
      ↑(observedContinuations (Generic.sample stream s) p)).Nonempty :=
    Set.diff_nonempty.mpr (h p hp K hK stream hs s hc)
  have hout : promptedOutput G stream s p = hne.some := by
    simp only [promptedOutput, G, Generic.sequenceSample_prefix, dif_pos hne]
  rw [hout]
  have hKV : K ∈ promptedVersionSpace C (Generic.sample stream s) p := by
    refine ⟨hK, fun x hx => Generic.mem_language_of_mem_sample_of_presents hs hx, ?_⟩
    obtain ⟨w, hw⟩ := Finset.card_pos.mp
      (by omega : 0 < (observedContinuations (Generic.sample stream s) p).card)
    exact ⟨w, Generic.mem_language_of_mem_sample_of_presents hs (mem_observedContinuations.mp hw)⟩
  exact ⟨hne.some_mem.1 K hKV, fun hmem => hne.some_mem.2 (mem_observedContinuations.mpr hmem)⟩

end GenLimit.SampleComplexityNPF.Proofs
