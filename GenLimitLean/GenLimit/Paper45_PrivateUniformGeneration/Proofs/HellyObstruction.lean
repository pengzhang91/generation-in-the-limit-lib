import GenLimit.Paper45_PrivateUniformGeneration.Proofs.Trees
import GenLimit.Paper45_PrivateUniformGeneration.Proofs.PrivacyTools

/-!
# The Helly obstruction (Lemma 6.5)

Wang and Ye (arXiv:2611.00797v1), Section 6.1, pp. 21–23. Suppose
`h_fin(C∞∩) > n`, witnessed by `F ⊆ C∞∩` with finite intersection whose
subfamilies of at most `n` members all have infinite intersection.

* If some finite subfamily has finite intersection, a minimal one has at least
  `n + 1` members, and privacy contradicts accuracy directly
  (`helly_case_finite`).
* Otherwise a decreasing chain `B₀ ⊇ … ⊇ B_N` in `C∞∩` turns the generator
  into an interior-point mechanism on `[N]^n` with accuracy `1 - η`
  (`helly_case_infinite`), which Lemma 6.4 rules out.
-/

namespace GenLimit.PrivateUniformGeneration

open MeasureTheory GenLimit.Generic
open scoped ENNReal

universe u

variable {X : Type u}

open Classical in
/-- HO1. A finite subfamily with finite intersection can be shrunk to a
minimal one: removing any member makes the intersection infinite. It has at
least two members because members of `C∞∩` are infinite. -/
theorem exists_minimal_finite_subfamily {C F : Set (Set X)} (hF : F ⊆ infClosure C)
    (h : ∃ G : Finset (Set X), (↑G : Set (Set X)) ⊆ F ∧ G.Nonempty ∧
      (⋂₀ (↑G : Set (Set X))).Finite) :
    ∃ G : Finset (Set X), (↑G : Set (Set X)) ⊆ F ∧ 2 ≤ G.card ∧
      (⋂₀ (↑G : Set (Set X))).Finite ∧
      ∀ K ∈ G, (⋂₀ (↑(G.erase K) : Set (Set X))).Infinite := by
  have hex : ∃ k, ∃ G : Finset (Set X), (↑G : Set (Set X)) ⊆ F ∧ G.Nonempty ∧
      (⋂₀ (↑G : Set (Set X))).Finite ∧ G.card = k := by
    obtain ⟨G, h1, h2, h3⟩ := h
    exact ⟨G.card, G, h1, h2, h3, rfl⟩
  obtain ⟨G, hGF, hGne, hGfin, hGk⟩ := Nat.find_spec hex
  have hmin : ∀ G' : Finset (Set X), (↑G' : Set (Set X)) ⊆ F → G'.Nonempty →
      (⋂₀ (↑G' : Set (Set X))).Finite → G.card ≤ G'.card := by
    intro G' h1 h2 h3
    rw [hGk]
    exact Nat.find_min' hex ⟨G', h1, h2, h3, rfl⟩
  have h2 : 2 ≤ G.card := by
    by_contra hlt
    have h1 : G.card = 1 := by
      have := Finset.card_pos.2 hGne
      omega
    obtain ⟨K, rfl⟩ := Finset.card_eq_one.1 h1
    simp only [Finset.coe_singleton, Set.sInter_singleton] at hGfin
    exact infinite_of_mem_infClosure (hF (hGF (by simp))) hGfin
  refine ⟨G, hGF, h2, hGfin, fun K hK hfinK => ?_⟩
  have hne' : (G.erase K).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hK]
    omega
  have := hmin (G.erase K) (fun L hL => hGF (Finset.mem_of_mem_erase hL)) hne' hfinK
  rw [Finset.card_erase_of_mem hK] at this
  omega

/-- Lemma 6.2 for a member `K` of `C∞∩` containing the sample: the output is almost
surely an infinite subset of `K`. -/
theorem law_infinite_subset_eq_one [Countable X] {C : LanguageClass X} {n : ℕ}
    {A : SetMechanism X n} (hA : IsUniformGenerator C n A) {K : Set X} (hK : K ∈ infClosure C)
    {S : Fin n → X} (hinj : Function.Injective S) (hSK : Set.range S ⊆ K) :
    A.law S {Z | Z.Infinite ∧ Z ⊆ K} = 1 := by
  have hK' := hK
  obtain ⟨F, hFC, ⟨L, hLF⟩, hFK, -⟩ := hK'
  have hKL : K ⊆ L := by
    rw [← hFK]
    exact Set.sInter_subset_of_mem hLF
  have h1 := uniformGenerator_ae_commonCore hA (hFC hLF) hinj (hSK.trans hKL)
  have hsub : commonCore C (sequenceSample S) ⊆ K :=
    commonCore_subset_of_mem_infClosure' hK (by rw [coe_sequenceSample]; exact hSK)
  haveI := A.prob S
  refine le_antisymm prob_le_one ?_
  calc (1 : ℝ≥0∞) = A.law S {Z | Z.Infinite ∧ Z ⊆ commonCore C (sequenceSample S)} := h1.symm
    _ ≤ A.law S {Z | Z.Infinite ∧ Z ⊆ K} := measure_mono fun Z hZ => ⟨hZ.1, hZ.2.trans hsub⟩

/-- The output almost surely stays inside a member of `C∞∩` containing the sample. -/
theorem law_not_subset_eq_zero [Countable X] {C : LanguageClass X} {n : ℕ}
    {A : SetMechanism X n} (hA : IsUniformGenerator C n A) {K : Set X} (hK : K ∈ infClosure C)
    {S : Fin n → X} (hinj : Function.Injective S) (hSK : Set.range S ⊆ K) :
    A.law S {Z | ¬ Z ⊆ K} = 0 := by
  haveI := A.prob S
  have h := law_infinite_subset_eq_one hA hK hinj hSK
  have hc : A.law S {Z | Z.Infinite ∧ Z ⊆ K}ᶜ = 0 :=
    (prob_compl_eq_zero_iff (measurableSet_infinite_subset K)).2 h
  refine measure_mono_null ?_ hc
  intro Z hZ hZ'
  exact hZ hZ'.2

/-- Every member of `C∞∩` lies in some language of `C`. -/
theorem exists_lang_of_mem_infClosure {C : LanguageClass X} {K : Set X}
    (hK : K ∈ infClosure C) : ∃ L ∈ C, K ⊆ L := by
  obtain ⟨F, hFC, ⟨L, hLF⟩, hFK, -⟩ := hK
  exact ⟨L, hFC hLF, by rw [← hFK]; exact Set.sInter_subset_of_mem hLF⟩

open Classical in
/-- HO2 (Lemma 6.5, first case). A minimal finite subfamily of `C∞∩` with
finite intersection and at least `n + 1` members is incompatible with an
`(ε, δ)`-private uniform generator with `δ < 1/n`. -/
theorem helly_case_finite [Countable X] {C : LanguageClass X} {n : ℕ} (hn : 1 ≤ n)
    {ε δ : ℝ} (hδ : δ < 1 / n) {A : SetMechanism X n} (hp : IsPrivate ε δ A)
    (hA : IsUniformGenerator C n A) {G : Finset (Set X)}
    (hG : (↑G : Set (Set X)) ⊆ infClosure C) (hcard : n + 1 ≤ G.card)
    (hfin : (⋂₀ (↑G : Set (Set X))).Finite)
    (hmin : ∀ K ∈ G, (⋂₀ (↑(G.erase K) : Set (Set X))).Infinite) : False := by
  let e : Fin (n + 1) → Set X := fun i => (G.equivFin.symm (Fin.castLE hcard i)).1
  have he_inj : Function.Injective e := by
    intro i j hij
    exact Fin.castLE_injective hcard (G.equivFin.symm.injective (Subtype.val_injective hij))
  have he_mem : ∀ i, e i ∈ G := fun i => (G.equivFin.symm _).2
  let P : Fin (n + 1) → Set X := fun i => ⋂₀ (↑(G.erase (e i)) : Set (Set X)) \ ⋂₀ ↑G
  have hPinf : ∀ i, (P i).Infinite := fun i => (hmin _ (he_mem i)).diff hfin
  have hPmem : ∀ i, ∀ x ∈ P i, ∀ K ∈ G, K ≠ e i → x ∈ K := by
    intro i x hx K hK hne
    exact Set.mem_sInter.1 hx.1 K (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, hK⟩))
  have hPnot : ∀ i, ∀ x ∈ P i, x ∉ e i := by
    intro i x hx hxi
    apply hx.2
    intro K hK
    by_cases hKe : K = e i
    · rw [hKe]
      exact hxi
    · exact hPmem i x hx K hK hKe
  choose pt hpt using fun i => (hPinf i).nonempty
  have hpt_in : ∀ i j, i ≠ j → pt i ∈ e j := fun i j hij =>
    hPmem i (pt i) (hpt i) (e j) (he_mem j) (fun h => hij (he_inj h).symm)
  have hpt_inj : Function.Injective pt := by
    intro i j hij
    by_contra hne
    apply hPnot i (pt i) (hpt i)
    rw [hij]
    exact hpt_in j i (Ne.symm hne)
  let S0 : Fin n → X := fun t => pt t.castSucc
  let g : Fin n → Fin n → Fin (n + 1) := fun t i => if i = t then Fin.last n else i.castSucc
  have hg_inj : ∀ t, Function.Injective (g t) := by
    intro t i j hij
    simp only [g] at hij
    split_ifs at hij with hi hj hj
    · rw [hi, hj]
    · exact absurd hij.symm (Fin.castSucc_lt_last j).ne
    · exact absurd hij (Fin.castSucc_lt_last i).ne
    · exact Fin.castSucc_injective _ hij
  let St : Fin n → Fin n → X := fun t => pt ∘ g t
  have hS0inj : Function.Injective S0 := hpt_inj.comp (Fin.castSucc_injective n)
  have hStinj : ∀ t, Function.Injective (St t) := fun t => hpt_inj.comp (hg_inj t)
  have hnb : ∀ t, Privacy.Neighbors S0 (St t) := by
    intro t
    refine ⟨t, fun i hi => ?_⟩
    simp only [S0, St, Function.comp, g, if_neg hi]
  have hSt_sub : ∀ t, Set.range (St t) ⊆ e t.castSucc := by
    rintro t _ ⟨i, rfl⟩
    apply hpt_in
    simp only [g]
    split_ifs with hi
    · exact (Fin.castSucc_lt_last t).ne'
    · exact fun h => hi (Fin.castSucc_injective _ h)
  have hS0_sub : ∀ K ∈ G, (∀ t : Fin n, K ≠ e t.castSucc) → Set.range S0 ⊆ K := by
    rintro K hK hKne _ ⟨i, rfl⟩
    exact hPmem _ _ (hpt _) K hK (hKne i)
  have hzero : ∀ t : Fin n, A.law (St t) {Z | ¬ Z ⊆ e t.castSucc} = 0 := fun t =>
    law_not_subset_eq_zero hA (hG (he_mem _)) (hStinj t) (hSt_sub t)
  have hle : ∀ t : Fin n, A.law S0 {Z | ¬ Z ⊆ e t.castSucc} ≤ ENNReal.ofReal δ := by
    intro t
    have := hp S0 (St t) (hnb t) {Z | ¬ Z ⊆ e t.castSucc}
      (measurableSet_setOf_subset (e t.castSucc)).compl
    rwa [hzero t, mul_zero, zero_add] at this
  obtain ⟨L, hL, hlastL⟩ := exists_lang_of_mem_infClosure (hG (he_mem (Fin.last n)))
  have hS0last : Set.range S0 ⊆ e (Fin.last n) := by
    rintro _ ⟨i, rfl⟩
    exact hpt_in _ _ (Fin.castSucc_lt_last i).ne
  have hcc := uniformGenerator_ae_commonCore hA hL hS0inj (hS0last.trans hlastL)
  have hcover : {Z | Z.Infinite ∧ Z ⊆ commonCore C (sequenceSample S0)} ⊆
      ⋃ t : Fin n, {Z : Set X | ¬ Z ⊆ e t.castSucc} := by
    rintro Z ⟨hZinf, hZcc⟩
    rw [Set.mem_iUnion]
    by_contra hall
    push_neg at hall
    simp only [Set.mem_setOf_eq, not_not] at hall
    apply hZinf
    apply hfin.subset
    intro x hx
    rw [Set.mem_sInter]
    intro K hK
    by_cases hKe : ∃ t : Fin n, K = e t.castSucc
    · obtain ⟨t, rfl⟩ := hKe
      exact hall t hx
    · push_neg at hKe
      exact commonCore_subset_of_mem_infClosure' (hG hK)
        (by rw [coe_sequenceSample]; exact hS0_sub K hK hKe) (hZcc hx)
  have h1 : (1 : ℝ≥0∞) ≤ ∑ t : Fin n, A.law S0 {Z | ¬ Z ⊆ e t.castSucc} :=
    calc (1 : ℝ≥0∞) = A.law S0 {Z | Z.Infinite ∧ Z ⊆ commonCore C (sequenceSample S0)} :=
          hcc.symm
      _ ≤ A.law S0 (⋃ t : Fin n, {Z : Set X | ¬ Z ⊆ e t.castSucc}) := measure_mono hcover
      _ ≤ ∑ t : Fin n, A.law S0 {Z | ¬ Z ⊆ e t.castSucc} := measure_iUnion_fintype_le _ _
  have h2 : ∑ t : Fin n, A.law S0 {Z | ¬ Z ⊆ e t.castSucc} ≤ (n : ℝ≥0∞) * ENNReal.ofReal δ := by
    calc ∑ t : Fin n, A.law S0 {Z | ¬ Z ⊆ e t.castSucc} ≤ ∑ _t : Fin n, ENNReal.ofReal δ :=
          Finset.sum_le_sum fun t _ => hle t
      _ = (n : ℝ≥0∞) * ENNReal.ofReal δ := by simp
  have h3 : (n : ℝ≥0∞) * ENNReal.ofReal δ < 1 := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    apply ENNReal.ofReal_lt_one.2
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [lt_div_iff₀ hn'] at hδ
    linarith
  exact absurd (h1.trans h2) (not_le.2 h3)

open Filter Topology in
/-- HO3 (Lemma 6.5, second case). If every finite subfamily of `F ⊆ C∞∩`
has infinite intersection but `⋂ F` is finite, an `(ε, δ)`-private uniform
generator yields, for every `N ≥ 2` and `η > 0`, an `(ε, δ)`-private
interior-point mechanism on `[N]^n` with accuracy at least `1 - η`. -/
theorem helly_case_infinite [Countable X] {C : LanguageClass X} {n : ℕ} (hn : 1 ≤ n)
    {ε δ : ℝ} {A : SetMechanism X n} (hp : IsPrivate ε δ A) (hA : IsUniformGenerator C n A)
    {F : Set (Set X)} (hF : F ⊆ infClosure C) (hne : F.Nonempty) (hfin : (⋂₀ F).Finite)
    (hsub : ∀ G : Finset (Set X), (↑G : Set (Set X)) ⊆ F → G.Nonempty →
      (⋂₀ (↑G : Set (Set X))).Infinite)
    {N : ℕ} (hN : 2 ≤ N) {η : ℝ} (hη : 0 < η) :
    ∃ M : FinMechanism n N, M.IsPrivate ε δ ∧ ∀ y, 1 - η ≤ interiorProb M y := by
  classical
  obtain ⟨B0, hB0⟩ := hne
  have hB0i : B0 ∈ infClosure C := hF hB0
  obtain ⟨L0, hL0, hB0L0⟩ := exists_lang_of_mem_infClosure hB0i
  have hUne : ((⋂₀ F)ᶜ).Nonempty := by
    obtain ⟨x, hx⟩ := ((infinite_of_mem_infClosure hB0i).diff hfin).nonempty
    exact ⟨x, hx.2⟩
  obtain ⟨z, hz⟩ := (Set.to_countable ((⋂₀ F)ᶜ)).exists_eq_range hUne
  have hφ : ∀ j, ∃ K ∈ F, z j ∉ K := by
    intro j
    have hj : z j ∈ (⋂₀ F)ᶜ := by rw [hz]; exact ⟨j, rfl⟩
    by_contra hall
    push_neg at hall
    exact hj (Set.mem_sInter.2 hall)
  choose φ hφF hφz using hφ
  let GD : ℕ → Finset (Set X) := fun q => insert B0 ((Finset.range q).image φ)
  let D : ℕ → Set X := fun q => ⋂₀ (↑(GD q) : Set (Set X))
  have hGD : ∀ q, (↑(GD q) : Set (Set X)) ⊆ F := by
    intro q K hK
    rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_image] at hK
    rcases hK with rfl | ⟨j, -, rfl⟩
    · exact hB0
    · exact hφF j
  have hDinf : ∀ q, (D q).Infinite := fun q => hsub _ (hGD q) (Finset.insert_nonempty _ _)
  have hDmem : ∀ q, D q ∈ infClosure C := fun q =>
    sInter_mem_infClosure' ((hGD q).trans hF) (Finset.coe_nonempty.2 (Finset.insert_nonempty _ _))
      (hDinf q)
  have hDanti : Antitone D := by
    intro q q' hqq'
    apply Set.sInter_subset_sInter
    intro K hK
    rw [Finset.mem_coe] at hK ⊢
    exact Finset.insert_subset_insert _
      (Finset.image_subset_image (Finset.range_mono hqq')) hK
  have hDB0 : ∀ q, D q ⊆ B0 := fun q =>
    Set.sInter_subset_of_mem (Finset.mem_coe.2 (Finset.mem_insert_self _ _))
  have hDz : ∀ q j, j < q → z j ∉ D q := by
    intro q j hj hzj
    exact hφz j (Set.mem_sInter.1 hzj (φ j) (Finset.mem_coe.2 (Finset.mem_insert_of_mem
      (Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, rfl⟩))))
  have hDinter : ∀ x, (∀ q, x ∈ D q) → x ∈ ⋂₀ F := by
    intro x hx
    by_contra hxF
    have : x ∈ Set.range z := by rw [← hz]; exact hxF
    obtain ⟨j, rfl⟩ := this
    exact hDz (j + 1) j (by omega) (hx (j + 1))
  have hpts : ∀ q, ∃ p : Fin n → X, Function.Injective p ∧ ∀ t, p t ∈ D q ∧ p t ∉ ⋂₀ F := by
    intro q
    let e := ((hDinf q).diff hfin).natEmbedding
    refine ⟨fun t => (e t.val).1, fun t t' h => Fin.ext (e.injective (Subtype.val_injective h)),
      fun t => (e t.val).2⟩
  choose pts hpts_inj hpts_mem using hpts
  -- the limit along `q`
  have hlim : ∀ S : Fin n → X, Function.Injective S → Set.range S ⊆ B0 →
      ∀ᶠ q in atTop, A.law S {Z | Z ⊆ D q} ≤ ENNReal.ofReal η := by
    intro S hinj hSB
    haveI := A.prob S
    have hinf1 : A.law S {Z | Z.Infinite} = 1 := by
      refine le_antisymm prob_le_one ?_
      rw [← hA L0 hL0 S hinj (hSB.trans hB0L0)]
      exact measure_mono fun Z hZ => hZ.1
    have ht := tendsto_measure_iInter_atTop (μ := A.law S) (s := fun q => {Z : Set X | Z ⊆ D q})
      (fun q => (measurableSet_setOf_subset _).nullMeasurableSet)
      (fun q q' hqq' Z hZ => show Z ⊆ D q from Set.Subset.trans hZ (hDanti hqq'))
      ⟨0, measure_ne_top _ _⟩
    have h0 : A.law S (⋂ q, {Z : Set X | Z ⊆ D q}) = 0 := by
      have hc : A.law S {Z : Set X | Z.Infinite}ᶜ = 0 :=
        (prob_compl_eq_zero_iff MeasurableSet.setOf_infinite).2 hinf1
      refine measure_mono_null ?_ hc
      intro Z hZ hZinf
      apply hZinf
      apply hfin.subset
      intro x hx
      exact hDinter x fun q => Set.mem_iInter.1 hZ q hx
    rw [h0] at ht
    exact ((tendsto_order.1 ht).2 _ (ENNReal.ofReal_pos.2 hη)).mono fun q hq => hq.le
  have hev : ∀ q : ℕ, ∀ᶠ q' in atTop, q < q' ∧
      (∀ c : Fin (q + 1) × Fin n, ∃ j < q', z j = pts c.1.val c.2) ∧
      ∀ c : Fin n → Fin (q + 1) × Fin n,
        Function.Injective (fun t => pts (c t).1.val (c t).2) →
        A.law (fun t => pts (c t).1.val (c t).2) {Z | Z ⊆ D q'} ≤ ENNReal.ofReal η := by
    intro q
    refine (eventually_gt_atTop q).and ((eventually_all.2 fun c => ?_).and
      (eventually_all.2 fun c => ?_))
    · have hmem : pts c.1.val c.2 ∈ Set.range z := by
        rw [← hz]
        exact (hpts_mem _ _).2
      obtain ⟨j, hj⟩ := hmem
      exact (eventually_gt_atTop j).mono fun q' hq' => ⟨j, hq', hj⟩
    · by_cases hinj : Function.Injective (fun t => pts (c t).1.val (c t).2)
      · refine (hlim _ hinj ?_).mono fun q' hq' _ => hq'
        rintro _ ⟨t, rfl⟩
        exact hDB0 _ (hpts_mem _ _).1
      · exact Eventually.of_forall fun q' h => absurd h hinj
  choose Φ hΦ using fun q => (hev q).exists
  let Q : ℕ → ℕ := fun i => Φ^[i] 0
  have hQsucc : ∀ i, Q (i + 1) = Φ (Q i) := fun i => Function.iterate_succ_apply' Φ i 0
  have hQmono : StrictMono Q := strictMono_nat_of_lt_succ fun i => by
    rw [hQsucc]
    exact (hΦ (Q i)).1
  -- points at different levels are distinct
  have hne_lvl : ∀ i i' : ℕ, i < i' → ∀ t t', pts (Q i) t ≠ pts (Q i') t' := by
    intro i i' hii' t t' heq
    obtain ⟨j, hj, hzj⟩ := (hΦ (Q i)).2.1 (⟨Q i, Nat.lt_succ_self _⟩, t)
    have hle : Φ (Q i) ≤ Q i' := by
      rw [← hQsucc]
      exact hQmono.monotone (by omega)
    apply hDz (Q i') j (by omega)
    rw [hzj, heq]
    exact (hpts_mem _ _).1
  -- the encoding
  let S : (Fin n → Fin N) → Fin n → X := fun y t => pts (Q (y t).val) t
  have hSinj : ∀ y, Function.Injective (S y) := by
    intro y t t' h
    simp only [S] at h
    rcases lt_trichotomy (y t).val (y t').val with hlt | heq | hgt
    · exact absurd h (hne_lvl _ _ hlt t t')
    · rw [heq] at h
      exact hpts_inj _ h
    · exact absurd h.symm (hne_lvl _ _ hgt t' t)
  have hSnb : ∀ y y' : Fin n → Fin N, Privacy.Neighbors y y' → Privacy.Neighbors (S y) (S y') := by
    rintro y y' ⟨j, hj⟩
    exact ⟨j, fun i hi => by simp only [S, hj i hi]⟩
  -- the output map
  let P : Set X → ℕ → Prop := fun Z j => N ≤ j + 1 ∨ ¬ Z ⊆ D (Q (j + 1))
  have hPex : ∀ Z, ∃ j, P Z j := fun Z => ⟨N, Or.inl (by omega)⟩
  have hfind_lt : ∀ Z, Nat.find (hPex Z) < N := by
    intro Z
    have := Nat.find_min' (hPex Z) (show P Z (N - 1) from Or.inl (by omega))
    omega
  let fM : Set X → Fin N := fun Z => ⟨Nat.find (hPex Z), hfind_lt Z⟩
  have hPmeas : ∀ j, MeasurableSet {Z : Set X | P Z j} := fun j =>
    (MeasurableSet.const _).union (measurableSet_setOf_subset _).compl
  have hfM : Measurable fM := by
    apply measurable_to_countable'
    intro i
    have : fM ⁻¹' {i} = {Z | P Z i.val} ∩ ⋂ j ∈ Finset.range i.val, {Z | ¬ P Z j} := by
      ext Z
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_setOf_eq,
        Set.mem_iInter, Finset.mem_range, fM, Fin.ext_iff]
      exact Nat.find_eq_iff (hPex Z)
    rw [this]
    exact (hPmeas _).inter (Finset.measurableSet_biInter _ fun j _ => (hPmeas j).compl)
  refine ⟨⟨fun y => (A.law (S y)).map fM, fun y => by
    haveI := A.prob (S y)
    exact Measure.isProbabilityMeasure_map hfM.aemeasurable⟩, ?_, ?_⟩
  · exact dp_map (dp_comp hp S hSnb) hfM
  · intro y
    haveI := A.prob (S y)
    obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ y
      (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩)
    obtain ⟨i1, -, hi1⟩ := Finset.exists_max_image Finset.univ y
      (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩)
    set G := fM ⁻¹' {r | InteriorAt y r} with hG
    have hGm : MeasurableSet G := hfM (MeasurableSet.of_discrete)
    -- the low event
    have hSm : Set.range (S y) ⊆ D (Q (y i0).val) := by
      rintro _ ⟨t, rfl⟩
      exact hDanti (hQmono.monotone (hi0 t (Finset.mem_univ _))) (hpts_mem _ _).1
    have hlow := law_not_subset_eq_zero hA (hDmem _) (hSinj y) hSm
    -- the high event
    have hhigh : A.law (S y) {Z | Z ⊆ D (Q ((y i1).val + 1))} ≤ ENNReal.ofReal η := by
      rw [hQsucc]
      let c : Fin n → Fin (Q (y i1).val + 1) × Fin n := fun t =>
        (⟨Q (y t).val, Nat.lt_succ_of_le (hQmono.monotone (hi1 t (Finset.mem_univ _)))⟩, t)
      exact (hΦ (Q (y i1).val)).2.2 c (hSinj y)
    have hcomp : Gᶜ ⊆ {Z | ¬ Z ⊆ D (Q (y i0).val)} ∪ {Z | Z ⊆ D (Q ((y i1).val + 1))} := by
      intro Z hZ
      by_contra hcon
      rw [Set.mem_union, not_or, Set.mem_setOf_eq, Set.mem_setOf_eq, not_not] at hcon
      apply hZ
      show InteriorAt y (fM Z)
      refine ⟨⟨i0, ?_⟩, ⟨i1, ?_⟩⟩
      · show (y i0).val ≤ Nat.find (hPex Z)
        rw [Nat.le_find_iff]
        intro j hj hPj
        rcases hPj with h | h
        · have := (y i0).isLt
          omega
        · exact h (hcon.1.trans (hDanti (hQmono.monotone (by omega))))
      · show Nat.find (hPex Z) ≤ (y i1).val
        exact Nat.find_min' (hPex Z) (Or.inr hcon.2)
    have hGc : A.law (S y) Gᶜ ≤ ENNReal.ofReal η :=
      calc A.law (S y) Gᶜ ≤ A.law (S y) ({Z | ¬ Z ⊆ D (Q (y i0).val)} ∪
            {Z | Z ⊆ D (Q ((y i1).val + 1))}) := measure_mono hcomp
        _ ≤ A.law (S y) {Z | ¬ Z ⊆ D (Q (y i0).val)} +
            A.law (S y) {Z | Z ⊆ D (Q ((y i1).val + 1))} := measure_union_le _ _
        _ ≤ ENNReal.ofReal η := by rw [hlow, zero_add]; exact hhigh
    have hreal : (A.law (S y)).real Gᶜ ≤ η := ENNReal.toReal_le_of_le_ofReal hη.le hGc
    have hsum := measureReal_add_measureReal_compl (μ := A.law (S y)) hGm
    rw [measureReal_univ_eq_one] at hsum
    show 1 - η ≤ ((A.law (S y)).map fM).real {r | InteriorAt y r}
    rw [map_measureReal_apply hfM (MeasurableSet.of_discrete)]
    linarith

/-- HO4. Failure of the Helly property at `n` gives the witness family. -/
theorem exists_family_of_not_hellyAtMost {C : Set (Set X)} {n : ℕ}
    (h : ¬ HellyAtMost C n) :
    ∃ F ⊆ C, F.Nonempty ∧ (⋂₀ F).Finite ∧
      ∀ G ⊆ F, G.Nonempty → G.encard ≤ n → (⋂₀ G).Infinite := by
  unfold HellyAtMost at h
  push_neg at h
  obtain ⟨F, hF, hne, hfin, hG⟩ := h
  exact ⟨F, hF, hne, hfin, fun G hGF hGne hGc hGfin => hG G hGF hGne hGc hGfin⟩

end GenLimit.PrivateUniformGeneration
