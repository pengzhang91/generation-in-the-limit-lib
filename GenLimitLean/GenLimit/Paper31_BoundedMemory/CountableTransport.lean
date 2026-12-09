import GenLimit.Paper31_BoundedMemory.RankedUniverse
import GenLimit.Paper31_BoundedMemory.ZeroDensityPartition
import GenLimit.Paper31_BoundedMemory.IncrementalElementCoding

/-!
# Countable universes and the fixed ambient order (Section 4, Appendix A.2)

Source: Jon Kleinberg, Anay Mehrotra, Amin Saberi, and Grigoris Velegkas,
*On Language Generation in the Limit with Bounded Memory*,
arXiv:2605.30324v1, Lemmas 4.3, 4.4, 4.7, 4.8, 4.12 and A.3.

As in `RankedUniverse`, a countable universe `α` with its canonical ordering
is given by the rank map `e : α ≃ ℕ`.  A target `K ⊆ α` inherits the order of
the ranks `e '' K`, and the density of an output `S ⊆ α` is the density of
`e '' S` in that order.

* Lemmas 4.3, 4.4, 4.8 and A.3 are transported from their natural-number
  statements to every enumerated universe.
* Lemmas 4.7 and 4.12 are restated for the fixed ambient order: the hard
  family is renamed so that the order chosen by the construction becomes the
  order inherited from the universe.  This order is fixed before the family.
-/

namespace GenLimit.BoundedMemory.RankedUniverse

open Set Function Filter KleinbergWei

variable {α β : Type*}

/-! ## Renaming presentations and generators -/

theorem presents_map (e : α ≃ β) {s : ℕ → α} {K : Set α}
    (h : Generic.Presents s K) : Generic.Presents (e ∘ s) (e '' K) :=
  (Set.range_comp _ _).trans (congrArg _ h)

theorem presents_symm_map (e : α ≃ β) {s : ℕ → β} {K : Set α}
    (h : Generic.Presents s (e '' K)) : Generic.Presents (e.symm ∘ s) K := by
  have := presents_map e.symm h
  rwa [e.symm_image_image] at this

theorem finitelyRepeating_map (e : α ≃ β) {s : ℕ → α}
    (h : FinitelyRepeating s) : FinitelyRepeating (e ∘ s) := by
  intro x
  simpa [Function.comp_def, Equiv.apply_eq_iff_eq_symm_apply] using h (e.symm x)

theorem setRule_validSetOutput (e : α ≃ β) {G : MemorylessSetGenerator α}
    {K : Set α} {x : α} (h : ValidSetOutput G K x) :
    ValidSetOutput (setRule e G) (e '' K) (e x) := by
  refine ⟨?_, ?_⟩
  · simpa [setRule] using h.1.image e.injective.injOn
  · simpa [setRule] using h.2

/-- Renaming the alphabet preserves memoryless success on finitely repeating
presentations. -/
theorem setRule_finitelyRepeating {ι : Type*} (e : α ≃ β)
    {G : MemorylessSetGenerator α} {langs : ι → Set α}
    (hG : IsFinitelyRepeatingMemorylessGenerator G (Set.range langs)) :
    IsFinitelyRepeatingMemorylessGenerator (setRule e G)
      (Set.range fun i => e '' langs i) := by
  rintro _ ⟨i, rfl⟩ d hp hd
  obtain ⟨T, hT⟩ := hG _ ⟨i, rfl⟩ _ (presents_symm_map e hp)
    (finitelyRepeating_map e.symm hd)
  refine ⟨T, fun t ht => ?_⟩
  simpa using setRule_validSetOutput e (hT t ht)

/-- Memoryless success on one language under repetition-free presentations,
over any alphabet. -/
def RepetitionFreeOn (G : MemorylessSetGenerator α) (K : Set α) : Prop :=
  ∀ s : ℕ → α, Generic.Presents s K → Injective s →
    ∃ T, ∀ t, T ≤ t → ValidSetOutput G K (s t)

theorem repetitionFreeOn_nat_iff (G : MemorylessSetGenerator ℕ) (K : Set ℕ) :
    RepetitionFreeOn G K ↔ IsRepetitionFreeMemorylessGeneratorOn G K :=
  ⟨fun h s hp hs => h s hp hs, fun h s hp hs => h s hp hs⟩

theorem RepetitionFreeOn.map (e : α ≃ ℕ) {G : MemorylessSetGenerator α}
    {K : Set α} (h : RepetitionFreeOn G K) :
    IsRepetitionFreeMemorylessGeneratorOn (setRule e G) (e '' K) := by
  intro d hp hd
  obtain ⟨T, hT⟩ := h _ (presents_symm_map e hp) (e.symm.injective.comp hd)
  refine ⟨T, fun t ht => ?_⟩
  simpa using setRule_validSetOutput e (hT t ht)

/-- Renaming the alphabet preserves window success on repetition-free
presentations. -/
theorem windowRule_succeeds (e : α ≃ β) {W : ℕ} {G : WindowSetGenerator α W}
    {L : Set α} (h : IsRepetitionFreeWindowGeneratorOn G L) :
    IsRepetitionFreeWindowGeneratorOn (windowRule e G) (e '' L) := by
  intro d hd hp
  obtain ⟨T, hT⟩ := h (e.symm ∘ d) (e.symm.injective.comp hd) (presents_symm_map e hp)
  refine ⟨T, fun start hstart => ?_⟩
  have hv : G (windowAt (e.symm ∘ d) (e.symm.injective.comp hd) start W) ⊆ L :=
    hT start hstart
  change e '' G (windowAt (e.symm ∘ d) (e.symm.injective.comp hd) start W) ⊆ e '' L
  exact Set.image_mono hv

/-- An ordered family on the ranks, pulled back to the alphabet. -/
def Family.pull (e : α ≃ ℕ) {k : ℕ} (langs : Fin k → Set ℕ)
    (hinj : Injective langs) (hi : ∀ i, (langs i).Infinite) : Family α k where
  lang i := e.symm '' langs i
  distinct := (Set.image_injective.mpr e.symm.injective).comp hinj
  infinite i := (hi i).image e.symm.injective.injOn

theorem Family.pull_map_lang (e : α ≃ ℕ) {k : ℕ} (langs : Fin k → Set ℕ)
    (hinj : Injective langs) (hi : ∀ i, (langs i).Infinite) (i : Fin k) :
    ((Family.pull e langs hinj hi).map e).lang i = langs i :=
  e.image_symm_image (langs i)

/-! ## Lemma 4.4 on every enumerated universe -/

/-- Lemma 4.4 for a countably infinite subset of any enumerated universe and
any ordering of its ranks, in particular the inherited canonical one. -/
theorem zero_density_partition (e : α ≃ ℕ) (K : Set α) (O : OrderedLanguage)
    (hO : O.carrier = e '' K) (m : ℕ) (hm : 2 ≤ m) :
    ∃ pieces : Fin m → Set α,
      (∀ i j, i ≠ j → Disjoint (pieces i) (pieces j)) ∧
      (⋃ i, pieces i) = K ∧
      (∀ i, (pieces i).Infinite) ∧
      (∀ i, O.lowerDensity (e '' pieces i) = 0) := by
  obtain ⟨P, hdisj, hcover, hinf, hdens⟩ :=
    lemma_4_4_zero_lower_density_partition O m hm
  refine ⟨fun i => e ⁻¹' P i, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact (hdisj i j hij).preimage e
  · rw [← Set.preimage_iUnion, hcover, hO]
    exact e.preimage_image K
  · intro i
    exact (hinf i).preimage (fun y _ => e.surjective y)
  · intro i
    rw [e.image_preimage]
    exact hdens i

/-! ## Lemma 4.3 on every enumerated universe -/

/-- Lemma 4.3 for any enumerated universe and any ordering of the target's
ranks.  As in the natural-number statement, success is needed only on the
partition pieces. -/
theorem partition_lower_density_bound (e : α ≃ ℕ) {m : ℕ} (K : Set α)
    (O : OrderedLanguage) (hO : O.carrier = e '' K)
    (pieces : Fin (m + 1) → Set α)
    (hdisj : ∀ i j, i ≠ j → Disjoint (pieces i) (pieces j))
    (hcover : (⋃ i, pieces i) = K)
    (hinf : ∀ i, (pieces i).Infinite)
    (G : MemorylessSetGenerator α) (hG : ∀ i, RepetitionFreeOn G (pieces i))
    (s : ℕ → α) (hp : Generic.Presents s K) (hs : Injective s) :
    ∃ T, ∀ t, T ≤ t →
      O.lowerDensity (e '' G (s t)) ≤
        maximumPartitionLowerDensity O (fun i => e '' pieces i) := by
  have hpart : IsFinitePartition (fun i => e '' pieces i) O.carrier := by
    refine ⟨fun i j hij => (Set.disjoint_image_iff e.injective).mpr (hdisj i j hij), ?_⟩
    rw [hO, ← hcover, Set.image_iUnion]
  have hpO : Generic.Presents (e ∘ s) O.carrier := hO ▸ presents_map e hp
  obtain ⟨T, hT⟩ := lemma_4_3_lower_density_bound_from_partition O
    (fun i => e '' pieces i) hpart (fun i => (hinf i).image e.injective.injOn)
    (setRule e G) (fun i => (hG i).map e) (e ∘ s) hpO (e.injective.comp hs)
  refine ⟨T, fun t ht => ?_⟩
  simpa [setRule] using hT t ht

/-! ## Lemma 4.8 on every enumerated universe -/

/-- Lemma 4.8 for any enumerated universe: one memoryless generator with
infinite outputs succeeds on the family and, in every ordering of the target's
ranks, attains the reciprocal Sperner value infinitely often. -/
theorem sperner_achievability (e : α ≃ ℕ) {n : ℕ}
    (langs : Fin (n + 1) → Set α) :
    ∃ G : MemorylessSetGenerator α,
      (∀ x, (G x).Infinite) ∧
      IsFinitelyRepeatingMemorylessGenerator G (Set.range langs) ∧
      ∀ (target : Fin (n + 1)) (O : OrderedLanguage),
        O.carrier = e '' langs target →
        ∀ s : ℕ → α, Generic.Presents s (langs target) →
          ∃ᶠ t : ℕ in atTop,
            1 / (Nat.choose n (n / 2) : ℝ) ≤ O.upperDensity (e '' G (s t)) := by
  let ranked : Fin (n + 1) → Set ℕ := fun i => e '' langs i
  refine ⟨setRule e.symm (canonicalDensityGenerator ranked), ?_, ?_, ?_⟩
  · intro x
    exact (canonicalDensityGenerator_infinite ranked (e.symm.symm x)).image
      e.symm.injective.injOn
  · have h := setRule_finitelyRepeating e.symm
      (canonicalDensityGenerator_succeeds ranked)
    have hr : (Set.range fun i => e.symm '' ranked i) = Set.range langs := by
      congr 1
      funext i
      exact e.symm_image_image (langs i)
    rwa [hr] at h
  · intro target O hO s hp
    have hpO : Generic.Presents (e ∘ s) O.carrier := hO ▸ presents_map e hp
    refine (canonicalDensityGenerator_frequently_sperner_dense ranked target O hO
      (e ∘ s) hpO).mono fun t ht => ?_
    simpa [setRule, Set.image_image] using ht

/-! ## Lemma A.3 on every enumerated universe -/

/-- Lemma A.3 for any enumerated universe, with cofinality in the canonical
order `x ≺ y ↔ e x < e y`. -/
theorem cofinal_cells (e : α ≃ ℕ) {N : ℕ} (langs : Fin (N + 1) → Set α)
    (hinf : ∀ i, (langs i).Infinite) :
    ∃ cells : Fin (N + 1) → Set α,
      (∀ i, (cells i).Infinite ∧ cells i ⊆ langs i) ∧
      Pairwise (Disjoint on cells) ∧
      ∀ i x, ∃ y ∈ cells i, e x < e y := by
  obtain ⟨C, h1, h2, h3⟩ :=
    lemma_A_3 (fun i => e '' langs i) (fun i => (hinf i).image e.injective.injOn)
  refine ⟨fun i => e ⁻¹' C i, fun i => ⟨?_, ?_⟩, ?_, ?_⟩
  · exact (h1 i).1.preimage (fun y _ => e.surjective y)
  · intro x hx
    exact e.injective.mem_set_image.mp ((h1 i).2 hx)
  · intro i j hij
    exact (h2 hij).preimage e
  · intro i x
    obtain ⟨y, hy, hxy⟩ := h3 i (e x)
    exact ⟨e.symm y, by simpa using hy, by simpa using hxy⟩

/-! ## Renaming a hard family so that its order becomes the ambient one -/

private noncomputable def orderEquiv (K : OrderedLanguage) : ℕ ≃ K.carrier :=
  Equiv.ofBijective (fun n => ⟨K.enumeration n, K.range_enumeration ▸ ⟨n, rfl⟩⟩)
    ⟨fun _ _ h => K.enumeration_injective (congrArg Subtype.val h), by
      rintro ⟨x, hx⟩
      obtain ⟨n, hn⟩ := K.range_enumeration.symm ▸ hx
      exact ⟨n, Subtype.ext hn⟩⟩

/-- A permutation of the ranks that fixes the target setwise and carries a
chosen ordering of it to the ordering inherited from the ranks. -/
private theorem alignOrder (K : OrderedLanguage) (S : Set ℕ)
    (hS : S.Infinite) (hc : K.carrier = S) :
    ∃ e : Equiv.Perm ℕ, e '' S = S ∧
      ∀ n, e (K.enumeration n) = (OrderedLanguage.canonical S hS).enumeration n := by
  classical
  subst S
  let O := OrderedLanguage.canonical K.carrier hS
  let p : Equiv.Perm K.carrier := (orderEquiv K).symm.trans (orderEquiv O)
  let e := p.subtypeCongr (Equiv.refl {x : ℕ // x ∉ K.carrier})
  have he (n : ℕ) : e (K.enumeration n) = O.enumeration n := by
    change e ((orderEquiv K n).val) = _
    rw [show e ((orderEquiv K n).val) = (p (orderEquiv K n)).val from
      Equiv.Perm.subtypeCongr.left_apply_subtype _ _ _]
    simp [p, Equiv.trans_apply]
    rfl
  refine ⟨e, ?_, he⟩
  calc
    e '' K.carrier = Set.range (e ∘ K.enumeration) := by
      rw [Set.range_comp, K.range_enumeration]
    _ = Set.range O.enumeration := congrArg Set.range (funext he)
    _ = K.carrier := O.range_enumeration

private theorem alignRatio (K O : OrderedLanguage) (e : Equiv.Perm ℕ)
    (h : ∀ n, e (K.enumeration n) = O.enumeration n) (A : Set ℕ) :
    K.prefixRatio (e ⁻¹' A) = O.prefixRatio A := by
  classical
  funext n
  simp [OrderedLanguage.prefixRatio, OrderedLanguage.prefixCount, Set.mem_preimage, h]

private theorem pullMemorylessRule (e : Equiv.Perm ℕ) {ι : Type*}
    {langs : ι → Set ℕ} {G : MemorylessSetGenerator ℕ}
    (hG : IsFinitelyRepeatingMemorylessGenerator G
      (Set.range (fun i => e '' langs i))) :
    IsFinitelyRepeatingMemorylessGenerator (fun x => e ⁻¹' G (e x))
      (Set.range langs) := by
  rintro L ⟨i, rfl⟩ s hs hr
  obtain ⟨T, hT⟩ := hG _ ⟨i, rfl⟩ _ (presents_map e hs) (finitelyRepeating_map e hr)
  refine ⟨T, fun t ht => ?_⟩
  obtain ⟨hi, hsub⟩ := hT t ht
  constructor
  · exact hi.preimage (fun y _ => e.surjective y)
  · intro y hy
    exact e.injective.mem_set_image.mp (hsub hy)

private def pullWindowRule {W : ℕ} (e : Equiv.Perm ℕ)
    (G : WindowSetGenerator ℕ W) : WindowSetGenerator ℕ W where
  output w := e ⁻¹' G ⟨e ∘ w.val, e.injective.comp w.property⟩
  output_infinite _ :=
    (G.output_infinite _).preimage (fun y _ => e.surjective y)

private theorem pullWindowRule_succeeds {W : ℕ} (e : Equiv.Perm ℕ)
    {G : WindowSetGenerator ℕ W} {S : Set ℕ}
    (hG : IsRepetitionFreeWindowGeneratorOn G (e '' S)) :
    IsRepetitionFreeWindowGeneratorOn (pullWindowRule e G) S := by
  intro s hinj hs
  obtain ⟨T, hT⟩ := hG (e ∘ s) (e.injective.comp hinj) (presents_map e hs)
  exact ⟨T, fun t ht x hx => e.injective.mem_set_image.mp (hT t ht hx)⟩

/-! ## Lemma 4.7 in the fixed ambient order -/

/-- Lemma 4.7 on the ranks, with the target measured in the order inherited
from the ranks. -/
theorem nat_sperner_hard_instance (k : ℕ) (hk : 2 ≤ k) :
    ∃ (langs : Fin k → Set ℕ) (i : Fin k), Injective langs ∧
      ∃ hi : ∀ j, (langs j).Infinite, ∀ G : MemorylessSetGenerator ℕ,
        IsFinitelyRepeatingMemorylessGenerator G (Set.range langs) →
        ∀ s, Generic.Presents s (langs i) → Injective s →
          ∃ T, ∀ t, T ≤ t →
            (OrderedLanguage.canonical (langs i) (hi i)).upperDensity (G (s t)) ≤
              1 / (Nat.choose (k - 1) ((k - 1) / 2) : ℝ) := by
  obtain ⟨K, langs, i, hinj, hi, htarget, hard⟩ := lemma_4_7_sperner_hard_instance k hk
  obtain ⟨e, himage, he⟩ := alignOrder K (langs i) (hi i) htarget.symm
  let family := fun j => e '' langs j
  have inf (j) : (family j).Infinite := (hi j).image e.injective.injOn
  refine ⟨family, i, (Set.image_injective.mpr e.injective).comp hinj, inf, ?_⟩
  intro G hG s hs hinjs
  let O := OrderedLanguage.canonical (family i) (inf i)
  have aligned (n) : e (K.enumeration n) = O.enumeration n := by
    simpa [O, family, himage] using he n
  have hpK : Generic.Presents ((e.symm : ℕ → ℕ) ∘ s) K.carrier := by
    have h := presents_symm_map (e : ℕ ≃ ℕ) (K := langs i) hs
    rwa [htarget] at h
  obtain ⟨T, hT⟩ := hard _ (pullMemorylessRule e hG) _ hpK
    (e.symm.injective.comp hinjs)
  refine ⟨T, fun t ht => ?_⟩
  have h := hT t ht
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at h
  simpa only [OrderedLanguage.upperDensity, alignRatio K O e aligned] using h

/-- Lemma 4.7 on an enumerated universe whose order is fixed before the
family: there are a size-`k` family and target such that every successful
memoryless generator has, on every repetition-free presentation of the target,
eventual upper density at most the reciprocal Sperner value in the inherited
order. -/
theorem sperner_hard_instance (e : α ≃ ℕ) (k : ℕ) (hk : 2 ≤ k) :
    ∃ (L : Family α k) (i : Fin k), ∀ G : MemorylessSetGenerator α,
      IsFinitelyRepeatingMemorylessGenerator G (Set.range L.lang) →
      ∀ s, Generic.Presents s (L.lang i) → Injective s →
        ∃ T, ∀ t, T ≤ t →
          (OrderedLanguage.canonical ((L.map e).lang i) ((L.map e).infinite i)).upperDensity
            (e '' G (s t)) ≤ 1 / (Nat.choose (k - 1) ((k - 1) / 2) : ℝ) := by
  obtain ⟨langs, i, hinj, hi, hard⟩ := nat_sperner_hard_instance k hk
  let L := Family.pull e langs hinj hi
  have hmap (j) : e '' L.lang j = langs j := Family.pull_map_lang e langs hinj hi j
  refine ⟨L, i, fun G hG s hp hs => ?_⟩
  have hG' : IsFinitelyRepeatingMemorylessGenerator (setRule e G) (Set.range langs) := by
    have h := setRule_finitelyRepeating e hG
    have hr : (Set.range fun j => e '' L.lang j) = Set.range langs := by
      congr 1
      funext j
      exact hmap j
    rwa [hr] at h
  have hp' : Generic.Presents (e ∘ s) (langs i) := hmap i ▸ presents_map e hp
  obtain ⟨T, hT⟩ := hard (setRule e G) hG' (e ∘ s) hp' (e.injective.comp hs)
  refine ⟨T, fun t ht => ?_⟩
  have eqOrder : OrderedLanguage.canonical ((L.map e).lang i) ((L.map e).infinite i) =
      OrderedLanguage.canonical (langs i) (hi i) := by
    congr 1
    exact hmap i
  rw [eqOrder]
  simpa [setRule] using hT t ht

/-! ## Lemma 4.12 in the fixed ambient order -/

/-- Lemma 4.12 on the ranks, with the target measured in the order inherited
from the ranks: one family, target and repetition-free presentation, chosen
before the window width, defeat every successful window generator. -/
theorem nat_window_hard_instance (k : ℕ) (hk : 2 ≤ k) :
    ∃ (langs : Fin k → Set ℕ) (i : Fin k) (s : ℕ → ℕ) (hs : Injective s),
      Injective langs ∧ ∃ hi : ∀ j, (langs j).Infinite,
        Generic.Presents s (langs i) ∧
        ∀ W, 0 < W → ∀ G : WindowSetGenerator ℕ W,
          (∀ a, IsRepetitionFreeWindowGeneratorOn G (langs a)) →
          ∃ T, ∀ start, T ≤ start →
            (OrderedLanguage.canonical (langs i) (hi i)).upperDensity
                (G (windowAt s hs start W)) ≤
              1 / (Nat.choose (k - 1) ((k - 1) / 2) : ℝ) := by
  obtain ⟨K, langs, i, s, hs, hinj, hi, hc, hp, hard⟩ :=
    lemma_4_12_single_hard_instance k hk
  obtain ⟨e, himage, he⟩ := alignOrder K (langs i) (hi i) hc.symm
  let family := fun j => e '' langs j
  have inf (j) : (family j).Infinite := (hi j).image e.injective.injOn
  have hes : Injective (e ∘ s) := e.injective.comp hs
  refine ⟨family, i, e ∘ s, hes, (Set.image_injective.mpr e.injective).comp hinj,
    inf, ?_, ?_⟩
  · have h := presents_map (e : ℕ ≃ ℕ) hp
    rwa [← hc] at h
  · intro W hW G hG
    let O := OrderedLanguage.canonical (family i) (inf i)
    have aligned (n) : e (K.enumeration n) = O.enumeration n := by
      simpa [O, family, himage] using he n
    obtain ⟨T, hT⟩ := hard W hW (pullWindowRule e G)
      (fun a => pullWindowRule_succeeds e (hG a))
    refine ⟨T, fun start hstart => ?_⟩
    have h := hT start hstart
    change K.upperDensity (e ⁻¹' G (windowAt (e ∘ s) hes start W)) ≤ _ at h
    simpa only [OrderedLanguage.upperDensity, alignRatio K O e aligned] using h

/-- Lemma 4.12 on an enumerated universe whose order is fixed before the
family, the target, the presentation and the window width. -/
theorem window_hard_instance (e : α ≃ ℕ) (k : ℕ) (hk : 2 ≤ k) :
    ∃ (L : Family α k) (i : Fin k) (s : ℕ → α) (hs : Injective s),
      Generic.Presents s (L.lang i) ∧
      ∀ W, 0 < W → ∀ G : WindowSetGenerator α W,
        (∀ a, IsRepetitionFreeWindowGeneratorOn G (L.lang a)) →
        ∃ T, ∀ start, T ≤ start →
          (OrderedLanguage.canonical ((L.map e).lang i) ((L.map e).infinite i)).upperDensity
              (e '' G (windowAt s hs start W)) ≤
            1 / (Nat.choose (k - 1) ((k - 1) / 2) : ℝ) := by
  obtain ⟨langs, i, s, hs, hinj, hi, hp, hard⟩ := nat_window_hard_instance k hk
  let L := Family.pull e langs hinj hi
  have hmap (j) : e '' L.lang j = langs j := Family.pull_map_lang e langs hinj hi j
  have hs' : Injective (e.symm ∘ s) := e.symm.injective.comp hs
  refine ⟨L, i, e.symm ∘ s, hs', ?_, fun W hW G hG => ?_⟩
  · exact presents_symm_map e ((hmap i).symm ▸ hp)
  · obtain ⟨T, hT⟩ := hard W hW (windowRule e G)
      (fun a => hmap a ▸ windowRule_succeeds e (hG a))
    refine ⟨T, fun start hstart => ?_⟩
    have eqOrder : OrderedLanguage.canonical ((L.map e).lang i) ((L.map e).infinite i) =
        OrderedLanguage.canonical (langs i) (hi i) := by
      congr 1
      exact hmap i
    rw [eqOrder]
    exact hT start hstart

end GenLimit.BoundedMemory.RankedUniverse
