import GenLimit.FiniteWitness.Width.EUC

/-!
# Cover conditions for generation in the limit

Li, Raman and Tewari give two sufficient conditions stated with eventually unbounded closure
(EUC): a finite union of EUC classes (their Theorem 42) and an increasing union of EUC classes
(their Theorem 44). This file states both for arbitrary classes and records the facts used to
compare them with the finite-witness characterization: both pass to subclasses, finite and
countable classes are covered, and EUC is reflected along injections.
-/

namespace GenLimit.FiniteWitness

variable {α : Type*}

/-- EUC passes to subclasses: removing languages can only enlarge positive closures. -/
theorem EventuallyUnboundedClosure.mono {H K : Set (Set α)}
    (h : EventuallyUnboundedClosure H) (hKH : K ⊆ H) : EventuallyUnboundedClosure K := by
  intro L hL
  obtain ⟨F, hFL, hC⟩ := h L (hKH hL)
  exact ⟨F, hFL, hC.mono (fun x (hx : x ∈ positiveClosure H F) M hM hFM =>
    hx M (hKH hM) hFM)⟩

/-- The hypothesis of Theorem 44 of Li--Raman--Tewari. -/
def HasIncreasingEUCCover (H : Set (Set α)) : Prop :=
  ∃ K : ℕ → Set (Set α), Monotone K ∧ H = ⋃ n, K n ∧ ∀ n, EventuallyUnboundedClosure (K n)

/-- The hypothesis of Theorem 42 of Li--Raman--Tewari. -/
def IsFiniteEUCUnion (H : Set (Set α)) : Prop :=
  ∃ k, ∃ K : Fin k → Set (Set α), H = ⋃ i, K i ∧ ∀ i, EventuallyUnboundedClosure (K i)

theorem HasIncreasingEUCCover.mono {H G : Set (Set α)}
    (h : HasIncreasingEUCCover H) (hGH : G ⊆ H) : HasIncreasingEUCCover G := by
  obtain ⟨K, hmono, hcover, hEUC⟩ := h
  refine ⟨fun n => K n ∩ G, fun m n hmn => Set.inter_subset_inter_left _ (hmono hmn), ?_,
    fun n => (hEUC n).mono Set.inter_subset_left⟩
  ext L
  constructor
  · intro hL
    have hL' : L ∈ ⋃ n, K n := hcover ▸ hGH hL
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hL'
    exact Set.mem_iUnion.mpr ⟨n, hn, hL⟩
  · intro hL
    obtain ⟨_, hn⟩ := Set.mem_iUnion.mp hL
    exact hn.2

theorem IsFiniteEUCUnion.mono {H G : Set (Set α)}
    (h : IsFiniteEUCUnion H) (hGH : G ⊆ H) : IsFiniteEUCUnion G := by
  obtain ⟨k, K, hcover, hEUC⟩ := h
  refine ⟨k, fun i => K i ∩ G, ?_, fun i => (hEUC i).mono Set.inter_subset_left⟩
  ext L
  constructor
  · intro hL
    have hL' : L ∈ ⋃ i, K i := hcover ▸ hGH hL
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hL'
    exact Set.mem_iUnion.mpr ⟨i, hi, hL⟩
  · intro hL
    obtain ⟨_, hi⟩ := Set.mem_iUnion.mp hL
    exact hi.2

/-- A class with an infinite common intersection is EUC, with empty closure witnesses. -/
theorem euc_of_core_infinite {H : Set (Set α)} (h : (⋂₀ H).Infinite) :
    EventuallyUnboundedClosure H := by
  intro L _
  exact ⟨∅, by simp, h.mono (fun x (hx : x ∈ ⋂₀ H) K hK _ => hx K hK)⟩

/-- A finite class of infinite languages is EUC: a finite set of disagreement points
excludes every member that does not contain the target. -/
theorem euc_of_finite {H : Set (Set α)} (hH : H.Finite) (hUUS : Generic.UUS H) :
    EventuallyUnboundedClosure H := by
  classical
  intro L hL
  obtain ⟨x₀, _⟩ := (hUUS L hL).nonempty
  have hpt : ∀ K : Set α, ∃ x : α, ¬ L ⊆ K → x ∈ L ∧ x ∉ K := by
    intro K
    by_cases h : L ⊆ K
    · exact ⟨x₀, fun h' => absurd h h'⟩
    · obtain ⟨x, hxL, hxK⟩ := Set.not_subset.mp h
      exact ⟨x, fun _ => ⟨hxL, hxK⟩⟩
  choose pt hpt using hpt
  let F : Finset α := (hH.toFinset.filter (fun K => ¬ L ⊆ K)).image pt
  refine ⟨F, ?_, ?_⟩
  · intro x hx
    obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hx
    exact (hpt K (Finset.mem_filter.mp hK).2).1
  · apply (hUUS L hL).mono
    intro y hy K hK hFK
    by_cases hLK : L ⊆ K
    · exact hLK hy
    · have hmem : pt K ∈ F := Finset.mem_image.mpr
        ⟨K, Finset.mem_filter.mpr ⟨hH.mem_toFinset.mpr hK, hLK⟩, rfl⟩
      exact absurd (hFK hmem) (hpt K hLK).2

/-- Countable classes of infinite languages have increasing EUC covers by finite layers. -/
theorem countable_hasIncreasingEUCCover {H : Set (Set α)} (hH : H.Countable)
    (hUUS : Generic.UUS H) : HasIncreasingEUCCover H := by
  rcases H.eq_empty_or_nonempty with hempty | hne
  · refine ⟨fun _ => ∅, fun _ _ _ => le_rfl, by simp [hempty], fun _ => ?_⟩
    intro L hL
    exact absurd hL (Set.notMem_empty L)
  obtain ⟨e, he⟩ := hH.exists_eq_range hne
  refine ⟨fun n => e '' Set.Iio n, fun m n hmn => Set.image_mono (Set.Iio_subset_Iio hmn),
    ?_, fun n => ?_⟩
  · rw [he]
    ext L
    simp only [Set.mem_range, Set.mem_iUnion, Set.mem_image, Set.mem_Iio]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i + 1, i, Nat.lt_succ_self i, rfl⟩
    · rintro ⟨_, i, _, rfl⟩
      exact ⟨i, rfl⟩
  · apply euc_of_finite ((Set.finite_Iio n).image e)
    rintro L ⟨i, _, rfl⟩
    exact hUUS _ (he ▸ ⟨i, rfl⟩)

/-- EUC is reflected along an injection: pulling a class back from a larger universe
preserves eventually unbounded closure. -/
theorem EventuallyUnboundedClosure.preimage_image {β : Type*} {f : α → β}
    (hf : Function.Injective f) {K : Set (Set β)} (h : EventuallyUnboundedClosure K) :
    EventuallyUnboundedClosure {L : Set α | f '' L ∈ K} := by
  classical
  intro L hL
  obtain ⟨F', hF'L, hC⟩ := h (f '' L) hL
  let F : Finset α := F'.preimage f hf.injOn
  have hFF' : ∀ {y : β}, y ∈ F' → ∃ z ∈ F, f z = y := by
    intro y hy
    obtain ⟨z, _, rfl⟩ := hF'L hy
    exact ⟨z, Finset.mem_preimage.mpr hy, rfl⟩
  refine ⟨F, ?_, ?_⟩
  · intro x hx
    obtain ⟨z, hz, hzx⟩ := hF'L (Finset.mem_preimage.mp hx)
    exact hf hzx ▸ hz
  · have hrange : positiveClosure K F' ⊆ Set.range f := by
      intro y hy
      obtain ⟨z, _, hz⟩ := hy (f '' L) hL hF'L
      exact ⟨z, hz⟩
    apply (hC.preimage hrange).mono
    intro x hx M hM hFM
    have hF'M : (↑F' : Set β) ⊆ f '' M := by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := hFF' hy
      exact ⟨z, hFM hz, rfl⟩
    obtain ⟨z, hz, hzx⟩ := hx (f '' M) hM hF'M
    exact hf hzx ▸ hz

end GenLimit.FiniteWitness
