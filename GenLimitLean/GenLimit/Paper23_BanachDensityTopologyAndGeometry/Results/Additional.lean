import GenLimit.Paper23_BanachDensityTopologyAndGeometry.PatientHistory
import GenLimit.Paper23_BanachDensityTopologyAndGeometry.LocalBreadth

/-! # Additional results of Kleinberg and Wei on Banach density and geometry

Added after the statements in `Results/Overview.lean`, which are unchanged.

* The counterexample to Theorem 4.1 when windows are measured in target
  ranks, the convention of Section 3.1.
* The log-power cases of Theorem 5.5 and Corollary 5.6 and the corrected
  Corollary 5.7, under the later finite-rank theorem
  `LocalBreadth.Theorem82` (arXiv:2611.14887v1, Theorem 8.2), which is taken
  as an explicit hypothesis. -/

namespace GenLimit.KleinbergWei.Banach.Results

open Set Filter Real
open scoped ENNReal

/-- Counterexample to Theorem 4.1 with target-rank windows. Section 3.1 of
the source measures density inside a target through the indices of its
elements. The bound `1+⌊k/8⌋` is nondecreasing and unbounded. For it, no
countable family of infinite languages forces f-window density zero: on
every such family the patient-scope generator of #39 stays valid and keeps
rank-window density at least `1/8` on every member and presentation
(`PatientHistory.rank_windows`). The refuted form below allows the adversary
repeated presentations and requires validity on all presentations. -/
theorem theorem_4_1_rank_windows_counterexample :
    AdmissibleWindowBound linearWindow ∧ (∀ n : ℕ, ∃ k, (n : WithTop ℕ) < linearWindow k) ∧
    ¬ ∃ C : Set (Set ℕ), C.Countable ∧ (∀ K ∈ C, K.Infinite) ∧
      ∀ A : List ℕ → ℕ,
        (∀ K ∈ C, ∀ s : ℕ → ℕ, Set.range s = K →
          ∃ T, ∀ t ≥ T, A (textPrefix s t) ∈ K ∧ A (textPrefix s t) ∉ textPrefix s t) →
        ∃ K ∈ C, ∃ hK : K.Infinite, ∃ s : ℕ → ℕ, Set.range s = K ∧
          lowerWindowDensity linearWindow
            ((OrderedLanguage.increasing K hK).rankSet
              (Set.range fun t => A (textPrefix s (t+1)))) = 0 := by
  refine ⟨linearWindow_admissible, linearWindow_unbounded, ?_⟩
  rintro ⟨C, count, inf, force⟩
  obtain ⟨A, good⟩ := PatientHistory.rank_windows C count inf
  have valid : ∀ K ∈ C, ∀ s : ℕ → ℕ, Set.range s = K →
      ∃ T, ∀ t ≥ T, A (textPrefix s t) ∈ K ∧ A (textPrefix s t) ∉ textPrefix s t := by
    intro K hK s full
    obtain ⟨⟨T, hT⟩, -⟩ := good K hK s full
    refine ⟨T+1, fun t ht => ?_⟩
    obtain ⟨u, rfl⟩ : ∃ u, t = u+1 := ⟨t-1, by omega⟩
    obtain ⟨mem, fresh⟩ := hT u (by omega)
    refine ⟨mem, fun hin => ?_⟩
    simp only [textPrefix, List.mem_map, List.mem_range] at hin
    obtain ⟨i, hi, eq⟩ := hin
    exact fresh i (by omega) eq
  obtain ⟨K, hK, hinf, s, full, zero⟩ := force A valid
  have pos := (good K hK s full).2 hinf
  rw [zero] at pos
  exact absurd pos (by simp)

/-- Theorem 5.5 for every filter eventually dominating a fixed positive
power of the logarithm, assuming the later Theorem 8.2. One generator
handles all translations, rectangle shapes, targets, full presentations
and such filters. Slower divergent filters, allowed in 5.5, are not covered. -/
theorem theorem_5_5_log_power (later : LocalBreadth.Theorem82) {d : ℕ} (hd : 0 < d)
    (e : ℕ → Lattice d) (inj : Function.Injective e) (C : LanguageFamily)
    (inf : ∀ z, (C z).Infinite) {n : ℕ} (rank : TowerTopology.FiniteRankAtMost (Set.range C) n)
    {τ ε : ℝ} (ht : 0 < τ) (he : 0 < ε) :
    ∃ G : List (Lattice d) → Lattice d, ∀ z s, Set.range s = e '' C z →
      cubeValid G s (e '' C z) ∧ ∀ (f : ℕ → ℝ) (B : ℝ),
        (∀ᶠ V : ℕ in atTop, (log V)^τ ≤ B*f V) →
        ENNReal.ofReal (1/2-ε) ≤ filteredRectangularDensity f (Set.range (cubePlay G s)) (e '' C z) := by
  obtain ⟨A, works⟩ := LocalBreadth.generation_power later (d := d+d) (by omega)
    (MovingCubes.diagonal ∘ e) ((MovingCubes.diagonal_injective d).comp inj) C inf rank ht he
  apply MovingCubes.descend_generation_power hd (fun z => e '' C z) ht.le A
  simpa only [Set.image_comp] using works

/-- Corollary 5.6 (translated cubes) for every filter eventually dominating a
fixed positive power of the logarithm, assuming the later Theorem 8.2. -/
theorem corollary_5_6_log_power (later : LocalBreadth.Theorem82) {d : ℕ} (hd : 0 < d)
    (e : ℕ → Lattice d) (inj : Function.Injective e) (C : LanguageFamily)
    (inf : ∀ z, (C z).Infinite) {n : ℕ} (rank : TowerTopology.FiniteRankAtMost (Set.range C) n)
    {τ ε : ℝ} (ht : 0 < τ) (he : 0 < ε) :
    ∃ G : List (Lattice d) → Lattice d, ∀ z s, Set.range s = e '' C z →
      cubeValid G s (e '' C z) ∧ ∀ (f : ℕ → ℝ) (B : ℝ),
        (∀ᶠ V : ℕ in atTop, (log V)^τ ≤ B*f V) →
        ENNReal.ofReal (1/2-ε) ≤
          filteredRectangularDensityOn MovingCubes.IsCube f (Set.range (cubePlay G s)) (e '' C z) := by
  obtain ⟨G, works⟩ := theorem_5_5_log_power later hd e inj C inf rank ht he
  refine ⟨G, fun z s full => ?_⟩
  obtain ⟨valid, lower⟩ := works z s full
  refine ⟨valid, fun f B dom => (lower f B dom).trans ?_⟩
  rw [← filteredDensityOn_all]
  exact filteredDensityOn_mono_eventually _ _ _ _ _ 0 (fun _ _ _ => trivial)

/-- Corrected Corollary 5.7, assuming the later Theorem 8.2. The printed
corollary also asks the algorithm to identify the target, which
`corollary_5_7_counterexample` refutes. With generation in place of
identification, one valid generator attains `1/2 − ε` in the fixed-shape
density (19) on every finite-rank family, for every template at once,
including templates with zero-width sides. -/
theorem corollary_5_7_corrected (later : LocalBreadth.Theorem82) {d : ℕ} (hd : 0 < d)
    (e : ℕ → Lattice d) (inj : Function.Injective e) (C : LanguageFamily)
    (inf : ∀ z, (C z).Infinite) {n : ℕ} (rank : TowerTopology.FiniteRankAtMost (Set.range C) n)
    {ε : ℝ} (he : 0 < ε) :
    ∃ G : List (Lattice d) → Lattice d, ∀ z s, Set.range s = e '' C z →
      cubeValid G s (e '' C z) ∧ ∀ R : FixedShape.Box d,
        ENNReal.ofReal (1/2-ε) ≤ FixedShape.density R (Set.range (cubePlay G s)) (e '' C z) := by
  obtain ⟨A, works⟩ := LocalBreadth.generation_power later (d := d+d) (by omega)
    (MovingCubes.diagonal ∘ e) ((MovingCubes.diagonal_injective d).comp inj) C inf rank
    (τ := 1) zero_lt_one he
  refine ⟨MovingCubes.decode A, fun z s full => ?_⟩
  have full' : Set.range (MovingCubes.diagonal ∘ s) = (MovingCubes.diagonal ∘ e) '' C z := by
    rw [Set.range_comp, full, Set.image_comp]
  obtain ⟨valid, lower⟩ := works z _ full'
  simp only [Set.image_comp] at valid lower
  obtain ⟨ok, captured⟩ := MovingCubes.decoded_run A s (e '' C z) valid
  refine ⟨ok, fun R => ?_⟩
  have rect := lower (fun V => log V) 1 (Eventually.of_forall fun V => by simp)
  exact rect.trans ((FixedShape.of_rectangular (by omega) (FixedShape.liftShape R)
    (FixedShape.liftShape_wide R) _ _).trans (FixedShape.diagonal_density R _ _ _ captured))

end GenLimit.KleinbergWei.Banach.Results
