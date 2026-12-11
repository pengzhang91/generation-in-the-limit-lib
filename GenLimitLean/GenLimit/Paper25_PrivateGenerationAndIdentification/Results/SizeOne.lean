import GenLimit.Paper25_PrivateGenerationAndIdentification.MaskedContinual
import GenLimit.Paper25_PrivateGenerationAndIdentification.LowerBoundChecks

/-!
# Theorem 1.3 at collection size one

Theorem 1.3 of Mehrotra, Velegkas, Yu and Zhou (arXiv:2604.08504v1) is printed
for every `k, d ∈ ℕ`. The corrected Lean theorem `theorem_1_3_corrected` assumes
`2 ≤ k`. This file shows that the guard is needed, under both readings of the
dimension at `k ≤ 1`.

* Exact dimension (Definition 2). A collection of at most one infinite
  language has no subcollection with finite intersection, so its closure
  dimension is `−1` and no natural `d` is attained.
* The source's own value `d = −1` at `k = 1`. A data-independent continual
  release, which is private at every budget, succeeds from the first
  observation with probability at least two thirds and generates almost surely
  in the limit. So no bound `m ≥ d + c k/ε` with a positive constant `c` holds
  at `k = 1`, for `d = −1` and equally for every natural upper bound `d`.
-/

namespace GenLimit.PrivateLimit

open Privacy Set Filter MeasureTheory DiscreteIID
open scoped Classical ENNReal
noncomputable section

namespace SingletonRelease

/-- Public pool size at epoch `j`: the first `8(j+1)2^j` words of the language. -/
def poolSize (j : ℕ) : ℕ := 8*(j+1)*2^j

instance (j : ℕ) : NeZero (poolSize j) := ⟨by unfold poolSize; positivity⟩

/-- The release at epoch `j` ignores the input stream: a uniform word among the
first `poolSize j` words of `L` in the order of the natural numbers. -/
def draw (L : Set ℕ) (j : ℕ) : PMF ℕ :=
  (PMF.uniformOfFintype (Fin (poolSize j))).map fun i =>
    PriceOfPrivacy.Generation.word (Equiv.refl ℕ) L i.val

private theorem bound_of_infinite {L : Set ℕ} (inf : L.Infinite) :
    SubcollectionClosureBound (range fun _ : Fin 1 => L) 0 := by
  intro S sub fin
  exact absurd fin (singleton_all_closures_infinite inf S (fun K hK => by
    obtain ⟨_, rfl⟩ := sub hK
    rfl))

/-- One epoch per time step. Only the public schedule is used from the scheme. -/
def scheme {L : Set ℕ} (inf : L.Infinite) : Epoch.Scheme where
  count _ := 1
  family _ _ := L
  dim _ := 0
  bound _ := bound_of_infinite inf
  finish j := j
  initial := rfl

/-- A continual release whose law does not depend on the input stream. -/
def mechanism {L : Set ℕ} (inf : L.Infinite) : ContinualRelease ℕ ℕ :=
  Epoch.release (scheme inf).finish (scheme inf).initial (fun _ j => draw L j)
    (fun _ _ _ _ => rfl)

theorem mechanism_private {L : Set ℕ} (inf : L.Infinite) {ε : ℝ} (he : 0 ≤ ε) :
    DifferentiallyPrivate ε 0 (mechanism inf).law := by
  apply Epoch.release_private
  intro u v _ E _
  have one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr he)
  simpa [Epoch.productLaw] using le_mul_of_one_le_left (zero_le _) one

private def error (j : ℕ) : ℝ := (1/8)*(1/2)^j

private theorem sum_error : Summable error ∧ ∑' j, error j = 1/4 := by
  have geom := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)
  refine ⟨geom.mul_left _, ?_⟩
  change ∑' j : ℕ, (1/8:ℝ)*(1/2)^j = 1/4
  rw [geom.tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

private theorem error_nonneg (j : ℕ) : 0 ≤ error j := by unfold error; positivity

private theorem epoch_error {L : Set ℕ} (inf : L.Infinite) (s : ℕ → ℕ) (j : ℕ) :
    (Epoch.productLaw (fun _ j => draw L j) s).real
      (Epoch.badEpoch (scheme inf) L s j) ≤ error j := by
  let B := Epoch.badWord L s (Epoch.horizon (scheme inf).finish j)
  have hm : MeasurableSet B := .of_discrete
  have eval := measurePreserving_eval_infinitePi (fun i => (draw L i).toMeasure) j
  change ((Measure.infinitePi (fun i => (draw L i).toMeasure)) ((Function.eval j) ⁻¹' B)).toReal ≤ _
  rw [eval.measure_preimage hm.nullMeasurableSet, PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hm]
  have horizon : Epoch.horizon (scheme inf).finish j = j+1 := by
    simp [Epoch.horizon, scheme]
  let obs := Epoch.observations s (j+1)
  have pre : (fun i : Fin (poolSize j) =>
      PriceOfPrivacy.Generation.word (Equiv.refl ℕ) L i.val) ⁻¹' B =
      {i | PriceOfPrivacy.Generation.word (Equiv.refl ℕ) L i.val ∈ obs} := by
    ext i
    have mem : PriceOfPrivacy.Generation.word (Equiv.refl ℕ) L i.val ∈ L := by
      simpa [PriceOfPrivacy.Generation.word] using
        Nat.nth_mem_of_infinite (p := fun k => k ∈ L) (by simpa using inf) i.val
    simp only [B, horizon, Epoch.badWord, mem_preimage, mem_setOf_eq, obs]
    exact or_iff_right (not_not_intro mem)
  have col := PriceOfPrivacy.Generation.collision (Equiv.refl ℕ) inf obs (m := poolSize j)
  change probability (draw L j) B ≤ _
  rw [probability, draw, PMF.toOuterMeasure_map_apply, pre]
  apply col.trans
  have len : obs.length = j+1 := by simp [obs, Epoch.observations]
  rw [len]
  apply le_of_eq
  simp only [error, poolSize, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one,
    Nat.cast_pow, one_div, inv_pow]
  field_simp

/-- From the first observation onward, every output avoids all inputs and lies
in `L` with probability at least three quarters, and almost surely only finitely
many outputs fail. -/
theorem mechanism_correct {L : Set ℕ} (inf : L.Infinite) (s : ℕ → ℕ) :
    3/4 ≤ ((mechanism inf).law s).real (Epoch.failsAfter L s 0)ᶜ ∧
      ∀ᵐ y ∂(mechanism inf).law s, ∃ T, y ∉ Epoch.failsAfter L s T := by
  let P := scheme inf
  let μ := Epoch.productLaw (fun _ j => draw L j) s
  constructor
  · have bound : μ (⋃ j, Epoch.badEpoch P L s j) ≤ ENNReal.ofReal (1/4) := by
      apply (measure_iUnion_le _).trans
      rw [← sum_error.2, ENNReal.ofReal_tsum_of_nonneg error_nonneg sum_error.1]
      apply ENNReal.tsum_le_tsum
      intro j
      simpa only [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
        ENNReal.ofReal_le_ofReal (epoch_error inf s j)
    let M := mechanism inf
    letI := M.probability s
    have fail : (M.law s).real (Epoch.failsAfter L s 0) ≤ 1/4 := by
      change ((μ.map (Epoch.playback P.finish)) (Epoch.failsAfter L s 0)).toReal ≤ _
      rw [Measure.map_apply (Epoch.measurable_playback _) (Epoch.measurable_failsAfter ..)]
      have sub := Epoch.late_failure P L s (r := 0) (t := 0) (by rfl)
      have b := (measure_mono (μ := μ) sub).trans (by simpa only [zero_add] using bound)
      simpa only [ENNReal.toReal_ofReal (by norm_num : 0 ≤ (1/4:ℝ))] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top b
    change 3/4 ≤ (M.law s).real (Epoch.failsAfter L s 0)ᶜ
    rw [measureReal_compl (Epoch.measurable_failsAfter ..), measureReal_univ_eq_one]
    linarith
  · have avoid := Voting.eventually_avoid μ (Epoch.badEpoch P L s) sum_error.1
      (Eventually.of_forall (epoch_error inf s))
    change ∀ᵐ y ∂μ.map (Epoch.playback P.finish), ∃ T, y ∉ Epoch.failsAfter L s T
    apply (ae_map_iff (Epoch.measurable_playback _).aemeasurable ?_).mpr
    · filter_upwards [avoid] with y hy
      obtain ⟨r, hr⟩ := eventually_atTop.mp hy
      refine ⟨max r (P.finish r), fun bad => ?_⟩
      obtain ⟨l, hl⟩ := mem_iUnion.mp (Epoch.late_failure P L s le_rfl bad)
      exact hr (r+l) (by omega) hl
    · simp only [setOf_exists]
      exact MeasurableSet.iUnion fun T => (Epoch.measurable_failsAfter ..).compl

end SingletonRelease

namespace Results

/-- Theorem 1.3 fails at sizes `k ≤ 1` under Definition 2's exact dimension.
Every subcollection of a finite collection of at most one infinite language has
infinite intersection. So the closure dimension is `−1` and no natural `d` is
attained, whether witnessed by the whole family or by a subcollection. -/
theorem theorem_1_3_size_one_no_dimension {C : Set (Set ℕ)} (fin : C.Finite)
    (size : C.ncard ≤ 1) (inf : ∀ L ∈ C, L.Infinite) : ∀ S ⊆ C, (⋂₀ S).Infinite := by
  intro S sub
  rcases (Set.ncard_le_one_iff_eq fin).mp size with rfl | ⟨L, rfl⟩
  · exact singleton_all_closures_infinite infinite_univ S
      (fun K hK => absurd (sub hK) (notMem_empty K))
  · exact singleton_all_closures_infinite (inf L rfl) S sub

/-- The printed size range of Theorem 1.3 is false. For `k = 1` no collection of
`k` infinite languages has an exact natural closure dimension `d` in the sense of
Definition 2, whatever conclusion is attached to the collection. -/
theorem theorem_1_3_printed_size_range_false (P : Set (Set ℕ) → Prop) :
    ¬∀ k d : ℕ, ∃ C : Set (Set ℕ), C.Finite ∧ C.ncard = k ∧ (∀ L ∈ C, L.Infinite) ∧
      SubcollectionClosureBound C d ∧ (∃ S ⊆ C, (⋂₀ S).Finite ∧ (⋂₀ S).ncard = d) ∧ P C := by
  intro all
  obtain ⟨C, fin, size, inf, _, ⟨S, sub, finite, _⟩, _⟩ := all 1 0
  exact theorem_1_3_size_one_no_dimension fin size.le inf S sub finite

/-- A singleton collection admits, at every nonnegative budget, a private
continual generator that succeeds uniformly from the first observation with
probability at least two thirds and generates almost surely in the limit. -/
theorem theorem_1_3_size_one_private_generator (L : Set ℕ) (inf : L.Infinite)
    (ε : ℝ) (he : 0 ≤ ε) :
    ∃ M : ContinualRelease ℕ ℕ, DifferentiallyPrivate ε 0 M.law ∧
      Packing.UniformFrom M {L} 1 ∧
      ∀ s : ℕ → ℕ, Function.Injective s → range s = L →
        ∀ᵐ y ∂M.law s, ∃ T, y ∉ Epoch.failsAfter L s T := by
  refine ⟨SingletonRelease.mechanism inf, SingletonRelease.mechanism_private inf he, ?_,
    fun s _ _ => (SingletonRelease.mechanism_correct inf s).2⟩
  rintro K rfl s _ _
  exact le_trans (by norm_num) (SingletonRelease.mechanism_correct inf s).1

/-- The private lower bound of Theorem 1.3 fails at `k = 1` with the source's
dimension `d = −1`. For every positive constant `c` there is a budget `ε` at which
every singleton collection has a private generator succeeding uniformly from
`m = 1`, although `m < d + c k/ε`. Since `−1 ≤ d` for every natural upper bound
`d`, the same budget and generator also violate `d + c k/ε ≤ m` for each such `d`. -/
theorem theorem_1_3_size_one_lower_bound_false (c : ℝ) (hc : 0 < c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ L : Set ℕ, L.Infinite →
      ∃ M : ContinualRelease ℕ ℕ, DifferentiallyPrivate ε 0 M.law ∧
        Packing.UniformFrom M {L} 1 ∧ ((1:ℕ):ℝ) < -1 + c*(1:ℕ)/ε := by
  refine ⟨c/3, by positivity, fun L inf => ?_⟩
  obtain ⟨M, dp, ok, _⟩ := theorem_1_3_size_one_private_generator L inf (c/3) (by positivity)
  refine ⟨M, dp, ok, ?_⟩
  simp only [Nat.cast_one]
  rw [show c*1/(c/3) = 3 by field_simp]
  norm_num

end Results
end
end GenLimit.PrivateLimit
