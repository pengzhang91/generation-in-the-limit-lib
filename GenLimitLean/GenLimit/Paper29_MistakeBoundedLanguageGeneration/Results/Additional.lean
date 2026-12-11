import GenLimit.Paper29_MistakeBoundedLanguageGeneration.Results.Overview

/-!
# Paper 29: added results on the readings of Theorems 4.1 and 5.1

Kleinberg, Peale and Reingold, *Mistake-Bounded Language Generation*
(arXiv:2605.10809v1).

**Theorem 4.1 at target weight zero.** The printed theorem allows `w₀(i) = 0`
but displays `⌊log₂ (W / w₀(i))⌋`. It already lets `f⁻¹(i) = ∞` when the target
is never activated. The natural reading puts `⌊log₂ (W / 0)⌋ = ∞` as well. Under
it the printed bound, an inequality in `ℕ ∪ {∞}` for Definition 3's supremum over
streams, holds for every nonnegative summable prior: `theorem_4_1_extended`. The
other reading, a finite bound at weight zero, is false:
`theorem_4_1_zero_weight_unbounded` exhibits a zero-weight target on which
Algorithm 1 errs at every round from the second on.

**Theorem 5.1 and the order of play.** In the paper's generator-first order
(Remark 1) both printed closure-dimension clauses are false:
`theorem_5_1_printed_false`. In the standard order, where the generator answers
after the adversary's example as in Theorem 5.2, they hold for Algorithm 1 with
the printed unshifted `Cdim`: `theorem_5_1_adversary_first`.
-/

namespace GenLimit.MistakeBounded

/-- The source's `f⁻¹(i)` in `ℕ ∪ {∞}`: the first round at which the target is
active, and `∞` if it is never active. -/
noncomputable def extendedActivation (activeCount : ℕ → ℕ) (target : ℕ) : WithTop ℕ := by
  classical
  exact if h : ∃ a, target < activeCount a then (Nat.find h : WithTop ℕ) else ⊤

/-- The source's `⌊log₂ (W / w₀(i))⌋` in `ℕ ∪ {∞}`, with the value `∞` at target
weight zero. -/
noncomputable def extendedDyadicBudget (totalBound targetWeight : ℝ) : WithTop ℕ :=
  if 0 < targetWeight then ((⌊Real.logb 2 (totalBound / targetWeight)⌋₊ : ℕ) : WithTop ℕ)
  else ⊤

theorem firstActivated_find (activeCount : ℕ → ℕ) (target : ℕ)
    (h : ∃ a, target < activeCount a) :
    FirstActivated activeCount target (Nat.find h) :=
  ⟨Nat.find_spec h, fun _ ht => Nat.le_of_not_lt (Nat.find_min h ht)⟩

/-- The floor of `log₂ (W / w)` is a valid dyadic budget when `0 < w ≤ W`. -/
theorem floor_logb_dyadicUpperBudget {W w : ℝ} (hw : 0 < w) (hW : w ≤ W) :
    DyadicUpperBudget W w ⌊Real.logb 2 (W / w)⌋₊ := by
  have hratio : 0 < W / w := div_pos (lt_of_lt_of_le hw hW) hw
  have hlog : Real.logb 2 (W / w) < ((⌊Real.logb 2 (W / w)⌋₊ : ℕ) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hpow : W / w < (2 : ℝ) ^ (((⌊Real.logb 2 (W / w)⌋₊ + 1 : ℕ)) : ℝ) := by
    apply (Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) hratio).mp
    simpa [Nat.cast_add, Nat.cast_one] using hlog
  rw [Real.rpow_natCast] at hpow
  rw [DyadicUpperBudget]
  exact (div_lt_iff₀ hw).mp hpow

theorem initialWeight_le_prefix {initialWeight : ℕ → ℝ} (hInitial : ∀ i, 0 ≤ initialWeight i)
    (i : ℕ) : initialWeight i ≤ initialPrefixWeight initialWeight (i + 1) := by
  unfold initialPrefixWeight
  exact Finset.single_le_sum (fun j _ => hInitial j) (Finset.mem_range.mpr (Nat.lt_succ_self i))

/-! ## The zero-weight example -/

namespace ZeroWeight

/-- Index 0 is the even numbers. Index `i ≥ 1` is the odd numbers together with
everything below `2i`. -/
def language (i : ℕ) : Set ℕ :=
  if i = 0 then {x | x % 2 = 0} else {x | x % 2 = 1 ∨ x < 2 * i}

/-- The target gets weight zero; later indices get summable positive weights. -/
noncomputable def initialWeight (i : ℕ) : ℝ := if i = 0 then 0 else (1 / 2) ^ (i + 1)

/-- One new index per round. -/
def activeCount (t : ℕ) : ℕ := t + 1

/-- The adversary lists the even numbers in increasing order. -/
def observed (t : ℕ) : ℕ := 2 * t

theorem initialWeight_nonneg (i : ℕ) : 0 ≤ initialWeight i := by
  unfold initialWeight; split <;> positivity

theorem initialWeight_zero : initialWeight 0 = 0 := by simp [initialWeight]

theorem prefix_le_one (n : ℕ) : initialPrefixWeight initialWeight n ≤ 1 := by
  unfold initialPrefixWeight
  have le (i : ℕ) : initialWeight i ≤ (1 / 2) * (1 / 2 : ℝ) ^ i := by
    unfold initialWeight
    split
    · positivity
    · rw [pow_succ]; linarith
  calc ∑ i ∈ Finset.range n, initialWeight i
      ≤ ∑ i ∈ Finset.range n, (1 / 2) * (1 / 2 : ℝ) ^ i := Finset.sum_le_sum fun i _ => le i
    _ = (1 / 2) * ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i := by rw [Finset.mul_sum]
    _ ≤ (1 / 2) * 2 := by gcongr; exact sum_geometric_two_le n
    _ = 1 := by norm_num

theorem presents : Generic.Presents observed (language 0) := by
  unfold Generic.Presents
  ext x
  simp only [Set.mem_range, observed, language, if_true, Set.mem_setOf_eq]
  constructor
  · rintro ⟨t, rfl⟩; omega
  · intro hx; exact ⟨x / 2, by omega⟩

theorem observed_injective : Function.Injective observed := by
  intro a b h; simp only [observed] at h; omega

/-- At round `t` only index `t` carries weight, namely its prior weight. -/
theorem weight_eq (t i : ℕ) :
    countableSemanticWeight activeCount initialWeight language observed t i =
      if i = t then initialWeight t else 0 := by
  induction t generalizing i with
  | zero =>
      rw [countableSemanticWeight_zero]
      by_cases hi : i = 0
      · subst hi; simp [activeCount]
      · simp [activeCount, hi]
  | succ t ih =>
      rw [countableSemanticWeight_succ]
      by_cases old : i < activeCount t
      · rw [if_pos old]
        have hzero : updateWeight (countableSemanticWeight activeCount initialWeight language
            observed t) language (observed t)
            (countableSemanticGenerated activeCount initialWeight language observed t) i = 0 := by
          unfold updateWeight
          by_cases hit : i = t
          · subst hit
            by_cases hz : i = 0
            · subst hz; simp [ih, initialWeight]
            · have miss : observed i ∉ language i := by
                simp only [observed, language, if_neg hz, Set.mem_setOf_eq]; omega
              simp [miss]
          · simp [ih, hit]
        rw [hzero]
        have : i ≠ t + 1 := by simp only [activeCount] at old; omega
        simp [this]
      · rw [if_neg old]
        by_cases hnew : i = t + 1
        · subst hnew
          have cons : ∀ s, s ≤ t → observed s ∈ language (t + 1) := by
            intro s hs
            simp only [observed, language, Nat.add_one_ne_zero, if_false, Set.mem_setOf_eq]
            omega
          rw [if_pos ⟨by simp [activeCount], cons⟩]
          simp
        · have : ¬(i < activeCount (t + 1) ∧ ∀ s, s ≤ t → observed s ∈ language i) := by
            rintro ⟨h, -⟩
            simp only [activeCount] at old h
            omega
          rw [if_neg this, if_neg hnew]

open scoped Classical in
/-- Algorithm 1 errs at every round `t ≥ 1` on the zero-weight target. -/
theorem mistake (t : ℕ) (ht : 1 ≤ t) :
    countableSemanticGenerated activeCount initialWeight language observed t ∉ language 0 := by
  set g := countableSemanticGenerated activeCount initialWeight language observed t
  have score (x : ℕ) :
      weightedScore (Finset.range (activeCount t))
        (countableSemanticWeight activeCount initialWeight language observed t) language x =
        if x ∈ language t then initialWeight t else 0 := by
    unfold weightedScore
    simp only [weight_eq]
    rw [Finset.sum_eq_single t]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_range.mpr (by simp [activeCount])) h
  have pos : 0 < initialWeight t := by
    simp only [initialWeight, if_neg (show t ≠ 0 by omega)]; positivity
  have fresh : 2 * t + 1 ∉ Generic.sample observed t := by
    intro h
    obtain ⟨s, _, hs⟩ := Generic.mem_sample_iff.mp h
    simp only [observed] at hs; omega
  have best := countableSemanticGenerated_spec activeCount initialWeight language observed t
    (2 * t + 1) fresh
  have odd_mem : 2 * t + 1 ∈ language t := by
    simp only [language, if_neg (show t ≠ 0 by omega), Set.mem_setOf_eq]; omega
  rw [score, score, if_pos odd_mem] at best
  have gmem : g ∈ language t := by
    by_contra hg
    rw [if_neg hg] at best
    linarith
  have gfresh := countableSemanticGenerated_not_mem activeCount initialWeight language observed t
  have lt : language t = {x | x % 2 = 1 ∨ x < 2 * t} := by
    simp [language, show t ≠ 0 by omega]
  have l0 : language 0 = {x | x % 2 = 0} := by simp [language]
  rw [lt, Set.mem_setOf_eq] at gmem
  rw [l0, Set.mem_setOf_eq]
  intro heven
  rcases gmem with godd | glt
  · omega
  · apply gfresh
    exact Generic.mem_sample_iff.mpr ⟨g / 2, by omega, by simp only [observed]; omega⟩

end ZeroWeight

namespace Results

/-- Theorem 4.1 in the printed form, with values in `ℕ ∪ {∞}`. Definition 3's
worst case over injective streams inside the target is at most `f⁻¹(i)` plus
`⌊log₂ (W / w₀(i))⌋`, for every nonnegative prior with prefix sums at most `W` and
every target. As in the source, `f⁻¹(i) = ∞` when the target is never active.
The reading fixed here also puts `⌊log₂ (W / 0)⌋ = ∞`, so a zero-weight target
gets the vacuous bound `∞`; `theorem_4_1_zero_weight_unbounded` shows that no
finite bound is possible there. Lean index `target` is the source's `i - 1`, and
`activeCount t` is the source's `f (t + 1)`. -/
theorem theorem_4_1_extended {α : Type*} [Infinite α]
    (activeCount : ℕ → ℕ) (initialWeight : ℕ → ℝ) (language : Generic.LanguageFamily α)
    (hmono : Monotone activeCount) (hInitial : ∀ i, 0 ≤ initialWeight i)
    {totalBound : ℝ} (hPrior : ∀ n, initialPrefixWeight initialWeight n ≤ totalBound)
    (target : ℕ) :
    worstCaseMistakes (fun s : PositiveRun (language target) =>
        countableTargetTrace language
          (countableSemanticGenerated activeCount initialWeight language s.val) target) ≤
      extendedActivation activeCount target + extendedDyadicBudget totalBound (initialWeight target) := by
  classical
  by_cases hact : ∃ a, target < activeCount a
  · by_cases hpos : 0 < initialWeight target
    · have hW : initialWeight target ≤ totalBound :=
        (initialWeight_le_prefix hInitial target).trans (hPrior _)
      have hrhs : extendedActivation activeCount target +
          extendedDyadicBudget totalBound (initialWeight target) =
          ((Nat.find hact + ⌊Real.logb 2 (totalBound / initialWeight target)⌋₊ : ℕ) : WithTop ℕ) := by
        simp only [extendedActivation, dif_pos hact, extendedDyadicBudget, if_pos hpos]
        push_cast; rfl
      rw [hrhs, worstCaseMistakes_le_iff_totalMistakesAtMost]
      intro s
      exact theorem_4_1 activeCount initialWeight language s.val hmono hInitial s.property.1 hPrior
        target (Nat.find hact) _ (firstActivated_find activeCount target hact) s.property.2 hpos
        (floor_logb_dyadicUpperBudget hpos hW)
    · simp [extendedDyadicBudget, hpos]
  · simp [extendedActivation, hact]

/-- The finite reading of Theorem 4.1 at target weight zero is false. With a
monotone schedule, a nonnegative prior of total mass at most one, and an
injective exact presentation of the target, which is active from round 0 but has
weight zero, Algorithm 1 errs at every round `t ≥ 1`. So no finite bound holds. -/
theorem theorem_4_1_zero_weight_unbounded :
    ∃ (activeCount : ℕ → ℕ) (initialWeight : ℕ → ℝ) (language : Generic.LanguageFamily ℕ)
      (observed : Generic.Stream ℕ),
      Monotone activeCount ∧ (∀ i, 0 ≤ initialWeight i) ∧
      (∀ n, initialPrefixWeight initialWeight n ≤ 1) ∧
      Function.Injective observed ∧ Generic.Presents observed (language 0) ∧
      FirstActivated activeCount 0 0 ∧ initialWeight 0 = 0 ∧
      (∀ t, 1 ≤ t → countableTargetTrace language
        (countableSemanticGenerated activeCount initialWeight language observed) 0 t = true) ∧
      ∀ B, ¬TotalMistakesAtMost (countableTargetTrace language
        (countableSemanticGenerated activeCount initialWeight language observed) 0) B := by
  refine ⟨ZeroWeight.activeCount, ZeroWeight.initialWeight, ZeroWeight.language,
    ZeroWeight.observed, fun a b h => by simp only [ZeroWeight.activeCount]; omega,
    ZeroWeight.initialWeight_nonneg, ZeroWeight.prefix_le_one, ZeroWeight.observed_injective,
    ZeroWeight.presents, ⟨by simp [ZeroWeight.activeCount], fun t ht => absurd ht (by omega)⟩,
    ZeroWeight.initialWeight_zero, ?_, ?_⟩
  · intro t ht
    simpa [countableTargetTrace] using ZeroWeight.mistake t ht
  · intro B hB
    have hall (t : ℕ) : t ≤ mistakeCount (countableTargetTrace ZeroWeight.language
        (countableSemanticGenerated ZeroWeight.activeCount ZeroWeight.initialWeight
          ZeroWeight.language ZeroWeight.observed) 0) (t + 1) := by
      induction t with
      | zero => exact Nat.zero_le _
      | succ t ih =>
          rw [mistakeCount_succ]
          have : countableTargetTrace ZeroWeight.language
              (countableSemanticGenerated ZeroWeight.activeCount ZeroWeight.initialWeight
                ZeroWeight.language ZeroWeight.observed) 0 (t + 1) = true := by
            simpa [countableTargetTrace] using ZeroWeight.mistake (t + 1) (by omega)
          rw [if_pos this]
          omega
    have := (hall (B + 1)).trans (hB (B + 2))
    omega

/-- The two printed closure-dimension clauses of Theorem 5.1 are false in the
paper's generator-first order, in which the output at round `t` depends on the
first `t` examples. For the even and the odd numbers, closure dimension zero, no
generator keeps either clause on every target and injective stream: its round-0
output is a mistake for one of the two targets. -/
theorem theorem_5_1_printed_false :
    (¬∀ (N : ℕ) (language : Fin N → Set ℕ) (d : ℕ), (∀ i, (language i).Infinite) →
      FiniteClassClosureDimensionAtMost language d →
      ∃ G : Generic.Generator ℕ, ∀ (target : Fin N) (observed : Generic.Stream ℕ),
        Function.Injective observed → (∀ t, observed t ∈ language target) →
        TotalMistakesAtMost (finiteTargetTrace language (Generic.output G observed) target)
          (min (Nat.log 2 N) d)) ∧
    (¬∀ (N : ℕ) (language : Fin N → Set ℕ) (d : ℕ), (∀ i, (language i).Infinite) →
      FiniteClassClosureDimensionAtMost language d →
      ∃ G : Generic.Generator ℕ, ∀ (target : Fin N) (observed : Generic.Stream ℕ),
        Function.Injective observed → (∀ t, observed t ∈ language target) →
        LastMistakeBefore (finiteTargetTrace language (Generic.output G observed) target) d) := by
  let E : Set ℕ := Set.range fun n => 2 * n
  let O : Set ℕ := Set.range fun n => 2 * n + 1
  have hE : E.Infinite := Set.infinite_range_of_injective (fun a b h => by simpa using h)
  have hO : O.Infinite := Set.infinite_range_of_injective (fun a b h => by simpa using h)
  have hD : Disjoint E O := by
    rw [Set.disjoint_left]
    rintro x ⟨a, rfl⟩ ⟨b, hb⟩
    simp only at hb
    omega
  have hinf : ∀ i, (disjointPairLanguage E O i).Infinite := by
    intro i; fin_cases i <;> simpa using (by first | exact hE | exact hO)
  have hdim := (theorem_5_1_order_diagnostic hE hO hD 0).1
  -- one target and stream on which the round-0 output of `G` is a mistake
  have first (G : Generic.Generator ℕ) : ∃ (target : Fin 2) (observed : Generic.Stream ℕ),
      Function.Injective observed ∧ (∀ t, observed t ∈ disjointPairLanguage E O target) ∧
      finiteTargetTrace (disjointPairLanguage E O) (Generic.output G observed) target 0 = true := by
    let x := G 0 Fin.elim0
    have out (s : Generic.Stream ℕ) : Generic.output G s 0 = x := by
      simp only [Generic.output, x]; congr 1; funext i; exact i.elim0
    rcases (theorem_5_1_order_diagnostic hE hO hD x).2 with h0 | h1
    · refine ⟨0, fun n => 2 * n, fun a b h => by simpa using h, fun t => ?_, ?_⟩
      · simp [E]
      · simpa [finiteTargetTrace, out] using h0
    · refine ⟨1, fun n => 2 * n + 1, fun a b h => by simpa using h, fun t => ?_, ?_⟩
      · simp [O]
      · simpa [finiteTargetTrace, out] using h1
  constructor
  · intro all
    obtain ⟨G, hG⟩ := all 2 (disjointPairLanguage E O) 0 hinf hdim
    obtain ⟨target, observed, inj, mem, bad⟩ := first G
    have h := hG target observed inj mem 1
    rw [mistakeCount_succ, mistakeCount_zero, if_pos bad] at h
    simp at h
  · intro all
    obtain ⟨G, hG⟩ := all 2 (disjointPairLanguage E O) 0 hinf hdim
    obtain ⟨target, observed, inj, mem, bad⟩ := first G
    have h := hG target observed inj mem 0 le_rfl
    rw [bad] at h
    exact Bool.noConfusion h

/-- Number of mistakes of a trace shifted by one round. -/
theorem mistakeCount_shift_le (trace : MistakeTrace) (t : ℕ) :
    mistakeCount (fun s => trace (s + 1)) t ≤ mistakeCount trace (t + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [mistakeCount_succ, mistakeCount_succ trace (t + 1)]
      exact Nat.add_le_add ih le_rfl

/-- Theorem 5.1 with the printed unshifted closure dimension, in the standard
order of play. At zero-based round `t` the adversary has shown its examples
`0, …, t`, and the generator answers with Algorithm 1's output after these
`t + 1` examples, which avoids all of them. On every target and injective stream
in it, this generator makes at most `min (⌊log₂ N⌋, d)` mistakes, and none from
round `d` on: its last mistake is at one-based time at most `d`. -/
theorem theorem_5_1_adversary_first {α : Type*} [Infinite α] {N : ℕ}
    (language : Fin N → Generic.Language α) (observed : Generic.Stream α) (target : Fin N)
    (hObserved : ∀ t, observed t ∈ language target) (hInjective : Function.Injective observed)
    {d : ℕ} (hdim : FiniteClassClosureDimensionAtMost language d) :
    (∀ t, finiteSemanticGenerated language observed (t + 1) ∉ Generic.sample observed (t + 1)) ∧
    TotalMistakesAtMost
        (finiteTargetTrace language (fun t => finiteSemanticGenerated language observed (t + 1))
          target)
        (min (Nat.log 2 N) d) ∧
      LastMistakeBefore
        (finiteTargetTrace language (fun t => finiteSemanticGenerated language observed (t + 1))
          target) d := by
  obtain ⟨total, last⟩ := theorem_5_1 language observed target hObserved hInjective hdim
  have shift : finiteTargetTrace language (fun t => finiteSemanticGenerated language observed (t + 1))
      target = fun s => finiteTargetTrace language (finiteSemanticGenerated language observed)
        target (s + 1) := rfl
  have last' : LastMistakeBefore (finiteTargetTrace language
      (fun t => finiteSemanticGenerated language observed (t + 1)) target) d := by
    intro t ht
    rw [shift]
    exact last (t + 1) (by omega)
  refine ⟨fun t => infiniteFreshWeightedMaximizer_not_mem _ _ _ _, ?_, last'⟩
  intro t
  apply le_min
  · rw [shift]
    exact (mistakeCount_shift_le _ t).trans ((total (t + 1)).trans (min_le_left _ _))
  · exact lastMistakeBefore_implies_totalMistakesAtMost last' t

end Results
end GenLimit.MistakeBounded
