import GenLimit.Paper39_DenseGeneration.Matching.Credits
import Mathlib.Data.Finset.Sort

/-!
# Theorem 2.3: uniform Ranking

We first use the finite level bound on every relabeling of the graph. For
each fixed vector of levels, breaking ties by identifier produces one total
order. Averaging that order over all relabelings gives exactly the uniform
permutation used by Algorithm 1. This avoids any assumption about how often
ties occur in a vector of levels.
-/

namespace GenLimit.DenseGeneration.Matching

open scoped BigOperators
variable {n : ℕ}

private theorem pick_map (e : Equiv.Perm (Fin n)) {p : Fin n → ℕ} (hp : Function.Injective p)
    (s : Finset (Fin n)) :
    pick p (s.map e.toEmbedding) = (pick (p ∘ e) s).map e := by
  cases hx : pick (p ∘ e) s with
  | none => apply pick_eq_none.mpr; simp [pick_eq_none.mp hx]
  | some x =>
    obtain ⟨hxs,hmin⟩ := pick_spec hx
    apply (pick_eq_some_iff hp _ _).2
    refine ⟨Finset.mem_map.mpr ⟨x,hxs,rfl⟩,?_⟩
    intro y hy
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hy
    exact hmin w hw

def mapRows (e : Equiv.Perm (Fin n)) (rows : ℕ → Finset (Fin n)) (t : ℕ) :=
  (rows t).map e.toEmbedding

private theorem free_map (e : Equiv.Perm (Fin n)) {p : Fin n → ℕ} (hp : Function.Injective p)
    (rows : ℕ → Finset (Fin n)) (t : ℕ) :
    free p (mapRows e rows) Finset.univ t =
      (free (p ∘ e) rows Finset.univ t).map e.toEmbedding := by
  induction t with
  | zero => simp [free]
  | succ t ih =>
    have hdec : decision p (mapRows e rows) Finset.univ t =
        (decision (p ∘ e) rows Finset.univ t).map e := by
      unfold decision
      rw [ih, mapRows, ← Finset.map_inter, pick_map e hp]
    ext z
    obtain ⟨x,rfl⟩ := e.surjective z
    simp only [mem_free_succ, hdec, ih, Finset.mem_map_equiv, Equiv.symm_apply_apply]
    cases h : decision (p ∘ e) rows Finset.univ t <;> simp

private theorem matchingSize_map (e : Equiv.Perm (Fin n)) {p : Fin n → ℕ} (hp : Function.Injective p)
    (rows : ℕ → Finset (Fin n)) (m : ℕ) :
    matchingSize p (mapRows e rows) m = matchingSize (p ∘ e) rows m := by
  unfold matchingSize
  congr 1
  apply Finset.filter_congr
  intro t _
  unfold decision
  rw [free_map e hp, mapRows, ← Finset.map_inter, pick_map e hp]
  simp

/-- Any distinct integer priorities induce a permutation of the finite rank positions. -/
theorem exists_rank_permutation {p : Fin n → ℕ} (hp : Function.Injective p) :
    ∃ π : Equiv.Perm (Fin n), ∀ x y, p x ≤ p y ↔ π x ≤ π y := by
  let s := Finset.univ.image p
  have hs : s.card = n := by simp [s, Finset.card_image_of_injective _ hp]
  let point (x : Fin n) : s := ⟨p x, Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩⟩
  have hbij : Function.Bijective point := by
    refine ⟨fun _ _ h => hp (congrArg Subtype.val h), ?_⟩
    intro ⟨y,hy⟩
    obtain ⟨x,_,hx⟩ := Finset.mem_image.mp hy
    exact ⟨x,Subtype.ext hx⟩
  let π := (Equiv.ofBijective point hbij).trans (s.orderIsoOfFin hs).symm.toEquiv
  refine ⟨π, fun x y => ?_⟩
  exact ((s.orderIsoOfFin hs).symm.le_iff_le (x := point x) (y := point y)).symm

private theorem size_congr_order {p q : Fin n → ℕ} (hp : Function.Injective p)
    (hq : Function.Injective q) (h : ∀ x y, p x ≤ p y ↔ q x ≤ q y)
    (rows : ℕ → Finset (Fin n)) (m : ℕ) : matchingSize p rows m = matchingSize q rows m := by
  unfold matchingSize
  congr 1
  apply Finset.filter_congr
  intro t _
  rw [decision_congr_order hp hq rows Finset.univ (fun x _ y _ => h x y)]

/-- Number of matches obtained with the offline vertices in permutation
`π`'s rank order. Its finite uniform mean is Ranking's expected reward. -/
noncomputable def rankingSize (π : Equiv.Perm (Fin n)) (rows : ℕ → Finset (Fin n)) (m : ℕ) : ℕ :=
  matchingSize (fun x => (π x).val) rows m

theorem uniform_relabel {p : Fin n → ℕ} (hp : Function.Injective p)
    (rows : ℕ → Finset (Fin n)) (m : ℕ) :
    (𝔼 e : Equiv.Perm (Fin n), (matchingSize p (mapRows e rows) m : ℝ)) =
      𝔼 π : Equiv.Perm (Fin n), (rankingSize π rows m : ℝ) := by
  obtain ⟨ρ,hρ⟩ := exists_rank_permutation hp
  let compose : Equiv.Perm (Equiv.Perm (Fin n)) :=
    ⟨fun e => e.trans ρ, fun e => e.trans ρ.symm, by intro; ext; simp, by intro; ext; simp⟩
  apply Fintype.expect_equiv compose
  intro e
  rw [matchingSize_map e hp]
  apply Nat.cast_inj.mpr
  apply size_congr_order (hp.comp e.injective) (Fin.val_injective.comp (compose e).injective)
  exact fun x y => hρ (e x) (e y)

private theorem uniform_bound (b : ℕ) (hb : 0 < b) (rows : ℕ → Finset (Fin n))
    (m : ℕ) (U : Finset ℕ) (mate : ℕ → Fin n) (hU : U ⊆ Finset.range m)
    (hedge : ∀ t ∈ U, mate t ∈ rows t) (hinj : Set.InjOn mate U) :
    (U.card : ℝ) * Randomized.rankingRatio b ≤ 𝔼 π : Equiv.Perm (Fin n), (rankingSize π rows m : ℝ) := by
  letI : Nonempty (Fin b) := ⟨⟨0,hb⟩⟩
  calc
    _ = 𝔼 _e : Equiv.Perm (Fin n), (U.card : ℝ) * Randomized.rankingRatio b :=
      (Fintype.expect_const _).symm
    _ ≤ 𝔼 e : Equiv.Perm (Fin n), 𝔼 f : Fin n → Fin b,
        (matchingSize (bucketScore f) (mapRows e rows) m : ℝ) := by
      apply Finset.expect_le_expect
      intro e _
      exact bucket_bound hb (mapRows e rows) m U (e ∘ mate) hU
        (fun t ht => Finset.mem_map.mpr ⟨mate t, hedge t ht, rfl⟩) (e.injective.comp_injOn hinj)
    _ = 𝔼 f : Fin n → Fin b, 𝔼 e : Equiv.Perm (Fin n),
        (matchingSize (bucketScore f) (mapRows e rows) m : ℝ) := Finset.expect_comm ..
    _ = _ := by simp_rw [uniform_relabel (injective_bucketScore _)]; exact Fintype.expect_const _

/-- Theorem 2.3. For `m` arriving rows and any feasible offline matching
`mate` of any subset `U` of those rows, the mean over *all permutations* is
at least `f(m) * |U|`. In particular one may take a maximum matching. The
offline side can have any finite cardinality, including zero. -/
theorem theorem_2_3 (rows : ℕ → Finset (Fin n)) (m : ℕ) (U : Finset ℕ)
    (hU : U ⊆ Finset.range m) (mate : U ↪ Fin n)
    (hedge : ∀ t : U, mate t ∈ rows t) :
    (U.card : ℝ) * Randomized.rankingRatio m ≤
      𝔼 π : Equiv.Perm (Fin n), (rankingSize π rows m : ℝ) := by
  classical
  rcases U.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.card_empty,Nat.cast_zero,zero_mul]
    exact Finset.expect_nonneg fun _ _ => Nat.cast_nonneg _
  · obtain ⟨u,hu⟩ := hne
    have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le u) (Finset.mem_range.mp (hU hu))
    let extend (t : ℕ) : Fin n := if h : t ∈ U then mate ⟨t,h⟩ else mate ⟨u,hu⟩
    apply uniform_bound m hm rows m U extend hU
    · intro t ht
      simpa [extend,ht] using hedge ⟨t,ht⟩
    · intro t ht t' ht' h
      change t ∈ U at ht
      change t' ∈ U at ht'
      change extend t = extend t' at h
      have heq : mate ⟨t,ht⟩ = mate ⟨t',ht'⟩ := by simpa [extend,ht,ht'] using h
      exact congrArg Subtype.val (mate.injective heq)

end GenLimit.DenseGeneration.Matching
