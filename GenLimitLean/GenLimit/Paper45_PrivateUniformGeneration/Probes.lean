import GenLimit.Paper45_PrivateUniformGeneration.Bridges

/-!
# Private uniform generation: non-vacuity probes

Small facts, proved outright, checking that the paper-local definitions are
neither vacuous nor trivially satisfied:
* `log*` has the expected values;
* the order `⪯_d` and the set `Ξ_d` behave as described on p. 12–13;
* `C∞∩` contains the infinite languages and never a finite set;
* a depth-2 nested branching tree exists for a three-language class, so ranks
  above one occur, while depth 0 is impossible;
* a constant mechanism is private, is a uniform generator for a trivial class,
  and a mechanism releasing the empty set is not;
* `CDimLT C 0` holds for the one-language class `{ℕ}` and fails for two
  disjoint languages;
* `h_fin` is at least one, and equals one for `{ℕ}`;
* robust closures are empty in the first case of Definition 5.9;
* the interior-point predicate is a real restriction.
-/

namespace GenLimit.PrivateUniformGeneration.Probes

open MeasureTheory GenLimit.Generic GenLimit.PrivateUniformGeneration
open scoped ENNReal

/-! ## The iterated logarithm -/

theorem logStar_one : logStar 1 = 0 := by
  simp [logStar, logStarAux]

theorem logStar_two : logStar 2 = 1 := by
  simp [logStar, logStarAux, Nat.clog_of_two_le]

theorem logStar_three : logStar 3 = 2 := by
  simp [logStar, logStarAux, Nat.clog_of_two_le]

theorem logStar_sixteen : logStar 16 = 3 := by
  simp [logStar, logStarAux, Nat.clog_of_two_le]

theorem logStar_seventeen : logStar 17 = 4 := by
  simp [logStar, logStarAux, Nat.clog_of_two_le]

/-! ## Profiles: `Ξ_d` and `⪯_d` -/

/-- The paper's base case `(1) ⪯_1 ()`, and not conversely. -/
theorem profLE_one : ProfLE 1 [1] [] ∧ ¬ ProfLE 1 [] [1] := by
  unfold ProfLE
  decide

/-- On `Ξ_2` the order is `(2,1) ≺ (2) ≺ (1) ≺ ()`. -/
theorem profLE_two_chain :
    ProfLE 2 [2, 1] [2] ∧ ProfLE 2 [2] [1] ∧ ProfLE 2 [1] [] ∧
      ¬ ProfLE 2 [2] [2, 1] ∧ ¬ ProfLE 2 [1] [2] ∧ ¬ ProfLE 2 [] [1] := by
  unfold ProfLE
  decide

/-- On `Ξ_3`, tails of sequences starting with `3` are compared in the
reverse of `⪯_2` (where `(2,1) ≺ (2) ≺ (1)`), so
`(3,1) ≺ (3,2) ≺ (3,2,1) ≺ (3)`. -/
theorem profLE_three_reversed :
    ProfLE 3 [3, 1] [3, 2] ∧ ProfLE 3 [3, 2] [3, 2, 1] ∧ ProfLE 3 [3, 2, 1] [3] ∧
      ¬ ProfLE 3 [3, 2] [3, 1] ∧ ¬ ProfLE 3 [3] [3, 2, 1] := by
  unfold ProfLE
  decide

theorem mem_Xi_example : [2, 1] ∈ Xi 2 := by
  simp [Xi]

theorem not_mem_Xi_increasing : [1, 2] ∉ Xi 2 := by
  simp [Xi]

theorem not_mem_Xi_large : [3] ∉ Xi 2 := by
  simp [Xi]

theorem nil_mem_Xi (d : ℕ) : [] ∈ Xi d := by
  simp [Xi]

/-! ## The intersection closure -/

theorem mem_infClosure_of_mem {X : Type*} {C : Set (Set X)} {L : Set X} (hL : L ∈ C)
    (hinf : L.Infinite) : L ∈ infClosure C :=
  ⟨{L}, Set.singleton_subset_iff.mpr hL, Set.singleton_nonempty L, by simp, hinf⟩

theorem empty_not_mem_infClosure {X : Type*} (C : Set (Set X)) :
    (∅ : Set X) ∉ infClosure C :=
  fun ⟨_, _, _, _, h⟩ => h Set.finite_empty

/-! ## Nested branching trees -/

/-- The class `{X, ℕ ⊕ ∅, ∅ ⊕ ℕ}` on `X = ℕ ⊕ ℕ`. -/
def sumClass : Set (Set (ℕ ⊕ ℕ)) := {Set.univ, Set.range Sum.inl, Set.range Sum.inr}

/-- A tree with no children. -/
def leafTree (K : Set (ℕ ⊕ ℕ)) : LTree (ℕ ⊕ ℕ) := LTree.mk K PEmpty PEmpty.elim

/-- The root `X` with the two disjoint halves as children. -/
def forkTree : LTree (ℕ ⊕ ℕ) :=
  LTree.mk Set.univ Bool fun b =>
    if b then leafTree (Set.range Sum.inl) else leafTree (Set.range Sum.inr)

theorem forkTree_isNBTree : IsNBTree sumClass ⊤ 2 forkTree := by
  have hl : Set.range (Sum.inl : ℕ → ℕ ⊕ ℕ) ∈ infClosure sumClass :=
    mem_infClosure_of_mem (by simp [sumClass]) (Set.infinite_range_of_injective Sum.inl_injective)
  have hr : Set.range (Sum.inr : ℕ → ℕ ⊕ ℕ) ∈ infClosure sumClass :=
    mem_infClosure_of_mem (by simp [sumClass]) (Set.infinite_range_of_injective Sum.inr_injective)
  have hu : (Set.univ : Set (ℕ ⊕ ℕ)) ∈ infClosure sumClass :=
    mem_infClosure_of_mem (by simp [sumClass]) Set.infinite_univ
  refine ⟨hu, ⟨true⟩, le_top, fun _ => Set.subset_univ _, ?_, ?_⟩
  · refine Set.finite_empty.subset fun x hx => ?_
    have h1 := Set.mem_iInter.mp hx true
    have h2 := Set.mem_iInter.mp hx false
    simp only [forkTree, LTree.child, LTree.label, leafTree, if_true, if_false,
      Bool.false_eq_true] at h1 h2
    obtain ⟨a, rfl⟩ := h1
    obtain ⟨b, hb⟩ := h2
    exact absurd hb Sum.inr_ne_inl
  · intro b
    cases b
    · exact ⟨hr, inferInstanceAs (IsEmpty PEmpty)⟩
    · exact ⟨hl, inferInstanceAs (IsEmpty PEmpty)⟩

/-- Ranks above one occur. -/
theorem two_le_rank_univ : (2 : ℕ∞) ≤ rank sumClass Set.univ := by
  have h : ((2 : ℕ) : ℕ∞) ≤ rank sumClass Set.univ := by
    unfold rank krank
    exact le_iSup₂_of_le (f := fun (d : ℕ) (_ : ∃ T : LTree (ℕ ⊕ ℕ),
      T.label = Set.univ ∧ IsNBTree sumClass ⊤ d T) => (d : ℕ∞)) 2
      ⟨forkTree, rfl, forkTree_isNBTree⟩ le_rfl
  simpa using h

theorem not_isNBTree_zero {X : Type*} (C : Set (Set X)) (k : ℕ∞) (T : LTree X) :
    ¬ IsNBTree C k 0 T :=
  fun h => h

/-- A leaf labeled by a finite set is not a nested branching tree. -/
theorem leaf_empty_not_isNBTree : ¬ IsNBTree sumClass ⊤ 1 (leafTree ∅) :=
  fun h => empty_not_mem_infClosure sumClass h.1

/-! ## Mechanisms: privacy and uniform generation -/

/-- The mechanism that always releases `Z`. -/
noncomputable def constMechanism {X : Type*} (n : ℕ) (Z : Set X) : SetMechanism X n :=
  ⟨fun _ => Measure.dirac Z, fun _ => inferInstance⟩

theorem constMechanism_private {X : Type*} (n : ℕ) (Z : Set X) :
    IsPrivate 0 0 (constMechanism n Z) := by
  intro u v _ E _
  simp [constMechanism]

/-- The constant release of `ℕ` is a uniform generator for `{ℕ}` with sample
size `0`. -/
theorem constMechanism_univ_generator :
    IsUniformGenerator ({Set.univ} : LanguageClass ℕ) 0 (constMechanism 0 Set.univ) := by
  intro L hL S _ _
  rw [Set.mem_singleton_iff] at hL
  subst hL
  apply Measure.dirac_apply_of_mem
  refine ⟨Set.infinite_univ, ?_⟩
  intro x _
  refine ⟨Set.mem_univ x, ?_⟩
  rintro ⟨i, _⟩
  exact i.elim0

/-- Releasing the empty set never generates. -/
theorem constMechanism_empty_not_generator :
    ¬ IsUniformGenerator ({Set.univ} : LanguageClass ℕ) 0 (constMechanism 0 ∅) := by
  intro h
  have h1 := h Set.univ rfl Fin.elim0 (fun i => i.elim0) (by simp)
  simp only [constMechanism] at h1
  rw [Measure.dirac_apply, Set.indicator_of_notMem (by simp)] at h1
  exact zero_ne_one h1

/-! ## The signed closure dimension -/

/-- `{ℕ}` has `CDim = -1`. -/
theorem cdimLT_zero_univ : CDimLT ({Set.univ} : LanguageClass ℕ) 0 := by
  intro T _ _
  refine Set.infinite_univ.mono fun x _ L hL => ?_
  rw [Set.mem_singleton_iff.mp hL.1]
  exact Set.mem_univ x

/-- Two disjoint languages have `CDim ≥ 0`. -/
theorem not_cdimLT_zero_disjoint :
    ¬ CDimLT ({Set.range Sum.inl, Set.range Sum.inr} : LanguageClass (ℕ ⊕ ℕ)) 0 := by
  intro h
  have hinf := h ∅ le_rfl ⟨Set.range Sum.inl, by simp, by simp⟩
  apply hinf
  refine Set.finite_empty.subset fun x hx => ?_
  have h1 := hx (Set.range Sum.inl) ⟨by simp, by simp⟩
  have h2 := hx (Set.range Sum.inr) ⟨by simp, by simp⟩
  obtain ⟨a, rfl⟩ := h1
  obtain ⟨b, hb⟩ := h2
  exact absurd hb Sum.inr_ne_inl

/-! ## The Helly number -/

theorem one_le_hfin {X : Type*} (C : Set (Set X)) : 1 ≤ hfin C :=
  le_iInf₂ fun h hh => by exact_mod_cast hh.1

theorem hfin_univ_le_one : hfin ({Set.univ} : Set (Set ℕ)) ≤ 1 := by
  have hH : HellyAtMost ({Set.univ} : Set (Set ℕ)) 1 := by
    intro F hF _ hfinite
    exfalso
    refine Set.infinite_univ (hfinite.subset ?_)
    exact Set.subset_sInter fun t ht => (Set.mem_singleton_iff.mp (hF ht)).symm ▸ subset_rfl
  have := iInf₂_le (f := fun (h : ℕ) (_ : 1 ≤ h ∧ HellyAtMost ({Set.univ} : Set (Set ℕ)) h) =>
    (h : ℕ∞)) 1 ⟨le_rfl, hH⟩
  simpa [hfin] using this

/-! ## Robust closures -/

theorem robustClosure_of_small {X : Type*} (C : LanguageClass X) {c h t : ℕ}
    {Shat : Finset X} (hs : Shat.card ≤ c + h * t) : robustClosure C c h Shat t = ∅ := by
  simp [robustClosure, hs]

/-! ## Interior points -/

theorem interiorAt_entry {m N : ℕ} (y : Fin m → Fin N) (i : Fin m) : InteriorAt y (y i) :=
  ⟨⟨i, le_rfl⟩, ⟨i, le_rfl⟩⟩

theorem not_interiorAt_example : ¬ InteriorAt (fun _ : Fin 1 => (0 : Fin 2)) 1 := by
  unfold InteriorAt
  decide

section AuditProbes

open GenLimit.PrivateUniformGeneration.Results
open scoped ENNReal

/-! ## Audit probes (step 5): the cited hypotheses and Theorem 5.17

Adopted from the independent audit of P45. Probe 1: the cited hypotheses unfolded -/

/-- The cited Lemma 6.4 hypothesis unfolds to the printed statement. -/
theorem lemma64_unfold : Lemma64InteriorPoint ↔
    ∀ n : ℕ, 2 ≤ n → ∀ ε δ : ℝ, 0 ≤ ε → 0 ≤ δ → δ < 1 / (n : ℝ) →
      ∃ N : ℕ, 2 ≤ N ∧ ∃ η : ℝ, 0 < η ∧ ∀ M : FinMechanism n N,
        Privacy.DifferentiallyPrivate ε (ENNReal.ofReal δ) M.law →
        ∃ y : Fin n → Fin N, (M.law y).real {r | (∃ i, y i ≤ r) ∧ ∃ i, r ≤ y i} < 1 - η :=
  Iff.rfl

/-- The cited Lemma 6.9 hypothesis unfolds to the printed statement. -/
theorem bnsv69_unfold : BNSV15Lemma69 ↔
    ∃ c : ℝ, 0 < c ∧ ∀ (m N : ℕ), 1 ≤ m → 2 ≤ N → ∀ ε δ : ℝ, 0 ≤ ε → ε ≤ 1 → 0 ≤ δ →
      δ ≤ 1 / (12 * ((m : ℝ) + 1)) → ∀ M : FinMechanism m N,
        Privacy.DifferentiallyPrivate ε (ENNReal.ofReal δ) M.law →
        (∀ y, 2 / 3 ≤ (M.law y).real {r | (∃ i, y i ≤ r) ∧ ∃ i, r ≤ y i}) →
        c * logStar N ≤ m :=
  Iff.rfl

/-! ## Probe 2: the random-entry mechanism -/

/-- Output a uniformly random entry of the input. -/
noncomputable def coordMech (n N : ℕ) [NeZero n] : FinMechanism n N where
  law y := (n : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (y i)
  prob y := ⟨by
    simp only [Measure.smul_apply, Measure.coe_finset_sum, Finset.sum_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast NeZero.ne n) (ENNReal.natCast_ne_top n)⟩

open Classical in
/-- Law of the random-entry mechanism on a set. -/
theorem coordMech_apply (n N : ℕ) [NeZero n] (y : Fin n → Fin N) (E : Set (Fin N)) :
    (coordMech n N).law y E =
      (n : ℝ≥0∞)⁻¹ * ((Finset.univ.filter fun i => y i ∈ E).card : ℝ≥0∞) := by
  classical
  simp only [coordMech, Measure.smul_apply, Measure.coe_finset_sum, Finset.sum_apply,
    Measure.dirac_apply, Set.indicator_apply, Pi.one_apply, smul_eq_mul]
  rw [Finset.sum_boole]

/-- The random-entry mechanism is `(0, 1/n)`-private. -/
theorem coordMech_private (n N : ℕ) [NeZero n] :
    (coordMech n N).IsPrivate 0 (1 / (n : ℝ)) := by
  classical
  intro u v ⟨j, hj⟩ E _
  rw [coordMech_apply, coordMech_apply, Real.exp_zero, ENNReal.ofReal_one, one_mul,
    one_div, ENNReal.ofReal_inv_of_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)),
    ENNReal.ofReal_natCast]
  have hsub : (Finset.univ.filter fun i => u i ∈ E) ⊆
      insert j (Finset.univ.filter fun i => v i ∈ E) := by
    intro i hi
    rw [Finset.mem_filter] at hi
    by_cases hij : i = j
    · exact Finset.mem_insert.2 (Or.inl hij)
    · refine Finset.mem_insert.2 (Or.inr (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩))
      rw [← hj i hij]
      exact hi.2
  have hcard : ((Finset.univ.filter fun i => u i ∈ E).card : ℝ≥0∞) ≤
      ((Finset.univ.filter fun i => v i ∈ E).card : ℝ≥0∞) + 1 := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  calc (n : ℝ≥0∞)⁻¹ * ((Finset.univ.filter fun i => u i ∈ E).card : ℝ≥0∞)
      ≤ (n : ℝ≥0∞)⁻¹ * (((Finset.univ.filter fun i => v i ∈ E).card : ℝ≥0∞) + 1) := by
        gcongr
    _ = _ := by rw [mul_add, mul_one]

/-- The random-entry mechanism always returns an interior point. -/
theorem coordMech_interior (n N : ℕ) [NeZero n] (y : Fin n → Fin N) :
    interiorProb (coordMech n N) y = 1 := by
  classical
  have hall : (Finset.univ.filter fun i => y i ∈ {r | InteriorAt y r}) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ => interiorAt_entry y i
  rw [interiorProb, measureReal_def, coordMech_apply, hall, Finset.card_univ, Fintype.card_fin,
    ENNReal.inv_mul_cancel (by exact_mod_cast NeZero.ne n) (ENNReal.natCast_ne_top n),
    ENNReal.toReal_one]

/-- (2c) Lemma 6.4 with `δ ≤ 1/n` in place of `δ < 1/n` is false (`n = 2`,
`ε = 0`, `δ = 1/2`). The strict inequality of `Lemma64InteriorPoint` is needed. -/
theorem lemma64_with_le_false : ¬ ∀ n : ℕ, 2 ≤ n → ∀ ε δ : ℝ, 0 ≤ ε → 0 ≤ δ → δ ≤ 1 / (n : ℝ) →
    ∃ N : ℕ, 2 ≤ N ∧ ∃ η : ℝ, 0 < η ∧ ∀ M : FinMechanism n N, M.IsPrivate ε δ →
      ∃ y : Fin n → Fin N, interiorProb M y < 1 - η := by
  intro h
  obtain ⟨N, -, η, hη, hM⟩ := h 2 le_rfl 0 (1 / (2 : ℕ)) le_rfl (by positivity) le_rfl
  obtain ⟨y, hy⟩ := hM (coordMech 2 N) (coordMech_private 2 N)
  rw [coordMech_interior] at hy
  linarith

/-- (2d) Lemma 6.9 with the weaker `δ ≤ 1/m` in place of `δ ≤ 1/(12(m+1))` is
false for every constant `c > 0` (`m = 1`, `ε = 0`, `δ = 1`, large `N`). -/
theorem lemma69_with_large_delta_false : ¬ ∃ c : ℝ, 0 < c ∧
    ∀ (m N : ℕ), 1 ≤ m → 2 ≤ N → ∀ ε δ : ℝ, 0 ≤ ε → ε ≤ 1 → 0 ≤ δ → δ ≤ 1 / (m : ℝ) →
      ∀ M : FinMechanism m N, M.IsPrivate ε δ → (∀ y, 2 / 3 ≤ interiorProb M y) →
        c * logStar N ≤ m := by
  rintro ⟨c, hc, h⟩
  obtain ⟨d, hd⟩ := exists_lt_logStar (⌈1 / c⌉₊)
  set N := max d 2 with hN
  have hlog : logStar d ≤ logStar N := logStar_mono (le_max_left _ _)
  have hb := h 1 N le_rfl (le_max_right _ _) 0 1 le_rfl zero_le_one zero_le_one
    (by norm_num) (coordMech 1 N) (by simpa using coordMech_private 1 N)
    (fun y => by rw [coordMech_interior]; norm_num)
  have h1 : 1 / c < (logStar N : ℝ) := by
    calc 1 / c ≤ (⌈1 / c⌉₊ : ℝ) := Nat.le_ceil _
      _ < (logStar d : ℝ) := by exact_mod_cast hd
      _ ≤ (logStar N : ℝ) := by exact_mod_cast hlog
  have h2 : 1 < c * (logStar N : ℝ) := by
    rw [div_lt_iff₀ hc] at h1
    linarith
  push_cast at hb
  linarith

/-! ## Probe 3: the `ε = 0` slices of both cited hypotheses -/

/-- Group privacy with `ε = 0`: `n` replacements cost `n δ` additively. -/
theorem eps_zero_group {n N : ℕ} {δ : ℝ} (M : FinMechanism n N) (hM : M.IsPrivate 0 δ)
    (u v : Fin n → Fin N) (E : Set (Fin N)) :
    M.law u E ≤ M.law v E + n * ENNReal.ofReal δ := by
  classical
  let w : ℕ → Fin n → Fin N := fun k i => if i.val < k then v i else u i
  have hw : ∀ k, M.law u E ≤ M.law (w k) E + k * ENNReal.ofReal δ := by
    intro k
    induction k with
    | zero =>
      have : w 0 = u := funext fun i => by simp [w]
      simp [this]
    | succ k ih =>
      by_cases hk : k < n
      · have hnb : Privacy.Neighbors (w k) (w (k + 1)) := by
          refine ⟨⟨k, hk⟩, fun i hi => ?_⟩
          have hik : i.val ≠ k := fun h => hi (Fin.ext h)
          simp only [w]
          by_cases h1 : i.val < k
          · rw [if_pos h1, if_pos (by omega)]
          · rw [if_neg h1, if_neg (by omega)]
        have step := hM (w k) (w (k + 1)) hnb E (MeasurableSet.of_discrete)
        rw [Real.exp_zero, ENNReal.ofReal_one, one_mul] at step
        calc M.law u E ≤ M.law (w k) E + k * ENNReal.ofReal δ := ih
          _ ≤ M.law (w (k + 1)) E + ENNReal.ofReal δ + k * ENNReal.ofReal δ := by gcongr
          _ = M.law (w (k + 1)) E + ((k + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal δ := by
            push_cast; ring
      · have heq : w (k + 1) = w k := funext fun i => by
          simp only [w]
          rw [if_pos (by omega), if_pos (by omega)]
        rw [heq]
        calc M.law u E ≤ M.law (w k) E + k * ENNReal.ofReal δ := ih
          _ ≤ M.law (w k) E + ((k + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal δ := by
            gcongr; exact_mod_cast Nat.le_succ k
  have hv : w n = v := funext fun i => by simp [w]
  simpa [hv] using hw n

/-- For a constant input `a` (with `n ≥ 1`), the only interior point is `a`. -/
theorem interior_const {n N : ℕ} (hn : 1 ≤ n) (a : Fin N) :
    {r | InteriorAt (fun _ : Fin n => a) r} = {a} := by
  ext r
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, InteriorAt]
  constructor
  · rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
    exact le_antisymm h2 h1
  · rintro rfl
    exact ⟨⟨⟨0, hn⟩, le_rfl⟩, ⟨⟨0, hn⟩, le_rfl⟩⟩

/-- With `ε = 0`, two distinct constant inputs cannot both be answered well:
the two interior probabilities sum to at most `1 + n δ`. -/
theorem eps_zero_interior_sum {n N : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (M : FinMechanism n N) (hM : M.IsPrivate 0 δ) {a b : Fin N} (hab : a ≠ b) :
    interiorProb M (fun _ => a) + interiorProb M (fun _ => b) ≤ 1 + n * δ := by
  have hA := interior_const (n := n) hn a
  have hB := interior_const (n := n) hn b
  simp only [interiorProb, hA, hB]
  haveI := M.prob (fun _ => a)
  haveI := M.prob (fun _ => b)
  have hg := eps_zero_group M hM (fun _ => a) (fun _ => b) {a}
  have hfin : M.law (fun _ => b) {a} + n * ENNReal.ofReal δ ≠ ⊤ := by finiteness
  have hg' := ENNReal.toReal_mono hfin hg
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_ofReal hδ0] at hg'
  have hu : (M.law (fun _ => b)).real {a} + (M.law (fun _ => b)).real {b} ≤ 1 := by
    rw [← measureReal_union (by simpa using hab) (measurableSet_singleton _)]
    exact measureReal_le_one
  change (M.law (fun _ => a)).real {a} ≤ (M.law (fun _ => b)).real {a} + n * δ at hg'
  linarith

/-- (3a) `Lemma64InteriorPoint` holds at `ε = 0` (for every `n ≥ 1`), with
`N = 2` and `η = (1 - nδ)/4`. -/
theorem lemma64_eps_zero : ∀ n : ℕ, 1 ≤ n → ∀ δ : ℝ, 0 ≤ δ → δ < 1 / (n : ℝ) →
    ∃ N : ℕ, 2 ≤ N ∧ ∃ η : ℝ, 0 < η ∧ ∀ M : FinMechanism n N, M.IsPrivate 0 δ →
      ∃ y : Fin n → Fin N, interiorProb M y < 1 - η := by
  intro n hn δ hδ0 hδ
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hnd : n * δ < 1 := by
    rw [lt_div_iff₀ hnpos] at hδ
    linarith
  refine ⟨2, le_rfl, (1 - n * δ) / 4, by linarith, fun M hM => ?_⟩
  by_contra hcon
  push_neg at hcon
  have hs := eps_zero_interior_sum hn hδ0 M hM (a := 0) (b := 1) (by decide)
  have h0 := hcon (fun _ => 0)
  have h1 := hcon (fun _ => 1)
  linarith

/-- (3b) At `ε = 0` the premise of `BNSV15Lemma69` is never met
(`N ≥ 2`, `δ ≤ 1/(12(m+1))`), so the `ε = 0` slice of `BNSV15Lemma69` holds
for every constant. -/
theorem lemma69_eps_zero (m N : ℕ) (hm : 1 ≤ m) (hN : 2 ≤ N) (δ : ℝ) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / (12 * ((m : ℝ) + 1))) (M : FinMechanism m N) (hM : M.IsPrivate 0 δ) :
    ¬ ∀ y, 2 / 3 ≤ interiorProb M y := by
  intro hacc
  have hab : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by simp
  have hs := eps_zero_interior_sum hm hδ0 M hM hab
  have h0 := hacc (fun _ => ⟨0, by omega⟩)
  have h1 := hacc (fun _ => ⟨1, by omega⟩)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hmd : m * δ ≤ 1 / 12 := by
    have h12 : (0 : ℝ) < 12 * ((m : ℝ) + 1) := by positivity
    rw [le_div_iff₀ h12] at hδ
    nlinarith
  linarith

/-- The `ε = 0` slice of `BNSV15Lemma69` holds for every constant. -/
theorem bnsv69_eps_zero_slice (c : ℝ) : ∀ (m N : ℕ), 1 ≤ m → 2 ≤ N → ∀ δ : ℝ, 0 ≤ δ →
    δ ≤ 1 / (12 * ((m : ℝ) + 1)) → ∀ M : FinMechanism m N, M.IsPrivate 0 δ →
    (∀ y, 2 / 3 ≤ interiorProb M y) → c * logStar N ≤ m :=
  fun m N hm hN δ hδ0 hδ M hM hacc => (lemma69_eps_zero m N hm hN δ hδ0 hδ M hM hacc).elim

/-! ## Probe 4: the premise of `BNSV15Lemma69` is satisfiable -/

/-- Randomized response on `[2]` with one sample: the entry with probability
`2/3`, the other point with probability `1/3`. -/
noncomputable def rr : FinMechanism 1 2 where
  law y := (3 : ℝ≥0∞)⁻¹ • (Measure.dirac (y 0) + (Measure.dirac 0 + Measure.dirac 1))
  prob y := ⟨by
    simp only [Measure.smul_apply, Measure.add_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul]
    rw [show (1 : ℝ≥0∞) + (1 + 1) = 3 by norm_num]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

/-- Randomized response on `[2]` is `(1, 0)`-private. -/
theorem rr_private : rr.IsPrivate 1 0 := by
  intro u v _ E _
  simp only [rr, Measure.smul_apply, Measure.add_apply, smul_eq_mul, ENNReal.ofReal_zero,
    add_zero]
  have hle : Measure.dirac (u 0) E ≤ Measure.dirac (0 : Fin 2) E + Measure.dirac (1 : Fin 2) E := by
    have : u 0 = 0 ∨ u 0 = 1 := by
      rcases Fin.exists_fin_two.mp ⟨u 0, rfl⟩ with h | h <;> simp [h]
    rcases this with h | h <;> rw [h] <;> simp
  have he : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp 1) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (1 : ℝ)])
  set s := Measure.dirac (0 : Fin 2) E + Measure.dirac (1 : Fin 2) E
  calc (3 : ℝ≥0∞)⁻¹ * (Measure.dirac (u 0) E + s) ≤ (3 : ℝ≥0∞)⁻¹ * (s + s) := by gcongr
    _ = 2 * ((3 : ℝ≥0∞)⁻¹ * s) := by ring
    _ ≤ 2 * ((3 : ℝ≥0∞)⁻¹ * (Measure.dirac (v 0) E + s)) := by gcongr; exact le_add_self
    _ ≤ ENNReal.ofReal (Real.exp 1) * ((3 : ℝ≥0∞)⁻¹ * (Measure.dirac (v 0) E + s)) := by
        gcongr

/-- Randomized response returns the interior point with probability `2/3`. -/
theorem rr_interior (y : Fin 1 → Fin 2) : interiorProb rr y = 2 / 3 := by
  have hy : y = fun _ => y 0 := funext fun i => by rw [Subsingleton.elim i 0]
  have hs : {r | InteriorAt y r} = {y 0} := by
    rw [hy]; exact interior_const le_rfl (y 0)
  rw [interiorProb, hs, measureReal_def]
  simp only [rr, Measure.smul_apply, Measure.add_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_singleton (y 0))]
  have h01 : Measure.dirac (0 : Fin 2) {y 0} + Measure.dirac (1 : Fin 2) {y 0} = 1 := by
    rcases Fin.exists_fin_two.mp ⟨y 0, rfl⟩ with h | h <;> simp [h]
  rw [h01, ENNReal.toReal_mul, ENNReal.toReal_inv]
  norm_num

/-- (4) The premise of `BNSV15Lemma69` holds for `m = 1`, `N = 2`, `ε = 1`,
`δ = 0`, so the hypothesis is not vacuous; its constant is at most `1`. -/
theorem bnsv69_premise_satisfiable :
    ∃ M : FinMechanism 1 2, M.IsPrivate 1 0 ∧ ∀ y, 2 / 3 ≤ interiorProb M y :=
  ⟨rr, rr_private, fun y => (rr_interior y).ge⟩

/-- Any constant satisfying the `BNSV15Lemma69` bound is at most `1`. -/
theorem bnsv69_constant_le_one (c : ℝ) (hc : ∀ (m N : ℕ), 1 ≤ m → 2 ≤ N → ∀ ε δ : ℝ, 0 ≤ ε →
    ε ≤ 1 → 0 ≤ δ → δ ≤ 1 / (12 * ((m : ℝ) + 1)) → ∀ M : FinMechanism m N, M.IsPrivate ε δ →
      (∀ y, 2 / 3 ≤ interiorProb M y) → c * logStar N ≤ m) : c ≤ 1 := by
  have h := hc 1 2 le_rfl le_rfl 1 0 zero_le_one le_rfl le_rfl (by positivity) rr rr_private
    (fun y => (rr_interior y).ge)
  rw [logStar_two] at h
  simpa using h

/-! ## Probe 5: Theorem 5.17 needs `0 ≤ δ` -/

/-- `{ℕ}` is a class of uniformly unbounded size. -/
theorem uus_univ_probe : UUS ({Set.univ} : LanguageClass ℕ) := by
  intro L hL
  rw [Set.mem_singleton_iff.mp hL]
  exact Set.infinite_univ

/-- Without `0 ≤ δ` the statement of `theorem_5_17` is false: with `δ = -1`,
`η = 1`, the input mechanism (constant `ℕ`) is `(0, -1)`-private because
`ofReal (-1) = 0`, and the output would be a pure-private uniform generator for
`{ℕ}`, which `pure_private_impossible` rules out. -/
theorem theorem_5_17_needs_nonneg_delta : ¬ ∀ (A : SetMechanism ℕ 1) (ε δ : ℝ),
    IsPrivate ε δ A → (∀ S, A.law S {Z | Z.Infinite} = 1) → ∀ η : ℝ, 0 < η →
    ∃ (κ : (Fin 1 → ℕ) → ProbabilityTheory.Kernel (Set ℕ) (Set ℕ)) (B : SetMechanism ℕ 1),
      (∀ S, ProbabilityTheory.IsMarkovKernel (κ S)) ∧
      (∀ S, B.law S = (A.law S).bind (κ S)) ∧
      (∀ S (K : Set ℕ), K.Infinite → κ S K {Z | Z.Infinite ∧ Z ⊆ K \ Set.range S} = 1) ∧
      IsPrivate ε (δ + η) B := by
  intro h
  let A := constMechanism 1 (Set.univ : Set ℕ)
  have hpA : IsPrivate 0 (-1) A := by
    have h0 := constMechanism_private 1 (Set.univ : Set ℕ)
    unfold IsPrivate at h0 ⊢
    rwa [ENNReal.ofReal_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0), ← ENNReal.ofReal_zero]
  have hinf : ∀ S, A.law S {Z | Z.Infinite} = 1 := fun S =>
    Measure.dirac_apply_of_mem Set.infinite_univ
  obtain ⟨κ, B, -, hB, hgood, hpB⟩ := h A 0 (-1) hpA hinf 1 one_pos
  have hpB0 : IsPrivate 0 0 B := by simpa using hpB
  have hgen : IsUniformGenerator ({Set.univ} : LanguageClass ℕ) 1 B := by
    intro L hL S _ _
    rw [Set.mem_singleton_iff.mp hL, hB S]
    change ((Measure.dirac Set.univ).bind (κ S)) _ = 1
    rw [Measure.dirac_bind (κ S).measurable]
    exact hgood S Set.univ Set.infinite_univ
  exact pure_private_impossible (C := ({Set.univ} : LanguageClass ℕ)) ⟨Set.univ, rfl⟩ uus_univ_probe
    le_rfl 0 ⟨B, hpB0, hgen⟩

end AuditProbes

end GenLimit.PrivateUniformGeneration.Probes
