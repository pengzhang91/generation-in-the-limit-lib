import GenLimit.Paper46_PACLearningToSample.Proofs.Samples

/-!
# P46 proofs: Lemma 6.18 (blueprint NF1–NF5)

Both data sets are the multiset of the non-`⊥` outcomes of `N₀` i.i.d. draws
of a one-draw law (`simulatedOne`, `filteredOne`); the one-draw laws are
within `(1 − w)(α_g + p δ_gen)` (NF3), and subadditivity (SA1) and data
processing (TV13) finish.
-/

namespace GenLimit.PACLearningToSample.Proofs

open GenLimit.DiscreteIID GenLimit.PACLearningToSample
open scoped ENNReal NNReal

noncomputable section

universe u

variable {α : Type u}

/-- One draw of the simulated data (the same law as `Results.simulatedOne`). -/
def simOne [Inhabited α] (Lstar : Finset α) (Dgen : PMF α) (w p : ℝ≥0)
    (hw : w ≤ 1) (hp : p ≤ 1) : PMF (Option (α × Bool)) :=
  (PMF.bernoulli w hw).bind fun b =>
    if b then (uniformOn Lstar).map fun x => some (x, true)
    else (PMF.bernoulli p hp).bind fun keep =>
      if keep then Dgen.map fun x => some (x, false) else PMF.pure none

/-- One draw of the ideal filtered data: `x ∼ w U⁺_{L*} + (1 − w) U⁺_g`,
labeled by `L*`, a negative kept with probability `p`. -/
def filteredOne [Inhabited α] [DecidableEq α] (Lstar g : Finset α) (w p : ℝ≥0) (hw : w ≤ 1)
    (hp : p ≤ 1) : PMF (Option (α × Bool)) :=
  (mixture w hw (uniformOn Lstar) (uniformOn g)).bind fun x =>
    if x ∈ Lstar then PMF.pure (some (x, true))
    else (PMF.bernoulli p hp).map fun keep => if keep then some (x, false) else none

/-- The multiset of non-`⊥` outcomes. -/
def keptMultiset (l : List (Option (α × Bool))) : Multiset (α × Bool) :=
  ((l.filterMap id : List (α × Bool)) : Multiset (α × Bool))

theorem bind_congr_support {β γ : Type*} (q : PMF β) (f f' : β → PMF γ)
    (h : ∀ a ∈ q.support, f a = f' a) : q.bind f = q.bind f' := by
  ext y
  simp only [PMF.bind_apply]
  congr 1
  funext a
  by_cases ha : q a = 0
  · simp [ha]
  · rw [h a ((PMF.mem_support_iff _ _).mpr ha)]

/-! ### Binomial counts as laws on `ℕ` (for NF1) -/

/-- `Bin(n, w)` as a law on `ℕ`. -/
def binN (w : ℝ≥0) (hw : w ≤ 1) (n : ℕ) : PMF ℕ := (PMF.binomial w hw n).map Fin.val

theorem binN_apply (w : ℝ≥0) (hw : w ≤ 1) (n k : ℕ) :
    binN w hw n k = (w : ℝ≥0∞) ^ k * (1 - (w : ℝ≥0∞)) ^ (n - k) * (n.choose k : ℝ≥0∞) := by
  unfold binN
  rw [PMF.map_apply]
  by_cases hk : k ≤ n
  · rw [tsum_eq_single (⟨k, by omega⟩ : Fin (n + 1))]
    · rw [if_pos rfl, PMF.binomial_apply]
      simp
    · intro i hi
      rw [if_neg]
      intro h
      exact hi (Fin.ext h.symm)
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp only [Nat.cast_zero, mul_zero]
    apply ENNReal.tsum_eq_zero.mpr
    intro i
    rw [if_neg]
    intro h
    have := i.isLt
    omega

theorem le_of_mem_support_binN (w : ℝ≥0) (hw : w ≤ 1) (n a : ℕ) (ha : a ∈ (binN w hw n).support) :
    a ≤ n := by
  by_contra h
  rw [PMF.mem_support_iff, binN_apply, Nat.choose_eq_zero_of_lt (by omega)] at ha
  simp at ha

theorem map_add_apply (q : PMF ℕ) (m k : ℕ) :
    (q.map fun j => j + m) k = if m ≤ k then q (k - m) else 0 := by
  rw [PMF.map_apply]
  split_ifs with h
  · rw [tsum_eq_single (k - m)]
    · rw [if_pos (by omega)]
    · intro j hj
      rw [if_neg (by omega)]
  · exact ENNReal.tsum_eq_zero.mpr fun j => if_neg (by omega)

/-- Pascal's rule for the binomial law. -/
theorem binN_succ (w : ℝ≥0) (hw : w ≤ 1) (n : ℕ) :
    binN w hw (n + 1) =
      (PMF.bernoulli w hw).bind fun c => (binN w hw n).map fun j => j + cond c 1 0 := by
  ext k
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp only [cond_true, cond_false, map_add_apply, PMF.bernoulli_apply, zero_le, if_true,
    Nat.sub_zero, binN_apply, ENNReal.coe_sub, ENNReal.coe_one]
  rcases k with _ | j
  · simp only [Nat.choose_zero_right, pow_zero, Nat.sub_zero, Nat.cast_one, mul_one, one_mul,
      Nat.le_zero, one_ne_zero, if_false]
    ring
  · rw [if_pos (by omega), Nat.add_sub_cancel, Nat.choose_succ_succ', Nat.succ_sub_succ]
    by_cases hj : j < n
    · obtain ⟨m, rfl⟩ : ∃ m, n = j + 1 + m := ⟨n - (j + 1), by omega⟩
      rw [show j + 1 + m - j = m + 1 by omega, show j + 1 + m - (j + 1) = m by omega]
      push_cast
      ring
    · rw [Nat.choose_eq_zero_of_lt (show n < j + 1 by omega)]
      push_cast
      ring

/-- The simulated data with fixed counts. -/
def simCounts [Inhabited α] (Lstar : Finset α) (Dgen : PMF α) (a b : ℕ) :
    PMF (Multiset (α × Bool)) :=
  (samples (uniformOn Lstar) a).bind fun xp =>
    (samples Dgen b).map fun xm =>
      ((labelAll true xp ++ labelAll false xm : List (α × Bool)) : Multiset (α × Bool))

theorem simCounts_succ_left [Inhabited α] (Lstar : Finset α) (Dgen : PMF α) (a b : ℕ) :
    simCounts Lstar Dgen (a + 1) b =
      (uniformOn Lstar).bind fun x => (simCounts Lstar Dgen a b).map fun T => (x, true) ::ₘ T := by
  unfold simCounts
  rw [samples, PMF.bind_bind]
  congr 1
  funext x
  rw [PMF.bind_map, PMF.map_bind]
  congr 1
  funext xp
  simp only [Function.comp_apply]
  rw [PMF.map_comp]
  rfl

theorem simCounts_succ_right [Inhabited α] (Lstar : Finset α) (Dgen : PMF α) (a b : ℕ) :
    simCounts Lstar Dgen a (b + 1) =
      Dgen.bind fun x => (simCounts Lstar Dgen a b).map fun T => (x, false) ::ₘ T := by
  unfold simCounts
  simp_rw [samples, PMF.map_bind]
  rw [PMF.bind_comm]
  congr 1
  funext x
  congr 1
  funext xp
  rw [PMF.map_comp, PMF.map_comp]
  congr 1
  funext xm
  simp only [Function.comp_apply, labelAll, List.map_cons]
  rw [Multiset.cons_coe]
  exact Multiset.coe_eq_coe.mpr List.perm_middle

theorem simulatedData_eq_binN [Inhabited α] (Lstar : Finset α) (Dgen : PMF α) (w p : ℝ≥0)
    (hw : w ≤ 1) (hp : p ≤ 1) (N : ℕ) :
    simulatedData Lstar Dgen w p hw hp N =
      (binN w hw N).bind fun a => (binN p hp (N - a)).bind fun b => simCounts Lstar Dgen a b := by
  unfold simulatedData binN simCounts
  simp only [PMF.bind_map, Function.comp_def]

/-- The kernel of `filteredOne`. -/
def filtK [DecidableEq α] (Lstar : Finset α) (p : ℝ≥0) (hp : p ≤ 1) (x : α) :
    PMF (Option (α × Bool)) :=
  if x ∈ Lstar then PMF.pure (some (x, true))
  else (PMF.bernoulli p hp).map fun keep => if keep then some (x, false) else none

/-- Add one outcome to a kept multiset. -/
def keptCons (o : Option (α × Bool)) (T : Multiset (α × Bool)) : Multiset (α × Bool) :=
  match o with
  | some e => e ::ₘ T
  | none => T

theorem keptMultiset_cons (o : Option (α × Bool)) (l : List (Option (α × Bool))) :
    keptMultiset (o :: l) = keptCons o (keptMultiset l) := by
  cases o <;> simp [keptMultiset, keptCons]

theorem negFilter_cons_label [DecidableEq α] (Lstar : Finset α) (p : ℝ≥0) (hp : p ≤ 1) (x : α)
    (rest : List (α × Bool)) :
    negFilter p hp ((x, decide (x ∈ Lstar)) :: rest) =
      (negFilter p hp rest).bind fun T => (filtK Lstar p hp x).map fun o => keptCons o T := by
  rw [negFilter]
  congr 1
  funext T
  by_cases hx : x ∈ Lstar
  · simp only [hx, decide_true, if_true, filtK, PMF.pure_map, keptCons]
  · simp only [hx, decide_false, filtK, if_false, PMF.map_comp, Bool.false_eq_true]
    congr 1
    funext keep
    cases keep <;> rfl

theorem bind_map_comm {β γ δ : Type*} (S : PMF β) (Q : PMF γ) (f : γ → β → δ) :
    (S.bind fun T => Q.map fun o => f o T) = Q.bind fun o => S.map (f o) := by
  simp only [← PMF.bind_pure_comp]
  exact PMF.bind_comm S Q _

theorem samples_map_kept_succ (q : PMF (Option (α × Bool))) (n : ℕ) :
    (samples q (n + 1)).map keptMultiset =
      q.bind fun o => ((samples q n).map keptMultiset).map (keptCons o) := by
  rw [samples, PMF.map_bind]
  congr 1
  funext o
  rw [PMF.map_comp, PMF.map_comp]
  congr 1
  funext l
  exact keptMultiset_cons o l

/-- NF1 (`simulatedData_eq`). -/
theorem simulatedData_eq' [Inhabited α] (Lstar : Finset α) (Dgen : PMF α) (w p : ℝ≥0)
    (hw : w ≤ 1) (hp : p ≤ 1) (N₀ : ℕ) :
    simulatedData Lstar Dgen w p hw hp N₀ =
      (samples (simOne Lstar Dgen w p hw hp) N₀).map keptMultiset := by
  rw [simulatedData_eq_binN]
  induction N₀ with
  | zero =>
    have h0 : ∀ (q : ℝ≥0) (hq : q ≤ 1), binN q hq 0 = PMF.pure 0 := by
      intro q hq
      ext k
      rw [binN_apply, PMF.pure_apply]
      rcases k with _ | k <;> simp
    simp [h0, simCounts, samples, keptMultiset, labelAll, PMF.pure_map]
  | succ n ih =>
    set L := (binN w hw n).bind fun a => (binN p hp (n - a)).bind fun b =>
      simCounts Lstar Dgen a b with hL
    rw [samples_map_kept_succ, ← ih, binN_succ, PMF.bind_bind]
    unfold simOne
    rw [PMF.bind_bind]
    congr 1
    funext c
    rw [PMF.bind_map]
    cases c
    · simp only [cond_false, add_zero, Bool.false_eq_true, if_false, Function.comp_def]
      rw [PMF.bind_bind]
      have hstep : ∀ a ∈ (binN w hw n).support,
          ((binN p hp (n + 1 - a)).bind fun b => simCounts Lstar Dgen a b) =
            (PMF.bernoulli p hp).bind fun d =>
              (binN p hp (n - a)).bind fun b => simCounts Lstar Dgen a (b + cond d 1 0) := by
        intro a ha
        have hle := le_of_mem_support_binN w hw n a ha
        rw [show n + 1 - a = n - a + 1 by omega, binN_succ, PMF.bind_bind]
        congr 1
        funext d
        rw [PMF.bind_map]
        rfl
      rw [bind_congr_support _ _ _ hstep, PMF.bind_comm]
      congr 1
      funext d
      cases d
      · simp only [cond_false, add_zero, Bool.false_eq_true, if_false, PMF.pure_bind]
        have hid : (keptCons none : Multiset (α × Bool) → Multiset (α × Bool)) = id := by
          funext T; rfl
        rw [hid, PMF.map_id]
      · simp only [cond_true, if_true, simCounts_succ_right, PMF.bind_map]
        have e1 : ∀ a, ((binN p hp (n - a)).bind fun b => Dgen.bind fun x =>
            (simCounts Lstar Dgen a b).map fun T => (x, false) ::ₘ T) =
            Dgen.bind fun x => ((binN p hp (n - a)).bind fun b =>
              simCounts Lstar Dgen a b).map fun T => (x, false) ::ₘ T := by
          intro a
          rw [PMF.bind_comm]
          congr 1
          funext x
          rw [PMF.map_bind]
        simp only [e1]
        rw [PMF.bind_comm]
        congr 1
        funext x
        simp only [Function.comp_apply]
        rw [hL, PMF.map_bind]
        rfl
    · simp only [cond_true, if_true, PMF.bind_map, Function.comp_def, Nat.add_sub_add_right,
        simCounts_succ_left]
      have e1 : ∀ a, ((binN p hp (n - a)).bind fun b => (uniformOn Lstar).bind fun x =>
          (simCounts Lstar Dgen a b).map fun T => (x, true) ::ₘ T) =
          (uniformOn Lstar).bind fun x => ((binN p hp (n - a)).bind fun b =>
            simCounts Lstar Dgen a b).map fun T => (x, true) ::ₘ T := by
        intro a
        rw [PMF.bind_comm]
        congr 1
        funext x
        rw [PMF.map_bind]
      simp only [e1]
      rw [PMF.bind_comm]
      congr 1
      funext x
      rw [hL, PMF.map_bind]
      rfl

/-- NF2: the filtered data is the kept multiset of `N₀` i.i.d. ideal draws. -/
theorem filteredData_eq [Inhabited α] [DecidableEq α] (Lstar g : Finset α) (w p : ℝ≥0)
    (hw : w ≤ 1) (hp : p ≤ 1) (N₀ : ℕ) :
    filteredData Lstar g w p hw hp N₀ =
      (samples (filteredOne Lstar g w p hw hp) N₀).map keptMultiset := by
  have hfo : filteredOne Lstar g w p hw hp =
      (mixture w hw (uniformOn Lstar) (uniformOn g)).bind (filtK Lstar p hp) := rfl
  set M := mixture w hw (uniformOn Lstar) (uniformOn g) with hM
  set F := filteredOne Lstar g w p hw hp with hF
  unfold filteredData
  induction N₀ with
  | zero =>
    simp [samples, keptMultiset, negFilter, PMF.pure_map]
  | succ n ih =>
    rw [samples, samples, PMF.bind_bind, PMF.map_bind]
    calc (M.bind fun x => ((samples M n).map (List.cons x)).bind
            fun xs => negFilter p hp (xs.map fun x => (x, decide (x ∈ Lstar))))
        = M.bind fun x => ((samples M n).bind
            fun xs => negFilter p hp (xs.map fun x => (x, decide (x ∈ Lstar)))).bind
              fun T => (filtK Lstar p hp x).map fun o => keptCons o T := by
          congr 1
          funext x
          rw [PMF.bind_map, PMF.bind_bind]
          congr 1
          funext xs
          simp only [Function.comp_apply, List.map_cons]
          exact negFilter_cons_label Lstar p hp x _
      _ = M.bind fun x => ((samples F n).map keptMultiset).bind
              fun T => (filtK Lstar p hp x).map fun o => keptCons o T := by
          rw [ih]
      _ = M.bind fun x => (filtK Lstar p hp x).bind
              fun o => ((samples F n).map keptMultiset).map (keptCons o) := by
          congr 1
          funext x
          exact bind_map_comm _ _ _
      _ = F.bind fun o => ((samples F n).map (List.cons o)).map keptMultiset := by
          rw [hfo, PMF.bind_bind]
          congr 1
          funext x
          congr 1
          funext o
          rw [PMF.map_comp, PMF.map_comp]
          congr 1
          funext l
          exact (keptMultiset_cons o l).symm

theorem tvDist_self' {β : Type*} (q : PMF β) : tvDist q q = 0 := by
  simp [tvDist]

/-- Weighted version of TV11 over a finite index type. -/
theorem tvDist_bind_weighted {β γ : Type*} [Fintype β] (q : PMF β) (K₁ K₂ : β → PMF γ)
    (c : β → ℝ) (hc : ∀ a, tvDist (K₁ a) (K₂ a) ≤ c a) :
    tvDist (q.bind K₁) (q.bind K₂) ≤ ∑' a, (q a).toReal * c a := by
  apply tvDist_le_of_forall
  intro E
  rw [probability_bind_eq_tsum, probability_bind_eq_tsum, tsum_fintype, tsum_fintype,
    tsum_fintype, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro a _
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left ((probability_sub_le_tvDist _ _ E).trans (hc a))
    ENNReal.toReal_nonneg

theorem tsum_bernoulli_mul (w : ℝ≥0) (hw : w ≤ 1) (c : Bool → ℝ) :
    ∑' b, ((PMF.bernoulli w hw) b).toReal * c b = w * c true + (1 - w) * c false := by
  rw [tsum_fintype, Fintype.sum_bool]
  simp only [PMF.bernoulli_apply, cond_true, cond_false, ENNReal.coe_toReal]
  rw [NNReal.coe_sub hw, NNReal.coe_one]

/-- NF3: the one-draw laws are within `(1 − w)(α_g + p δ_gen)`. -/
theorem tvDist_simOne_filteredOne [Fintype α] [DecidableEq α] [Inhabited α]
    (Lstar g : Finset α) (hL : Lstar.Nonempty) (hg : g.Nonempty) (w p : ℝ≥0) (hw : w ≤ 1)
    (hp : p ≤ 1) (Dgen : PMF α) (δgen : ℝ) (hgen : tvDist (uniformOn g) Dgen ≤ δgen) :
    tvDist (simOne Lstar Dgen w p hw hp) (filteredOne Lstar g w p hw hp) ≤
      (1 - (w : ℝ)) * (probability (uniformOn g) ↑Lstar + p * δgen) := by
  classical
  set A : PMF (Option (α × Bool)) := (uniformOn Lstar).map fun x => some (x, true) with hAdef
  set Kf : α → PMF (Option (α × Bool)) := fun x => if x ∈ Lstar then PMF.pure (some (x, true))
    else (PMF.bernoulli p hp).map fun keep => if keep then some (x, false) else none with hKf
  set Kn : α → PMF (Option (α × Bool)) := fun x =>
    (PMF.bernoulli p hp).map fun keep => if keep then some (x, false) else none with hKn
  set Bs : PMF (Option (α × Bool)) := (PMF.bernoulli p hp).bind fun keep =>
    if keep then Dgen.map (fun x => some (x, false)) else PMF.pure none with hBs
  set Bg : PMF (Option (α × Bool)) := (PMF.bernoulli p hp).bind fun keep =>
    if keep then (uniformOn g).map (fun x => some (x, false)) else PMF.pure none with hBg
  have hA : (uniformOn Lstar).bind Kf = A := by
    rw [hAdef, ← PMF.bind_pure_comp]
    apply bind_congr_support
    intro x hx
    rw [support_uniformOn _ hL] at hx
    simp [hKf, Finset.mem_coe.mp hx]
  have hF : filteredOne Lstar g w p hw hp =
      (PMF.bernoulli w hw).bind fun b => if b then A else (uniformOn g).bind Kf := by
    unfold filteredOne mixture
    rw [PMF.bind_bind]
    congr 1
    funext b
    cases b
    · rfl
    · simp only [if_true]
      exact hA
  have hS : simOne Lstar Dgen w p hw hp =
      (PMF.bernoulli w hw).bind fun b => if b then A else Bs := rfl
  have hBgn : (uniformOn g).bind Kn = Bg := by
    rw [hKn, hBg]
    simp_rw [← PMF.bind_pure_comp]
    rw [PMF.bind_comm]
    congr 1
    funext keep
    cases keep
    · simp [PMF.bind_const]
    · simp [Function.comp_def]
  have h1 : tvDist Bs Bg ≤ p * δgen := by
    have := tvDist_bind_weighted (PMF.bernoulli p hp)
      (fun keep => if keep then Dgen.map (fun x => some (x, false)) else PMF.pure none)
      (fun keep => if keep then (uniformOn g).map (fun x => some (x, false)) else PMF.pure none)
      (fun keep => if keep then δgen else 0) (by
        intro keep
        cases keep
        · simp [tvDist_self']
        · simp only [if_true]
          refine (tvDist_map_le' _ _ _).trans ?_
          rw [tvDist_comm']
          exact hgen)
    rw [tsum_bernoulli_mul] at this
    simpa using this
  have h2 : tvDist Bg ((uniformOn g).bind Kf) ≤ probability (uniformOn g) ↑Lstar := by
    rw [← hBgn]
    have := tvDist_bind_weighted (uniformOn g) Kn Kf (fun x => if x ∈ Lstar then 1 else 0) (by
      intro x
      by_cases hx : x ∈ Lstar
      · simp only [if_pos hx]
        exact tvDist_le_one' _ _
      · simp only [if_neg hx]
        have : Kn x = Kf x := by simp [hKn, hKf, hx]
        rw [this, tvDist_self'])
    refine this.trans (le_of_eq ?_)
    rw [probability_eq_tsum]
    congr 1
    funext x
    by_cases hx : x ∈ Lstar <;> simp [hx, Set.indicator]
  have h3 : tvDist Bs ((uniformOn g).bind Kf) ≤ probability (uniformOn g) ↑Lstar + p * δgen := by
    linarith [tvDist_triangle' Bs Bg ((uniformOn g).bind Kf)]
  rw [hS, hF]
  have := tvDist_bind_weighted (PMF.bernoulli w hw)
    (fun b => if b then A else Bs) (fun b => if b then A else (uniformOn g).bind Kf)
    (fun b => if b then 0 else probability (uniformOn g) ↑Lstar + p * δgen) (by
      intro b
      cases b
      · simpa using h3
      · simp [tvDist_self'])
  rw [tsum_bernoulli_mul] at this
  simpa using this

/-- NF4 (`lemma_6_18`). -/
theorem lemma_6_18' [Fintype α] [DecidableEq α] [Inhabited α] (Lstar g : Finset α)
    (hL : Lstar.Nonempty) (hg : g.Nonempty) (w p : ℝ≥0) (hw0 : 0 < w) (hw : w < 1)
    (hp0 : 0 < p) (hp : p < 1) (N₀ : ℕ) (hN : 1 ≤ N₀) (Dgen : PMF α) (δgen : ℝ)
    (hgen : tvDist (uniformOn g) Dgen ≤ δgen) :
    tvDist (simulatedData Lstar Dgen w p hw.le hp.le N₀)
        (filteredData Lstar g w p hw.le hp.le N₀) ≤
      N₀ * (1 - (w : ℝ)) * (probability (uniformOn g) ↑Lstar + p * δgen) := by
  rw [simulatedData_eq', filteredData_eq]
  refine (tvDist_map_le' _ _ _).trans ?_
  refine (tvDist_samples_le' _ _ _).trans ?_
  have := tvDist_simOne_filteredOne Lstar g hL hg w p hw.le hp.le Dgen δgen hgen
  calc (N₀ : ℝ) * tvDist (simOne Lstar Dgen w p hw.le hp.le) (filteredOne Lstar g w p hw.le hp.le)
      ≤ N₀ * ((1 - (w : ℝ)) * (probability (uniformOn g) ↑Lstar + p * δgen)) :=
        mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
    _ = _ := by ring

end

end GenLimit.PACLearningToSample.Proofs
