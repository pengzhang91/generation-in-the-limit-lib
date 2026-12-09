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

/-- NF1 (`simulatedData_eq`). -/
theorem simulatedData_eq' [Inhabited α] (Lstar : Finset α) (Dgen : PMF α) (w p : ℝ≥0)
    (hw : w ≤ 1) (hp : p ≤ 1) (N₀ : ℕ) :
    simulatedData Lstar Dgen w p hw hp N₀ =
      (samples (simOne Lstar Dgen w p hw hp) N₀).map keptMultiset := by
  sorry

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

theorem bind_congr_support {β γ : Type*} (q : PMF β) (f f' : β → PMF γ)
    (h : ∀ a ∈ q.support, f a = f' a) : q.bind f = q.bind f' := by
  ext y
  simp only [PMF.bind_apply]
  congr 1
  funext a
  by_cases ha : q a = 0
  · simp [ha]
  · rw [h a ((PMF.mem_support_iff _ _).mpr ha)]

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
