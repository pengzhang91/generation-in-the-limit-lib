import GenLimit.Paper46_PACLearningToSample.Proofs.Uniform
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# P46 proofs: Algorithm 2 as printed fails (blueprint PC1–PC6)

The instance of `algorithm2_printed_counterexample`: `n = 1`,
`C = {x ↦ x₁, x ↦ −1}`, target `x ↦ x₁`, exact oracles with the ERM tie broken
towards `x ↦ x₁`, `ε = 99/100`, `δ = 1/2`, `α̂ = 1/2`.
-/

namespace GenLimit.PACLearningToSample.Proofs

open GenLimit.DiscreteIID GenLimit.PACLearningToSample
open scoped ENNReal NNReal

noncomputable section

/-- The target `x ↦ x₁`. -/
def pcTarget : Concept (Word 1) := fun x => x 0

/-- The all-negative concept `x ↦ −1`. -/
def pcFalse : Concept (Word 1) := fun _ => false

/-- The class `{x ↦ x₁, x ↦ −1}`. -/
def pcClass : Set (Concept (Word 1)) := {pcTarget, pcFalse}

/-- Exact oracles; ERM breaks ties towards the target. -/
def pcOracles : DensifierOracles (Word 1) where
  erm S := if empiricalError pcTarget S ≤ empiricalError pcFalse S then pcTarget else pcFalse
  gen fs _ := (uniformOn (interLang fs)).map some
  count fs _ _ := PMF.pure (mass (interLang fs))

theorem pc_lang_target : lang pcTarget = {fun _ => true} := by
  ext x
  simp only [lang, pcTarget, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro h; funext i; fin_cases i; exact h
  · rintro rfl; rfl

theorem pc_target_ne : (lang pcTarget).Nonempty := by
  rw [pc_lang_target]; exact Finset.singleton_nonempty _

theorem pc_mass : mass (lang pcTarget) = 1 / 2 := by
  rw [mass, pc_lang_target]
  simp

theorem pc_target_ne_false : pcTarget ≠ pcFalse := by
  intro h
  have := congrFun h (fun _ => true)
  simp [pcTarget, pcFalse] at this

/-- PC1. -/
theorem pc_ncard : pcClass.ncard = 2 := by
  exact Set.ncard_pair pc_target_ne_false

/-- PC2. -/
theorem pc_NPlus : alg2NPlus 1 2 (99 / 100) (1 / 2) = 6 := by
  unfold alg2NPlus
  rw [Nat.ceil_eq_iff (by norm_num)]
  have h16 : Real.log (4 * ((2 : ℕ) : ℝ) / (1 / 2)) = 4 * Real.log 2 := by
    rw [show 4 * ((2 : ℕ) : ℝ) / (1 / 2) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  rw [h16]
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  norm_num
  constructor <;> nlinarith

/-- PC3. -/
theorem pc_NMinus : alg2NMinus 1 2 (1 / 2) = 7 := by
  unfold alg2NMinus
  rw [Nat.ceil_eq_iff (by norm_num)]
  have h32 : Real.log (8 * ((1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) / (1 / 2)) = 5 * Real.log 2 := by
    rw [show 8 * ((1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) / (1 / 2) = 2 ^ 5 by norm_num, Real.log_pow]
    norm_num
  rw [h32]
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  norm_num
  constructor <;> nlinarith

theorem probability_pure_of_mem' {β : Type*} (b : β) (E : Set β) (h : b ∈ E) :
    probability (PMF.pure b) E = 1 := by
  unfold probability
  rw [PMF.toOuterMeasure_pure_apply, if_pos h]
  rfl

/-- PC4: the oracles meet Definitions 9–11 (for intersections of up to two
concepts). -/
theorem pc_oracles_spec :
    IsERMOracle pcClass pcOracles.erm ∧ IsApproxGeneratorForIntersections pcClass 2 pcOracles.gen ∧
      IsApproxCounterForIntersections pcClass 2 pcOracles.count := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro S
    by_cases h : empiricalError pcTarget S ≤ empiricalError pcFalse S
    · have he : pcOracles.erm S = pcTarget := by simp [pcOracles, h]
      rw [he]
      refine ⟨Set.mem_insert _ _, ?_⟩
      rintro c (rfl | rfl)
      · exact le_rfl
      · exact h
    · have he : pcOracles.erm S = pcFalse := by simp [pcOracles, h]
      rw [he]
      refine ⟨Set.mem_insert_of_mem _ rfl, ?_⟩
      rintro c (rfl | rfl)
      · omega
      · exact le_rfl
  · intro fs _ _ _ hne δ hδ
    refine ⟨uniformOn (interLang fs), ?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [uniformOn, dif_pos hne]
      exact PMF.uniformOfFinset_apply_of_notMem hne hx
    · intro x hx
      rw [uniformOn_apply_toReal _ hne, if_pos hx]
      have hc : (0 : ℝ) < (interLang fs).card := by exact_mod_cast hne.card_pos
      constructor
      · rw [div_le_div_iff_of_pos_right hc]
        rw [div_le_one (by linarith)]
        linarith
      · rw [div_le_div_iff_of_pos_right hc]
        linarith
    · simp [pcOracles, PMF.map_apply]
      positivity
    · intro x
      simp [pcOracles, PMF.map_apply]
      rw [tsum_eq_single x (fun b hb => if_neg (Ne.symm hb)), if_pos rfl]
  · intro fs _ _ _ ε δ hε hδ
    unfold CountSpec
    simp only [pcOracles]
    have hm : 0 ≤ mass (interLang fs) := by unfold mass; positivity
    rw [probability_pure_of_mem']
    · linarith
    · constructor
      · rw [div_le_iff₀ (by linarith)]
        nlinarith
      · nlinarith

theorem err_labelAll (c : Concept (Word 1)) (b : Bool) (S : List (Word 1)) :
    empiricalError c (labelAll b S) = S.countP fun x => c x != b := by
  simp only [empiricalError, labelAll, List.countP_map]
  rfl

theorem pc_erm_pos (S : List (Word 1)) (h : ∀ x ∈ S, pcTarget x = true) :
    pcOracles.erm (labelAll true S) = pcTarget := by
  have : empiricalError pcTarget (labelAll true S) = 0 := by
    rw [err_labelAll, List.countP_eq_zero]
    intro x hx
    simp [h x hx]
  simp [pcOracles, this]

theorem pc_erm_mixed (Sp Sn : List (Word 1)) (hp : ∀ x ∈ Sp, pcTarget x = true)
    (hn : ∀ x ∈ Sn, pcTarget x = true) (hlt : Sp.length < Sn.length) :
    pcOracles.erm (labelAll true Sp ++ labelAll false Sn) = pcFalse := by
  have h1 : empiricalError pcTarget (labelAll true Sp ++ labelAll false Sn) = Sn.length := by
    rw [empiricalError, List.countP_append, ← empiricalError, ← empiricalError, err_labelAll,
      err_labelAll, List.countP_eq_zero.mpr (fun x hx => by simp [hp x hx]),
      List.countP_eq_length.mpr (fun x hx => by simp [hn x hx])]
    simp
  have h2 : empiricalError pcFalse (labelAll true Sp ++ labelAll false Sn) = Sp.length := by
    rw [empiricalError, List.countP_append, ← empiricalError, ← empiricalError, err_labelAll,
      err_labelAll, List.countP_eq_length.mpr (fun x _ => by simp [pcFalse]),
      List.countP_eq_zero.mpr (fun x _ => by simp [pcFalse])]
    simp
  have : ¬ empiricalError pcTarget (labelAll true Sp ++ labelAll false Sn) ≤
      empiricalError pcFalse (labelAll true Sp ++ labelAll false Sn) := by
    rw [h1, h2]; omega
  simp only [pcOracles, if_neg this]

/-- PC5: every output of the printed algorithm on this instance has an empty
intersection. -/
theorem pc_output_empty (hs : List (Concept (Word 1)))
    (h : hs ∈ (algorithm2Printed pcOracles default (uniformOn (lang pcTarget)) 1 pcClass.ncard
      (99 / 100) (1 / 2) (1 / 2)).support) : interLang hs = ∅ := by
  classical
  rw [pc_ncard] at h
  unfold algorithm2Printed at h
  rw [PMF.mem_support_bind_iff] at h
  obtain ⟨Spos, hSpos, h⟩ := h
  obtain ⟨hlenp, hmemp⟩ := (samples_support _ _ _).mp hSpos
  rw [pc_NPlus] at hlenp
  have hpos : ∀ x ∈ Spos, pcTarget x = true := fun x hx => by
    have := hmemp x hx
    rw [support_uniformOn _ pc_target_ne] at this
    simpa [lang] using this
  rw [pc_erm_pos Spos hpos] at h
  rw [alg2PrintedRounds, PMF.mem_support_bind_iff] at h
  obtain ⟨Sneg, hSneg, h⟩ := h
  rw [PMF.mem_support_bind_iff] at h
  obtain ⟨a, -, h⟩ := h
  obtain ⟨hlenn, hmemn⟩ := (samples_support _ _ _).mp hSneg
  rw [pc_NMinus] at hlenn
  have hneg : ∀ x ∈ Sneg, pcTarget x = true := fun x hx => by
    have := hmemn x hx
    have hne' : (interLang [pcTarget]).Nonempty := ⟨fun _ => true, by simp [interLang, pcTarget]⟩
    simp only [genDraw, pcOracles, PMF.support_map, Set.mem_image] at this
    obtain ⟨o, ⟨y, hy, rfl⟩, rfl⟩ := this
    rw [support_uniformOn _ hne'] at hy
    simpa [interLang] using hy
  rw [pc_erm_mixed Spos Sneg hpos hneg (by omega)] at h
  have hhs : hs = [pcTarget, pcFalse] := by
    split_ifs at h
    · simpa using h
    · rw [alg2PrintedRounds] at h
      simpa using h
  subst hhs
  ext x
  simp [interLang, pcFalse]

/-- PC6 (`algorithm2_printed_counterexample`). -/
theorem algorithm2_printed_counterexample' :
    ∃ (C : Set (Concept (Word 1))) (O : DensifierOracles (Word 1)) (f : Concept (Word 1))
      (ε δ αhat : ℝ),
      IsERMOracle C O.erm ∧ IsApproxGeneratorForIntersections C 2 O.gen ∧
      IsApproxCounterForIntersections C 2 O.count ∧ f ∈ C ∧ (lang f).Nonempty ∧
      0 < ε ∧ ε < 1 ∧ 0 < δ ∧ δ < 1 ∧
      mass (lang f) ≤ αhat ∧ αhat ≤ (1 + ε) * mass (lang f) ∧
      probability (algorithm2Printed O default (uniformOn (lang f)) 1 C.ncard ε δ αhat)
        {hs | 1 - ε ≤ probability (uniformOn (lang f)) ↑(interLang hs)} < 1 - δ := by
  obtain ⟨h1, h2, h3⟩ := pc_oracles_spec
  refine ⟨pcClass, pcOracles, pcTarget, 99 / 100, 1 / 2, 1 / 2, h1, h2, h3,
    Set.mem_insert _ _, pc_target_ne, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [pc_mass], by rw [pc_mass]; norm_num, ?_⟩
  have h0 : probability (algorithm2Printed pcOracles default (uniformOn (lang pcTarget)) 1
      pcClass.ncard (99 / 100) (1 / 2) (1 / 2))
      {hs | 1 - 99 / 100 ≤ probability (uniformOn (lang pcTarget)) ↑(interLang hs)} = 0 := by
    rw [← probability_inter_support]
    have he : {hs | 1 - 99 / 100 ≤ probability (uniformOn (lang pcTarget)) ↑(interLang hs)} ∩
        (algorithm2Printed pcOracles default (uniformOn (lang pcTarget)) 1
          pcClass.ncard (99 / 100) (1 / 2) (1 / 2)).support = ∅ := by
      ext hs
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hp hs'
      rw [pc_output_empty hs hs'] at hp
      simp [probability] at hp
      norm_num at hp
    rw [he]
    simp [probability]
  rw [h0]
  norm_num

end

end GenLimit.PACLearningToSample.Proofs
