import GenLimit.Paper38_HallucinationRates.ActiveBinnedLanguages

/-! # The canonical input positions of an active binned language

Only the positions are fixed in advance. Labels and optional tokens may be
chosen adaptively before their positions are reached. The first three
positions in each active layer are its mandatory tokens.
-/

namespace GenLimit.HallucinationRates

open GenLimit.Generic GenLimit.Support
open scoped Classical

abbrev ActivePosition := Σ i, Fin (activeLayer i + 1)

noncomputable def activePositionOrder : ActivePosition ≃ ℕ :=
  FiniteBlocks.equivNat (fun i => activeLayer i + 1) (fun _ => Nat.zero_lt_succ _)

@[simp] theorem activePositionOrder_apply (v : ActivePosition) :
    activePositionOrder v = activeBoundary v.1 + v.2.val := rfl

noncomputable def activeToken (D : BinnedData (breadthBudget 1)) (v : ActivePosition) : ℕ :=
  if v.2.val < 3 then v.2.val else D.optionalToken (activeLayer v.1) (v.2.val - 3)

noncomputable def activeWord (D : BinnedData (breadthBudget 1)) (v : ActivePosition) : BlockWord :=
  (activeLayer v.1, D.label (activeLayer v.1), activeToken D v)

theorem activePosition_optional_bound (v : ActivePosition) :
    v.2.val - 3 < (breadthBudget 1).errors (activeLayer v.1) - 1 := by
  have hs := (breadthBudget 1).safeSize_add_errors (activeLayer v.1)
  rw [active_safeSize] at hs
  have hk := v.2.isLt
  have hi : 4 ≤ activeLayer v.1 := by dsimp [activeLayer]; omega
  omega

theorem activeToken_small (D : BinnedData (breadthBudget 1)) (v : ActivePosition)
    (hv : v.2.val < 3) : activeToken D v = v.2.val := if_pos hv

theorem activeToken_large (D : BinnedData (breadthBudget 1)) (v : ActivePosition)
    (hv : 3 ≤ v.2.val) : 3 ≤ activeToken D v := by
  rw [activeToken, if_neg (by omega)]
  simpa only [active_safeSize] using D.optionalToken_ge (activeLayer v.1) (v.2.val - 3)

theorem activeToken_bin (D : BinnedData (breadthBudget 1)) (v : ActivePosition)
    (hv : 3 ≤ v.2.val) :
    (activeToken D v - 3) / binSize (activeLayer v.1) = v.2.val - 3 := by
  rw [activeToken, if_neg (by omega)]
  simpa only [active_safeSize] using
    D.optionalToken_bin (activeLayer v.1) (v.2.val - 3) (activePosition_optional_bound v)

theorem activeToken_injective (D : BinnedData (breadthBudget 1)) (i : ℕ) :
    Function.Injective (fun k : Fin (activeLayer i + 1) => activeToken D ⟨i, k⟩) := by
  intro a b hab
  change activeToken D ⟨i, a⟩ = activeToken D ⟨i, b⟩ at hab
  apply Fin.ext
  by_cases ha : a.val < 3
  · rw [activeToken_small D ⟨i, a⟩ ha] at hab
    by_cases hb : b.val < 3
    · rwa [activeToken_small D ⟨i, b⟩ hb] at hab
    · have hh := activeToken_large D ⟨i, b⟩ (by change 3 ≤ b.val; omega)
      change 3 ≤ activeToken D ⟨i, b⟩ at hh
      change a.val = activeToken D ⟨i, b⟩ at hab
      omega
  · by_cases hb : b.val < 3
    · rw [activeToken_small D ⟨i, b⟩ hb] at hab
      have hh := activeToken_large D ⟨i, a⟩ (by change 3 ≤ a.val; omega)
      change 3 ≤ activeToken D ⟨i, a⟩ at hh
      change activeToken D ⟨i, a⟩ = b.val at hab
      omega
    · have hh := congrArg (fun k => (k - 3) / binSize (activeLayer i)) hab
      change (activeToken D ⟨i, a⟩ - 3) / binSize (activeLayer i) =
        (activeToken D ⟨i, b⟩ - 3) / binSize (activeLayer i) at hh
      have hA := activeToken_bin D ⟨i, a⟩ (by change 3 ≤ a.val; omega)
      have hB := activeToken_bin D ⟨i, b⟩ (by change 3 ≤ b.val; omega)
      change (activeToken D ⟨i, a⟩ - 3) / binSize (activeLayer i) = a.val - 3 at hA
      change (activeToken D ⟨i, b⟩ - 3) / binSize (activeLayer i) = b.val - 3 at hB
      rw [hA, hB] at hh
      change a.val - 3 = b.val - 3 at hh
      omega

theorem activeWord_injective (D : BinnedData (breadthBudget 1)) :
    Function.Injective (activeWord D) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ hab
  have hi : i = j := activeLayer_injective (congrArg Prod.fst hab)
  subst j
  have hk := activeToken_injective D i (congrArg (fun w : BlockWord => w.2.2) hab)
  subst b
  rfl

theorem activeWord_mem (D : BinnedData (breadthBudget 1)) (v : ActivePosition) :
    activeWord D v ∈ activeBinnedLanguage D := by
  refine ⟨⟨rfl, ?_⟩, v.1, rfl⟩
  apply (D.mem_tokens _ _).mpr
  by_cases hv : v.2.val < 3
  · left
    change activeToken D v < (breadthBudget 1).safeSize (activeLayer v.1)
    rw [activeToken_small D v hv, active_safeSize]
    exact hv
  · right
    refine ⟨v.2.val - 3, activePosition_optional_bound v, ?_⟩
    exact (if_neg hv).symm

theorem activeWord_range (D : BinnedData (breadthBudget 1)) :
    Set.range (activeWord D) = activeBinnedLanguage D := by
  ext w
  constructor
  · rintro ⟨v, rfl⟩
    exact activeWord_mem D v
  · rintro ⟨⟨hl, ht⟩, i, hi⟩
    have hl' : w.2.1 = D.label (activeLayer i) := by rwa [← hi] at hl
    rw [← hi] at ht
    rcases (D.mem_tokens _ _).mp ht with hk | ⟨j, hj, hk⟩
    · rw [active_safeSize] at hk
      let k : Fin (activeLayer i + 1) := ⟨w.2.2, by dsimp [activeLayer]; omega⟩
      refine ⟨⟨i, k⟩, ?_⟩
      apply Prod.ext hi
      apply Prod.ext hl'.symm
      exact activeToken_small D ⟨i, k⟩ hk
    · have hs := (breadthBudget 1).safeSize_add_errors (activeLayer i)
      rw [active_safeSize] at hs
      let k : Fin (activeLayer i + 1) := ⟨3 + j, by omega⟩
      refine ⟨⟨i, k⟩, ?_⟩
      apply Prod.ext hi
      apply Prod.ext hl'.symm
      change activeToken D ⟨i, k⟩ = w.2.2
      rw [activeToken, if_neg (by dsimp [k]; omega)]
      simpa only [k, Nat.add_sub_cancel_left] using hk

noncomputable def activeInput (D : BinnedData (breadthBudget 1)) (n : ℕ) : BlockWord :=
  activeWord D (activePositionOrder.symm n)

theorem activeInput_injective (D : BinnedData (breadthBudget 1)) :
    Function.Injective (activeInput D) := (activeWord_injective D).comp activePositionOrder.symm.injective

theorem activeInput_range (D : BinnedData (breadthBudget 1)) :
    Set.range (activeInput D) = activeBinnedLanguage D := by
  rw [← activeWord_range]
  ext w
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨activePositionOrder.symm n, rfl⟩
  · rintro ⟨v, rfl⟩
    exact ⟨activePositionOrder v, by simp only [activeInput, Equiv.symm_apply_apply]⟩

noncomputable def activeInputHistory (D : BinnedData (breadthBudget 1)) (n : ℕ) : List BlockWord :=
  List.ofFn (fun i : Fin n => activeInput D i)

@[simp] theorem activeInputHistory_length (D : BinnedData (breadthBudget 1)) (n : ℕ) :
    (activeInputHistory D n).length = n := List.length_ofFn

theorem activeInputHistory_nodup (D : BinnedData (breadthBudget 1)) (n : ℕ) :
    (activeInputHistory D n).Nodup := List.nodup_ofFn.mpr
      ((activeInput_injective D).comp Fin.val_injective)

theorem activeInput_not_history (D : BinnedData (breadthBudget 1)) (n : ℕ) :
    activeInput D n ∉ activeInputHistory D n := by
  intro hw
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp hw
  have := activeInput_injective D hi
  omega

theorem activeInputHistory_succ (D : BinnedData (breadthBudget 1)) (n : ℕ) :
    activeInputHistory D (n + 1) = activeInputHistory D n ++ [activeInput D n] := by
  simp only [activeInputHistory, List.ofFn_succ', List.concat_eq_append, Fin.coe_castSucc,
    Fin.val_last]

end GenLimit.HallucinationRates
