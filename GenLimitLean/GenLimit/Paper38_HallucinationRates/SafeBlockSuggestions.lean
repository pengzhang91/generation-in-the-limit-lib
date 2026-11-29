import GenLimit.Paper38_HallucinationRates.BoxFallbackRate
import GenLimit.Paper38_HallucinationRates.Blocks

/-! # Correct mandatory-token suggestions for the combined generator -/

namespace GenLimit.HallucinationRates

open GenLimit.Support GenLimit.Generic
open scoped Classical

noncomputable def safeBlockSuggestion (P : BlockBudget) : FreshSuggestion BlockWord where
  choose := fun a h z =>
    let A := (Finset.range (P.safeSize a.1)).filter
      (fun k => (a.1, a.2.1, k) ∉ h ∧ (a.1, a.2.1, k) ∉ z)
    if ha : A.Nonempty then some (a.1, a.2.1, A.min' ha) else none
  fresh := by
    intro a h z w hw
    dsimp only at hw
    split at hw
    · rename_i ha
      have heq := Option.some.inj hw
      rw [← heq]
      exact (Finset.mem_filter.mp (Finset.min'_mem _ ha)).2
    · cases hw

theorem safeBlockSuggestion_correct (P : BlockBudget) :
    SuggestionCorrect (safeBlockSuggestion P) (blockClass P) := by
  rintro K ⟨D, rfl⟩ a ha h z w hw
  dsimp only [safeBlockSuggestion] at hw
  split at hw
  · rename_i hA
    have heq := Option.some.inj hw
    rw [← heq]
    exact safeBlock_subset_language D ha ((mem_safeBlock P _ _ _).mpr
      ⟨rfl, rfl, Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem _ hA)).1⟩)
  · cases hw

theorem safeBlockSuggestion_prefers_small (P : BlockBudget) (a : BlockWord)
    (h z : List BlockWord) (k : ℕ) (hk : k < P.safeSize a.1)
    (hh : (a.1, a.2.1, k) ∉ h) (hz : (a.1, a.2.1, k) ∉ z) :
    ∃ j ≤ k, (safeBlockSuggestion P).choose a h z = some (a.1, a.2.1, j) := by
  dsimp only [safeBlockSuggestion]
  split
  · rename_i ha
    exact ⟨_, Finset.min'_le _ k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hh, hz⟩), rfl⟩
  · rename_i ha
    exact False.elim (ha ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hh, hz⟩⟩)

def rightSuggestion (R : FreshSuggestion γ) : FreshSuggestion (α ⊕ γ) where
  choose := fun a h z => match a with
    | .inl _ => none
    | .inr b => (R.choose b (rightHistory h) (rightHistory z)).map Sum.inr
  fresh := by
    intro a h z w hw
    cases a with
    | inl a => cases hw
    | inr a =>
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hw
      simpa only [mem_rightHistory] using R.fresh a (rightHistory h) (rightHistory z) v hv

theorem rightSuggestion_correct (R : FreshSuggestion γ) (C : LanguageClass α) (D : LanguageClass γ)
    (hR : SuggestionCorrect R D) : SuggestionCorrect (rightSuggestion R) (sumLanguageClass C D) := by
  rintro A ⟨K, _, L, hL, rfl⟩ a ha h z w hw
  cases a with
  | inl a => cases hw
  | inr a =>
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hw
    exact hR L hL a ha _ _ v hv

end GenLimit.HallucinationRates
