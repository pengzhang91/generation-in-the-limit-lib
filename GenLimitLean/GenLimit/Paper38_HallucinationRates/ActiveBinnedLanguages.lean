import GenLimit.Paper38_HallucinationRates.BinnedLanguages
import GenLimit.Paper38_HallucinationRates.SafeBlockSuggestions

/-! # Spaced binned layers leave room for interleaved predictions

The joint construction uses layers `2i+4` of the existing finite-bin
universe. Their original finite label and token pools are large enough to
avoid the projected prediction history even when another component's
cleanup interrupts the local input sequence. No old pool sizes are changed.
-/

namespace GenLimit.HallucinationRates

open GenLimit.Generic GenLimit.Support
open scoped Classical BigOperators

def activeLayer (i : ℕ) : ℕ := 2 * i + 4
def activeBoundary (i : ℕ) : ℕ := FiniteBlocks.offset (fun j => activeLayer j + 1) i

theorem activeLayer_injective : Function.Injective activeLayer := by
  intro i j hij
  dsimp [activeLayer] at hij
  omega

theorem activeBoundary_eq (i : ℕ) : activeBoundary i = i * i + 4 * i := by
  induction i with
  | zero => simp [activeBoundary]
  | succ i ih =>
    change FiniteBlocks.offset (fun j => activeLayer j + 1) (i + 1) = _
    rw [FiniteBlocks.offset_succ]
    change activeBoundary i + (activeLayer i + 1) = _
    rw [ih]
    dsimp [activeLayer]
    ring

theorem twice_stageBoundary (i : ℕ) : 2 * stageBoundary i = i * (i + 1) := by
  induction i with
  | zero => simp [stageBoundary]
  | succ i ih =>
    change 2 * FiniteBlocks.offset (fun j => j + 1) (i + 1) = _
    rw [FiniteBlocks.offset_succ, Nat.mul_add]
    change 2 * stageBoundary i + 2 * (i + 1) = _
    rw [ih]
    ring

theorem active_label_capacity (i : ℕ) : 3 * activeBoundary i + 4 < labelLimit (activeLayer i) := by
  have hb := twice_stageBoundary (activeLayer i)
  rw [activeBoundary_eq]
  dsimp [labelLimit, activeLayer] at hb ⊢
  nlinarith

theorem active_bin_capacity (i : ℕ) :
    3 * (activeBoundary i + (activeLayer i + 1)) + 4 < binSize (activeLayer i) := by
  have hb := twice_stageBoundary (activeLayer i)
  rw [activeBoundary_eq]
  dsimp [binSize, activeLayer] at hb ⊢
  nlinarith

theorem active_safeSize (i : ℕ) : (breadthBudget 1).safeSize (activeLayer i) = 3 := by
  simp only [BlockBudget.safeSize, breadthBudget, one_mul]
  rw [show ((activeLayer i : ℝ) + 1) = ((activeLayer i + 1 : ℕ) : ℝ) by push_cast; rfl,
    Nat.floor_natCast]
  dsimp [activeLayer]
  omega

def activeBinnedLanguage (D : BinnedData (breadthBudget 1)) : Set BlockWord :=
  {w | w ∈ D.toBlockData.language ∧ ∃ i, activeLayer i = w.1}

def activeBinnedClass : LanguageClass BlockWord := Set.range activeBinnedLanguage

theorem activeBinnedLanguage_infinite (D : BinnedData (breadthBudget 1)) :
    (activeBinnedLanguage D).Infinite := by
  let w := fun i => (activeLayer i, D.label (activeLayer i), 0)
  have hinj : Function.Injective w := by
    intro a b hab
    exact activeLayer_injective (congrArg Prod.fst hab)
  apply (Set.infinite_range_of_injective hinj).mono
  rintro _ ⟨i, rfl⟩
  refine ⟨⟨rfl, D.toBlockData.safe_subset _ (Finset.mem_range.mpr ?_)⟩, i, rfl⟩
  rw [active_safeSize]
  change 0 < 3
  omega

theorem activeBinnedClass_infinite {K : Set BlockWord} (hK : K ∈ activeBinnedClass) : K.Infinite := by
  obtain ⟨D, rfl⟩ := hK
  exact activeBinnedLanguage_infinite D

theorem activeBinned_suggestion_correct :
    SuggestionCorrect (safeBlockSuggestion (breadthBudget 1)) activeBinnedClass := by
  rintro K ⟨D, rfl⟩ a ⟨ha, i, hi⟩ h z w hw
  have hmem := safeBlockSuggestion_correct (breadthBudget 1) D.toBlockData.language
    ⟨D.toBlockData, rfl⟩ a ha h z w hw
  refine ⟨hmem, i, ?_⟩
  dsimp only [safeBlockSuggestion] at hw
  split at hw
  · have heq := Option.some.inj hw
    rw [← heq]
    exact hi
  · cases hw

end GenLimit.HallucinationRates
