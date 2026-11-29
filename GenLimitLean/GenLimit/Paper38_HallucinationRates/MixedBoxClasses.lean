import GenLimit.Paper38_HallucinationRates.MixedBoxes
import GenLimit.Support.Renaming

/-! # The mixed-box class is exactly the disjoint union of its component classes -/

namespace GenLimit.HallucinationRates

open GenLimit.Generic GenLimit.Support
open scoped Classical

theorem mixedBox_left_filter (Q F : BoxBudget) (K : Set (BoxWord Q))
    (L : Set (BoxWord F)) (i : ℕ) :
    ((box Q i).filter (· ∈ K)).image (fun w => mixedBoxWordEquiv Q F (Sum.inl w)) =
      (box (mixedBoxBudget Q F) (2 * i)).filter
        (· ∈ renameLanguage (mixedBoxWordEquiv Q F) (sumLanguage K L)) := by
  ext a
  obtain ⟨w, rfl⟩ := (mixedBoxWordEquiv Q F).surjective a
  cases w with
  | inl w =>
    simp only [Finset.mem_image, Equiv.apply_eq_iff_eq, Sum.inl.injEq,
      exists_eq_right, Finset.mem_filter, mem_box, mixedBoxWordEquiv_left_layer,
      mem_renameLanguage_iff, inl_mem_sumLanguage]
    constructor <;> rintro ⟨hw, hK⟩ <;> exact ⟨by omega, hK⟩
  | inr w =>
    simp only [Finset.mem_image, Equiv.apply_eq_iff_eq, Sum.inl_ne_inr, and_false,
      exists_false, Finset.mem_filter, mem_box, mixedBoxWordEquiv_right_layer,
      mem_renameLanguage_iff, inr_mem_sumLanguage, false_iff, not_and]
    omega

theorem mixedBox_right_filter (Q F : BoxBudget) (K : Set (BoxWord Q))
    (L : Set (BoxWord F)) (i : ℕ) :
    ((box F i).filter (· ∈ L)).image (fun w => mixedBoxWordEquiv Q F (Sum.inr w)) =
      (box (mixedBoxBudget Q F) (2 * i + 1)).filter
        (· ∈ renameLanguage (mixedBoxWordEquiv Q F) (sumLanguage K L)) := by
  ext a
  obtain ⟨w, rfl⟩ := (mixedBoxWordEquiv Q F).surjective a
  cases w with
  | inl w =>
    simp only [Finset.mem_image, Equiv.apply_eq_iff_eq, Sum.inr_ne_inl, and_false,
      exists_false, Finset.mem_filter, mem_box, mixedBoxWordEquiv_left_layer,
      mem_renameLanguage_iff, inl_mem_sumLanguage, false_iff, not_and]
    omega
  | inr w =>
    simp only [Finset.mem_image, Equiv.apply_eq_iff_eq, Sum.inr.injEq,
      exists_eq_right, Finset.mem_filter, mem_box, mixedBoxWordEquiv_right_layer,
      mem_renameLanguage_iff, inr_mem_sumLanguage]
    constructor <;> rintro ⟨hw, hL⟩ <;> exact ⟨by omega, hL⟩

theorem mixedBox_left_count (Q F : BoxBudget) (K : Set (BoxWord Q))
    (L : Set (BoxWord F)) (i : ℕ) :
    ((box (mixedBoxBudget Q F) (2 * i)).filter
      (· ∈ renameLanguage (mixedBoxWordEquiv Q F) (sumLanguage K L))).card =
      ((box Q i).filter (· ∈ K)).card := by
  rw [← mixedBox_left_filter, Finset.card_image_of_injective]
  exact (mixedBoxWordEquiv Q F).injective.comp Sum.inl_injective

theorem mixedBox_right_count (Q F : BoxBudget) (K : Set (BoxWord Q))
    (L : Set (BoxWord F)) (i : ℕ) :
    ((box (mixedBoxBudget Q F) (2 * i + 1)).filter
      (· ∈ renameLanguage (mixedBoxWordEquiv Q F) (sumLanguage K L))).card =
      ((box F i).filter (· ∈ L)).card := by
  rw [← mixedBox_right_filter, Finset.card_image_of_injective]
  exact (mixedBoxWordEquiv Q F).injective.comp Sum.inr_injective

theorem mixedBox_class_iff (Q F : BoxBudget) (K : Set (BoxWord Q)) (L : Set (BoxWord F)) :
    renameLanguage (mixedBoxWordEquiv Q F) (sumLanguage K L) ∈ boxClass (mixedBoxBudget Q F) ↔
      K ∈ boxClass Q ∧ L ∈ boxClass F := by
  constructor
  · intro h
    constructor
    · intro i
      simpa only [mixedBox_left_count, mixedBox_halfSize_left, mixedBox_errors_left] using h (2 * i)
    · intro i
      simpa only [mixedBox_right_count, mixedBox_halfSize_right, mixedBox_errors_right] using h (2 * i + 1)
  · rintro ⟨hK, hL⟩ i
    obtain ⟨j, rfl⟩ := Equiv.natSumNatEquivNat.surjective i
    cases j with
    | inl j =>
      change ((box (mixedBoxBudget Q F) (2 * j)).filter
        (· ∈ renameLanguage (mixedBoxWordEquiv Q F) (sumLanguage K L))).card =
          2 * (mixedBoxBudget Q F).halfSize (2 * j) - (mixedBoxBudget Q F).errors (2 * j)
      simpa only [mixedBox_left_count, mixedBox_halfSize_left, mixedBox_errors_left] using hK j
    | inr j =>
      change ((box (mixedBoxBudget Q F) (2 * j + 1)).filter
        (· ∈ renameLanguage (mixedBoxWordEquiv Q F) (sumLanguage K L))).card =
          2 * (mixedBoxBudget Q F).halfSize (2 * j + 1) - (mixedBoxBudget Q F).errors (2 * j + 1)
      simpa only [mixedBox_right_count, mixedBox_halfSize_right, mixedBox_errors_right] using hL j

theorem mixedBox_class_eq (Q F : BoxBudget) :
    renameLanguageClass (mixedBoxWordEquiv Q F) (sumLanguageClass (boxClass Q) (boxClass F)) =
      boxClass (mixedBoxBudget Q F) := by
  ext A
  constructor
  · rintro ⟨B, ⟨K, hK, L, hL, rfl⟩, rfl⟩
    exact (mixedBox_class_iff Q F K L).mpr ⟨hK, hL⟩
  · intro hA
    let K := {w | mixedBoxWordEquiv Q F (Sum.inl w) ∈ A}
    let L := {w | mixedBoxWordEquiv Q F (Sum.inr w) ∈ A}
    have he : renameLanguage (mixedBoxWordEquiv Q F) (sumLanguage K L) = A := by
      ext a
      obtain ⟨w, rfl⟩ := (mixedBoxWordEquiv Q F).surjective a
      cases w <;> simp only [mem_renameLanguage_iff, inl_mem_sumLanguage, inr_mem_sumLanguage]
      all_goals rfl
    have hKL := (mixedBox_class_iff Q F K L).mp (he.symm ▸ hA)
    exact ⟨sumLanguage K L, ⟨K, hKL.1, L, hKL.2, rfl⟩, he⟩

end GenLimit.HallucinationRates
