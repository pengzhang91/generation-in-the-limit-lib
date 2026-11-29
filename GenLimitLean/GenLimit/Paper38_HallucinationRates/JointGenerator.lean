import GenLimit.Paper38_HallucinationRates.SafeBlockSuggestions
import GenLimit.Paper38_HallucinationRates.BinnedLanguages

/-! # A nonrepeating joint generator with the prescribed rate

The first component supplies the rate guarantee; the middle component is
reserved for the breadth obstruction. Correct mandatory-token suggestions
in the last component provide distinguished-pair coverage.
-/

namespace GenLimit.HallucinationRates

open GenLimit.Generic GenLimit.Support
open scoped Classical

abbrev JointWord (Q F : BoxBudget) := BoxWord Q ⊕ (BoxWord F ⊕ BlockWord)

def jointClass (Q F : BoxBudget) (P : BlockBudget) : LanguageClass (JointWord Q F) :=
  sumLanguageClass (boxClass Q) (sumLanguageClass (boxClass F) (binnedClass P))

noncomputable def jointPolicy (Q F : BoxBudget) (P : BlockBudget) : NonrepeatingPolicy (JointWord Q F) :=
  boxFallbackPolicy Q (rightSuggestion (safeBlockSuggestion P))

noncomputable def jointGenerator (Q F : BoxBudget) (P : BlockBudget) : FreshGenerator (JointWord Q F) :=
  policyGenerator (jointPolicy Q F P)

theorem jointGenerator_noRepetitions (Q F : BoxBudget) (P : BlockBudget) :
    NoOutputRepetitions (jointGenerator Q F P) := policyGenerator_noRepetitions _

theorem jointGenerator_rate (β : ℝ) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (F : BoxBudget) (P : BlockBudget) :
    RateGenerates (jointGenerator (slowBoxBudget β hβ₁) F P)
      (jointClass (slowBoxBudget β hβ₁) F P) β := by
  apply boxFallback_rate_generates β hβ₀ hβ₁
  apply rightSuggestion_correct
  intro K hK
  exact safeBlockSuggestion_correct P K (binnedClass_subset P hK)

theorem jointClass_infinite (Q F : BoxBudget) (P : BlockBudget)
    {A : Set (JointWord Q F)} (hA : A ∈ jointClass Q F P) : A.Infinite := by
  obtain ⟨K, hK, L, _, rfl⟩ := hA
  apply ((boxClass_infinite Q hK).image Sum.inl_injective.injOn).mono
  rintro _ ⟨w, hw, rfl⟩
  exact hw

theorem jointGenerator_prefers_small (Q F : BoxBudget) (P : BlockBudget)
    (x : Stream (JointWord Q F)) (n : ℕ) (a : BlockWord) (hxn : x n = .inr (.inr a))
    (k : ℕ) (hk : k < P.safeSize a.1)
    (hfresh : Sum.inr (Sum.inr (a.1, a.2.1, k)) ∉ Generic.sample x (n + 1))
    (hout : Sum.inr (Sum.inr (a.1, a.2.1, k)) ∉ outputSet (jointGenerator Q F P) x) :
    ∃ j ≤ k, prediction (jointGenerator Q F P) x n = .inr (.inr (a.1, a.2.1, j)) := by
  let h := List.ofFn (fun i : Fin (n + 1) => x i)
  let z := policyOutputs (jointPolicy Q F P) h n
  have hlast : h.getLast? = some (.inr (.inr a)) := by
    dsimp only [h]
    rw [List.ofFn_succ']
    simp only [List.concat_eq_append, List.getLast?_concat, Fin.val_last, hxn]
  have hh : (a.1, a.2.1, k) ∉ rightHistory (rightHistory h) := by
    rw [mem_rightHistory, mem_rightHistory]
    intro hm
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hm
    exact hfresh (Generic.mem_sample_iff.mpr ⟨i, i.isLt, hi⟩)
  have hz : (a.1, a.2.1, k) ∉ rightHistory (rightHistory z) := by
    rw [mem_rightHistory, mem_rightHistory]
    dsimp only [z, h]
    rw [policyOutputs_stream_prefix _ _ (n + 1) n (by omega)]
    intro hm
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hm
    exact hout ⟨i, hi⟩
  obtain ⟨j, hj, hs⟩ := safeBlockSuggestion_prefers_small P a
    (rightHistory (rightHistory h)) (rightHistory (rightHistory z)) k hk hh hz
  refine ⟨j, hj, ?_⟩
  change boxFallbackOutput Q (rightSuggestion (safeBlockSuggestion P)) h z = _
  simp only [boxFallbackOutput, hlast, rightSuggestion, hs, Option.map_some]

theorem joint_pair_mem_output_of_available (Q F : BoxBudget) (P : BlockBudget)
    (x : Stream (JointWord Q F)) (i label n k : ℕ) (a : BlockWord)
    (hxn : x n = .inr (.inr a)) (hi : a.1 = i) (hl : a.2.1 = label)
    (hk : k ≤ 1) (hsize : 2 ≤ P.safeSize i)
    (hfresh : Sum.inr (Sum.inr (i, label, k)) ∉ Generic.sample x (n + 1)) :
    Sum.inr (Sum.inr (i, label, 0)) ∈ outputSet (jointGenerator Q F P) x ∨
      Sum.inr (Sum.inr (i, label, 1)) ∈ outputSet (jointGenerator Q F P) x := by
  by_cases hout : Sum.inr (Sum.inr (i, label, k)) ∈ outputSet (jointGenerator Q F P) x
  · have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl
    · exact Or.inl hout
    · exact Or.inr hout
  · have hk' : k < P.safeSize a.1 := by rw [hi]; omega
    obtain ⟨j, hj, heq⟩ := jointGenerator_prefers_small Q F P x n a hxn k hk'
      (by simpa only [hi, hl] using hfresh) (by simpa only [hi, hl] using hout)
    rw [hi, hl] at heq
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl
    · exact Or.inl ⟨n, heq⟩
    · exact Or.inr ⟨n, heq⟩

theorem jointGenerator_covers_pair_of_present (Q F : BoxBudget) (P : BlockBudget)
    (x : Stream (JointWord Q F)) (hx : Function.Injective x) (i label : ℕ)
    (hsize : 2 ≤ P.safeSize i)
    (hzero : Sum.inr (Sum.inr (i, label, 0)) ∈ Set.range x)
    (hone : Sum.inr (Sum.inr (i, label, 1)) ∈ Set.range x) :
    Sum.inr (Sum.inr (i, label, 0)) ∈ outputSet (jointGenerator Q F P) x ∨
      Sum.inr (Sum.inr (i, label, 1)) ∈ outputSet (jointGenerator Q F P) x := by
  obtain ⟨n₀, hn₀⟩ := hzero
  obtain ⟨n₁, hn₁⟩ := hone
  have hne : n₀ ≠ n₁ := by
    intro heq
    have hw := hn₀.symm.trans ((congrArg x heq).trans hn₁)
    have : (0 : ℕ) = 1 := congrArg (fun w : BlockWord => w.2.2) (Sum.inr.inj (Sum.inr.inj hw))
    omega
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · apply joint_pair_mem_output_of_available Q F P x i (label) n₀ 1
      (i, label, 0) hn₀ rfl rfl le_rfl hsize
    intro hs
    obtain ⟨s, hs, hsw⟩ := Generic.mem_sample_iff.mp hs
    have heq : s = n₁ := hx (hsw.trans hn₁.symm)
    omega
  · apply joint_pair_mem_output_of_available Q F P x i (label) n₁ 0
      (i, label, 1) hn₁ rfl rfl (by omega) hsize
    intro hs
    obtain ⟨s, hs, hsw⟩ := Generic.mem_sample_iff.mp hs
    have heq : s = n₀ := hx (hsw.trans hn₀.symm)
    omega

theorem jointGenerator_covers_pair (Q F : BoxBudget) {P : BlockBudget} (D : BlockData P)
    (K : Set (BoxWord Q)) (L : Set (BoxWord F)) (x : Stream (JointWord Q F))
    (hx : Enumeration x (sumLanguage K (sumLanguage L D.language))) (i : ℕ)
    (hsize : 2 ≤ P.safeSize i) :
    Sum.inr (Sum.inr (i, D.label i, 0)) ∈ outputSet (jointGenerator Q F P) x ∨
      Sum.inr (Sum.inr (i, D.label i, 1)) ∈ outputSet (jointGenerator Q F P) x := by
  apply jointGenerator_covers_pair_of_present Q F P x hx.1 i (D.label i) hsize
  · rw [hx.2]
    exact ⟨rfl, D.safe_subset i (Finset.mem_range.mpr (by change 0 < P.safeSize i; omega))⟩
  · rw [hx.2]
    exact ⟨rfl, D.safe_subset i (Finset.mem_range.mpr (by change 1 < P.safeSize i; omega))⟩

end GenLimit.HallucinationRates
