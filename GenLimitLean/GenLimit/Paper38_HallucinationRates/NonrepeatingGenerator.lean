import GenLimit.Paper38_HallucinationRates.FiniteHistories
import GenLimit.Paper38_HallucinationRates.OrderedBreadth
import GenLimit.Paper38_HallucinationRates.AllInfiniteLanguages

/-! # Policies that avoid all previous inputs and outputs

A policy is compiled into the same finite-input-history generator used
throughout P38. Its previous outputs are reconstructed from the input
history, so the implementation does not assume extra access to a run.
-/

namespace GenLimit.HallucinationRates

open GenLimit.Generic GenLimit.Support
open scoped Classical

def NonrepeatingRateGeneratable {α : Type*} (C : LanguageClass α) (β : ℝ) : Prop :=
  ∃ G, NoOutputRepetitions G ∧ RateGenerates G C β

def NonrepeatingRateWithLowerBreadthGeneratable (C : LanguageClass ℕ) (β a : ℝ) : Prop :=
  ∃ G, NoOutputRepetitions G ∧ RateGenerates G C β ∧ LowerBreadthGenerates G C a

def NonrepeatingRateWithLowerBreadthGeneratableInOrder {α : Type*}
    (order : α ≃ ℕ) (C : LanguageClass α) (β a : ℝ) : Prop :=
  ∃ G, NoOutputRepetitions G ∧ RateGenerates G C β ∧ LowerBreadthGeneratesInOrder order G C a

structure NonrepeatingPolicy (α : Type*) where
  choose : List α → List α → α
  fresh : ∀ h z, choose h z ∉ h ∧ choose h z ∉ z

def policyOutputs {α : Type*} (R : NonrepeatingPolicy α) (h : List α) : ℕ → List α
  | 0 => []
  | n + 1 => policyOutputs R h n ++ [R.choose (h.take (n + 1)) (policyOutputs R h n)]

theorem policyOutputs_length {α : Type*} (R : NonrepeatingPolicy α) (h : List α) (n : ℕ) :
    (policyOutputs R h n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [policyOutputs, ih]

theorem policyOutputs_prefix {α : Type*} (R : NonrepeatingPolicy α) (h : List α)
    {n m : ℕ} (hnm : n ≤ m) : policyOutputs R h n <+: policyOutputs R h m := by
  induction m, hnm using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ m _ ih => exact ih.trans (List.prefix_append _ _)

theorem policyOutputs_take {α : Type*} (R : NonrepeatingPolicy α) (h : List α)
    (m n : ℕ) (hn : n ≤ m) : policyOutputs R (h.take m) n = policyOutputs R h n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [policyOutputs, ih (by omega), List.take_take,
      Nat.min_eq_left (show n + 1 ≤ m from hn)]

def policyGenerator {α : Type*} (R : NonrepeatingPolicy α) : FreshGenerator α where
  run := fun t xs => R.choose (List.ofFn xs) (policyOutputs R (List.ofFn xs) (t - 1))
  fresh := by
    intro t xs hs
    obtain ⟨i, hi⟩ := Generic.mem_sequenceSample_iff.mp hs
    exact (R.fresh (List.ofFn xs) _).1 (List.mem_ofFn.mpr ⟨i, hi⟩)

theorem evalList_policy {α : Type*} (R : NonrepeatingPolicy α) (h : List α) :
    evalList (policyGenerator R) h = R.choose h (policyOutputs R h (h.length - 1)) := by
  simp [evalList, policyGenerator, List.ofFn_get]

theorem listPrediction_policy {α : Type*} (R : NonrepeatingPolicy α) (h : List α)
    (n : ℕ) (hn : n < h.length) :
    listPrediction (policyGenerator R) h n = R.choose (h.take (n + 1)) (policyOutputs R h n) := by
  rw [listPrediction, evalList_policy]
  simp only [List.length_take, Nat.min_eq_left (by omega : n + 1 ≤ h.length), Nat.add_sub_cancel]
  rw [policyOutputs_take R h (n + 1) n (by omega)]

theorem policyChoice_injective {α : Type*} (R : NonrepeatingPolicy α) (h : List α) :
    Function.Injective (fun n => R.choose (h.take (n + 1)) (policyOutputs R h n)) := by
  have hne : ∀ a b, a < b →
      R.choose (h.take (a + 1)) (policyOutputs R h a) ≠
        R.choose (h.take (b + 1)) (policyOutputs R h b) := by
    intro a b hab heq
    apply (R.fresh (h.take (b + 1)) (policyOutputs R h b)).2
    rw [← heq]
    apply (policyOutputs_prefix R h (by omega : a + 1 ≤ b)).subset
    simp [policyOutputs]
  intro a b hab
  rcases lt_trichotomy a b with h | h | h
  · exact False.elim (hne a b h hab)
  · exact h
  · exact False.elim (hne b a h hab.symm)

theorem prediction_eq_listPrediction {α : Type*} (G : FreshGenerator α) (x : Stream α)
    (N n : ℕ) (hn : n < N) :
    prediction G x n = listPrediction G (List.ofFn (fun i : Fin N => x i)) n := by
  have ht : (List.ofFn (fun i : Fin N => x i)).take (n + 1) =
      List.ofFn (fun i : Fin (n + 1) => x i) := by
    apply List.ext_getElem
    · simp [Nat.min_eq_left (by omega : n + 1 ≤ N)]
    · intro i hi hi'
      simp only [List.getElem_take, List.getElem_ofFn]
  rw [listPrediction, ht, evalList_ofFn]
  rfl

theorem policyGenerator_noRepetitions {α : Type*} (R : NonrepeatingPolicy α) :
    NoOutputRepetitions (policyGenerator R) := by
  intro x _ a b hab
  let N := max a b + 1
  have ha : a < N := by dsimp [N]; omega
  have hb : b < N := by dsimp [N]; omega
  rw [prediction_eq_listPrediction _ x N a ha, prediction_eq_listPrediction _ x N b hb,
    listPrediction_policy R _ a (by simp; exact ha), listPrediction_policy R _ b (by simp; exact hb)] at hab
  exact policyChoice_injective R _ hab

noncomputable def freshNonrepeatingPolicy (α : Type*) [Infinite α] : NonrepeatingPolicy α where
  choose := fun h z => freshFromInfinite Set.univ Set.infinite_univ (h.toFinset ∪ z.toFinset)
  fresh := by
    intro h z
    have hf := freshFromInfinite_not_mem (Set.univ : Set α) Set.infinite_univ (h.toFinset ∪ z.toFinset)
    exact ⟨fun hh => hf (Finset.mem_union_left _ (List.mem_toFinset.mpr hh)),
      fun hz => hf (Finset.mem_union_right _ (List.mem_toFinset.mpr hz))⟩

/-- The endpoint `β = 1` of Theorem 1.6 already follows from P10's reused
diagonal and the nonrepeating policy compiler. -/
theorem nonrepeating_rate_one_hierarchy {α : Type*} [Countable α] [Infinite α] :
    ∃ C : LanguageClass α, (∀ K ∈ C, K.Infinite) ∧
      NonrepeatingRateGeneratable C 1 ∧
      ∀ β : ℝ, β < 1 → ¬NonrepeatingRateGeneratable C β := by
  refine ⟨{K | K.Infinite}, fun _ h => h, ?_, ?_⟩
  · refine ⟨policyGenerator (freshNonrepeatingPolicy α),
      policyGenerator_noRepetitions _, ?_⟩
    intro K _ x _
    exact hallucinationRate_le_one _ K x
  · intro β hβ
    rintro ⟨G, _, hG⟩
    exact theorem_1_3_countable.1 β hβ ⟨G, hG⟩

end GenLimit.HallucinationRates
