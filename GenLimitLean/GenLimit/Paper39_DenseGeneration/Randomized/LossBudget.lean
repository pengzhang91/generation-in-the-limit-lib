import GenLimit.Paper39_DenseGeneration.Randomized.GoodMass

/-! # Separating the three pathwise losses in a randomized prefix -/

namespace GenLimit.DenseGeneration.Randomized

open Blocks MultiOrder
open scoped Classical BigOperators

theorem eligible_loss_budget (O : OracleFamily) (width : Language → Finset ℕ → ℕ) (hw : ∀ F b, 0 < width F b)
    (rate : ℕ → ℝ) (a : ℕ → ℕ) (hi : Function.Injective a) (cut : Finset ℕ) (hc : (cut : Set ℕ) ⊆ Set.range a)
    (γ : ℝ) (ω : SingleSeed) (T B Sbound Ibound : ℕ) :
    let rule := singleSampledRule O width hw ω
    let w := fun t => widthOf O width a t (run rule a t)
    let mass := fun t => (augmented rule a t ∩ cut).card
    (∀ t, B ≤ w t → γ ≤ rate (w t)) →
    (∀ S : Finset ℕ, (∀ t ∈ S, T ≤ t ∧ (∃ x ∈ augmented rule a t, x ∈ cut) ∧ w t < B) →
      ∑ t ∈ S, mass t ≤ Sbound) →
    (∀ S : Finset ℕ, (∀ t ∈ S, T ≤ t ∧ ¬ blockSet rule a t ⊆ cut ∧ ∃ x ∈ augmented rule a t, x ∈ cut) →
      ∑ t ∈ S, mass t ≤ Ibound) →
    cut.card ≤ eligibleTotal O width hw rate a cut γ ω +
      ((∑ t ∈ Finset.range T, (augmented rule a t).card) + Sbound + Ibound) := by
  intro rule w mass hrate hsmall hinc
  apply loss_budget rule a hi cut hc T B Sbound Ibound w _ (fun t => blockSet rule a t ⊆ cut) _ hsmall hinc
  intro t _ hwidth hcomplete
  rw [eligible_realized]
  exact if_pos ⟨hcomplete,hrate t hwidth⟩

theorem single_loss_budget (O : OracleFamily) (width : Language → Finset ℕ → ℕ) (hw : ∀ F b, 0 < width F b)
    (a : ℕ → ℕ) (hi : Function.Injective a) (cut : Finset ℕ) (hc : (cut : Set ℕ) ⊆ Set.range a)
    (γ : ℝ) (ω : SingleSeed) (T B Sbound Ibound : ℕ) :
    let rule := singleSampledRule O width hw ω
    let w := fun t => widthOf O width a t (run rule a t)
    let mass := fun t => (augmented rule a t ∩ cut).card
    (∀ t, B ≤ w t → γ ≤ fixedBlockRatio (w t)) →
    (∀ S : Finset ℕ, (∀ t ∈ S, T ≤ t ∧ (∃ x ∈ augmented rule a t, x ∈ cut) ∧ w t < B) →
      ∑ t ∈ S, mass t ≤ Sbound) →
    (∀ S : Finset ℕ, (∀ t ∈ S, T ≤ t ∧ ¬ blockSet rule a t ⊆ cut ∧ ∃ x ∈ augmented rule a t, x ∈ cut) →
      ∑ t ∈ S, mass t ≤ Ibound) →
    cut.card ≤ gainTotal O width hw a cut γ ω +
      ((∑ t ∈ Finset.range T, (augmented rule a t).card) + Sbound + Ibound) :=
  eligible_loss_budget O width hw fixedBlockRatio a hi cut hc γ ω T B Sbound Ibound

theorem single_mass (O : OracleFamily) (width : Language → Finset ℕ → ℕ) (hw : ∀ F b, 0 < width F b)
    (a : ℕ → ℕ) (ω : SingleSeed) (c : ℕ) :
    let rule := singleSampledRule O width hw ω
    (augmented rule a c).card ≤ widthOf O width a c (run rule a c)+1 := by
  intro rule
  let book := run rule a c
  by_cases h : Creates a c book
  · obtain ⟨_,_,_,ha⟩ := single_snapshot O width hw a c book ω rfl h
    rw [ha]
    unfold augmentedBody
    split_ifs
    · simp [book,widthOf]
    · exact (Finset.card_insert_le ..).trans (by simp [widthOf,book])
  · obtain ⟨y,hy⟩ := Option.ne_none_iff_exists'.mp h
    have hn : (play rule a c).newBlock = none := by
      change reply (run rule a c).blocks (a c) (sample a (c+1) ∪ (run rule a c).used) = some y at hy
      simp only [play,move,hy]
    simp [augmented,hn]

end GenLimit.DenseGeneration.Randomized
