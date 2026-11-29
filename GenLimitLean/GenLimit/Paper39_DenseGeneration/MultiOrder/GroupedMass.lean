import GenLimit.Paper39_DenseGeneration.MultiOrder.GroupedCredit
import GenLimit.Paper39_DenseGeneration.Randomized.ExpectedSums
import GenLimit.Paper39_DenseGeneration.Blocks.Deadline

/-! # Aggregating conditional grouped credits on an ordered target prefix -/

namespace GenLimit.DenseGeneration.MultiOrder

open Randomized Blocks MeasureTheory
open scoped Classical BigOperators

variable {k : ℕ} (O : OracleFamily) (orders : Fin (k+1) → Equiv.Perm ℕ)

noncomputable def rankOf (a : ℕ → ℕ) (c : ℕ) (book : Book) : ℕ :=
  let F := O.language (focusOf O a c book)
  leastRank orders F (F \ (banOf a c book : Set ℕ))

noncomputable def groupedBody (a : ℕ → ℕ) (c : ℕ) (book : Book) : Finset ℕ :=
  let F := O.language (focusOf O a c book)
  let sz := groupedSizes (rankOf O orders a c book)
  padded orders (F \ (banOf a c book : Set ℕ)) sz.1 sz.2

noncomputable def groupedGain (a : ℕ → ℕ) (z : ℕ) (i : Fin (k+1)) (cut : Finset ℕ) (γ : ℝ)
    (c : ℕ) (book : Book) : ℕ := by
  classical
  let f := focusOf O a c book
  let S := groupedBody O orders a c book
  let m := rankOf O orders a c book
  exact if Creates a c book ∧ O.language f ⊆ O.language z ∧
      CompleteHead (orders i) S (groupedSizes m).1 cut ∧ γ ≤ groupedFactor (k+1) m
    then (augmentedBody a c book S ∩ cut).card else 0

noncomputable def groupedTotal (a : ℕ → ℕ) (z : ℕ) (i : Fin (k+1)) (cut : Finset ℕ) (γ : ℝ)
    (ω : GroupedSeed) := ∑ c ∈ Finset.range (deadline a cut),
      groupedGain O orders a z i cut γ c (run (groupedSampledRule O orders ω) a c)

theorem grouped_snapshot (a : ℕ → ℕ) (c : ℕ) (book : Book) (ω : GroupedSeed)
    (hb : run (groupedSampledRule O orders ω) a c = book) (hc : Creates a c book) :
    let rule := groupedSampledRule O orders ω
    let S := groupedBody O orders a c book
    blockSet rule a c = S ∧ augmented rule a c = augmentedBody a c book S := by
  intro rule S
  let d := PatientMachine.decide O.language a c book.scopeState
  have hb' : run rule a c = book := hb
  have hd : decision rule a c = d := by unfold decision; rw [hb']
  have hban : bannedAt rule a c = banOf a c book := by unfold bannedAt banOf; rw [hb']
  have hn : (play rule a c).newBlock = some (rule book.blocks.length d.focus (banOf a c book)).groups := by
    unfold play
    rw [hd,hb']
    unfold Creates at hc
    simp only [move,hc]; rfl
  have ht : tick rule a c = true := by simp [tick,hn]
  have h := blockSet_makeRule orders groupedSizes groupedSizes_pos (groupPriorities ω) false a c ht
  change blockSet rule a c = padded orders (eligibleAt rule a c) (groupedSizes (rankAt orders rule a c)).1
    (groupedSizes (rankAt orders rule a c)).2 at h
  have hs : blockSet rule a c = S := by
    rw [h]
    unfold rankAt eligibleAt
    rw [hd,hban]
    rfl
  refine ⟨hs,?_⟩
  rw [← hs]
  simp [blockSet,augmented,hn,withTrigger,augmentedBody,hb']

theorem realized_groupedGain (a : ℕ → ℕ) (z : ℕ) (i : Fin (k+1)) (cut : Finset ℕ) (γ : ℝ)
    (ω : GroupedSeed) (c : ℕ) :
    let rule := groupedSampledRule O orders ω
    let book := run rule a c
    let m := rankAt orders rule a c
    groupedGain O orders a z i cut γ c book =
      if O.language (decision rule a c).focus ⊆ O.language z ∧
        CompleteHead (orders i) (blockSet rule a c) (groupedSizes m).1 cut ∧ γ ≤ groupedFactor (k+1) m
      then (augmented rule a c ∩ cut).card else 0 := by
  classical
  intro rule book m
  by_cases h : Creates a c book
  · obtain ⟨hs,ha⟩ := grouped_snapshot O orders a c book ω rfl h
    change blockSet rule a c = groupedBody O orders a c book at hs
    change augmented rule a c = augmentedBody a c book (groupedBody O orders a c book) at ha
    simp only [groupedGain,h,true_and,hs,ha]
    rfl
  · obtain ⟨y,hy⟩ := Option.ne_none_iff_exists'.mp h
    change reply (run rule a c).blocks (a c) (sample a (c+1) ∪ (run rule a c).used) = some y at hy
    have hn : (play rule a c).newBlock = none := by simp only [play,move,hy]
    simp [groupedGain,h,augmented,hn]

theorem groupedTotal_le (a : ℕ → ℕ) (hi : Function.Injective a) (z : ℕ) (i : Fin (k+1))
    (cut : Finset ℕ) (hc : (cut : Set ℕ) ⊆ Set.range a) (γ : ℝ) (ω : GroupedSeed) :
    groupedTotal O orders a z i cut γ ω ≤ cut.card := by
  rw [← mass_at_deadline (groupedSampledRule O orders ω) a hi cut hc]
  apply Finset.sum_le_sum
  intro t _
  rw [realized_groupedGain]
  split <;> simp

theorem groupedTotal_integrable (a : ℕ → ℕ) (z : ℕ) (i : Fin (k+1)) (cut : Finset ℕ) (γ : ℝ) :
    Integrable (fun ω => (groupedTotal O orders a z i cut γ ω : ℝ)) (PriorityLaw.law (Finset.card (α := ℕ))) := by
  let rules := groupedSampledRule O orders
  let μ := PriorityLaw.law (Finset.card (α := ℕ))
  have hfin := grouped_finite_books O orders a
  simp only [groupedTotal,Nat.cast_sum]
  apply integrable_finset_sum
  intro t _
  exact integrable_partition μ (fun ω => run (rules ω) a t) (measurable_run rules (measurable_groupedRule O orders) a t)
    (hfin t).toFinset (fun ω => (hfin t).mem_toFinset.mpr ⟨ω,rfl⟩)
    (fun b _ => (groupedGain O orders a z i cut γ t b : ℝ)) (fun _ => integrable_const _)

theorem groupedTotal_expected {a : ℕ → ℕ} {z : ℕ} (hp : Presents a (O.language z)) (hi : Function.Injective a)
    (i : Fin (k+1)) (n : ℕ) (γ : ℝ) :
    let rules := groupedSampledRule O orders
    let μ := PriorityLaw.law (Finset.card (α := ℕ))
    let cut := headSet (orders i) (O.language z) n
    γ * (∫ ω, (groupedTotal O orders a z i cut γ ω : ℝ) ∂μ) ≤
      expectedCount a (fun t ω => output (rules ω) a t) μ cut := by
  classical
  intro rules μ cut
  let piece (t : ℕ) (b : Book) := if Creates a t b then groupedBody O orders a t b ∩ cut else ∅
  have hpiece (ω : GroupedSeed) (t : ℕ) : piece t (run (rules ω) a t) ⊆ blockSet (rules ω) a t ∩ cut := by
    dsimp only [piece]
    split_ifs with h
    · have hs := (grouped_snapshot O orders a t _ ω rfl h).1
      change blockSet (rules ω) a t = groupedBody O orders a t _ at hs
      rw [hs]
    · exact Finset.empty_subset _
  simp only [groupedTotal,Nat.cast_sum]
  apply expected_credit_sum μ rules (measurable_groupedRule O orders) a hi _ cut (grouped_finite_books O orders a)
    piece (fun t b => (groupedGain O orders a z i cut γ t b : ℝ)) γ hpiece
  intro t _ b
  let f := focusOf O a t b
  let S := groupedBody O orders a t b
  let m := rankOf O orders a t b
  by_cases hg : Creates a t b ∧ O.language f ⊆ O.language z ∧ CompleteHead (orders i) S (groupedSizes m).1 cut ∧
      γ ≤ groupedFactor (k+1) m
  · have hc := hg.1
    have hA := (O.infinite' f).diff (banOf a t b).finite_toSet
    have hsub : (S : Set ℕ) ⊆ O.language z := fun x hx => hg.2.1
      (padded_subset orders hA (groupedSizes m).1 (groupedSizes m).2 hx).1
    have h := lemma_E_4 O orders a hp t b i n hc hsub hg.2.2.1
    have hgain : groupedGain O orders a z i cut γ t b = (augmentedBody a t b S ∩ cut).card := if_pos hg
    rw [hgain,show piece t b = S ∩ cut from if_pos hc]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg.2.2.2 (Nat.cast_nonneg _)) measureReal_nonneg).trans h
  · have hgain : groupedGain O orders a z i cut γ t b = 0 := if_neg hg
    rw [hgain,Nat.cast_zero,mul_zero,mul_zero]
    exact integral_nonneg (fun _ => Nat.cast_nonneg _)

end GenLimit.DenseGeneration.MultiOrder
