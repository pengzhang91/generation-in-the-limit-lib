import GenLimit.Paper39_DenseGeneration.MultiOrder.Ranks

/-! # Total prefix mass of small paired and grouped blocks -/

namespace GenLimit.DenseGeneration.MultiOrder

open Blocks
open scoped BigOperators Classical

variable {k : ℕ} {O : OracleFamily}

theorem creation_of_point (rule : Rule O) (a : ℕ → ℕ) {t x : ℕ} (hx : x ∈ augmented rule a t) :
    tick rule a t = true := by
  cases he : (play rule a t).newBlock with
  | none => simp [augmented,he] at hx
  | some B => simp [tick,he]

theorem multi_mass (orders : Fin (k+1) → Equiv.Perm ℕ) (sizes : ℕ → ℕ × ℕ)
    (hs : ∀ m, 0 < m → 0 < (sizes m).1 ∧ 0 < (sizes m).2) (π : Priorities) (paired : Bool)
    (a : ℕ → ℕ) (t : ℕ) :
    let rule := makeRule O orders sizes hs π paired
    let sz := sizes (rankAt orders rule a t)
    (augmented rule a t).card ≤ (k+1)*sz.1 + sz.2 := by
  intro rule sz
  cases he : (play rule a t).newBlock with
  | none => simp [augmented,he]
  | some B =>
    have ht : tick rule a t = true := by simp [tick,he]
    have hshape := blockSet_makeRule orders sizes hs π paired a t ht
    change blockSet rule a t = padded orders (eligibleAt rule a t) sz.1 sz.2 at hshape
    have hb : (blockSet rule a t).card < (k+1)*sz.1 + sz.2 := by
      rw [hshape]
      exact (padded_size_bounds orders (eligibleAt_infinite rule a t) (b := sz.1) (hs _ (leastRank_pos orders _ _)).2).2
    have haug := (Finset.card_le_card (augmented_subset rule a t)).trans (Finset.card_insert_le ..)
    omega

theorem sqrt_small_sum (orders : Fin (k+1) → Equiv.Perm ℕ) (rule : Rule O) (a : ℕ → ℕ)
    (hi : Function.Injective a) (S cut : Finset ℕ) (T cap : ℕ) (mass : ℕ → ℕ)
    (hcap : (S.image (fun t => (decision rule a t).focus)).card ≤ cap)
    (hfirst : ∀ t ∈ S, ∀ j, orderedAt (orders j) (eligibleAt rule a t) 0 ∈ blockSet rule a t)
    (hsmall : ∀ t ∈ S, variableWidth (rankAt orders rule a t) < T)
    (hmass : ∀ t ∈ S, (augmented rule a t ∩ cut).card ≤ mass (variableWidth (rankAt orders rule a t))) :
    ∑ t ∈ S, (augmented rule a t ∩ cut).card ≤
      (∑ b ∈ Finset.Ico 1 T, mass b * (k+1) * (2*b-1)) * cap := by
  let w (t : ℕ) := variableWidth (rankAt orders rule a t)
  let f (t : ℕ) := (decision rule a t).focus
  have hr (t : ℕ) : 0 < rankAt orders rule a t := leastRank_pos orders _ _
  have hmaps : ∀ t ∈ S, w t ∈ Finset.Ico 1 T := fun t ht =>
    Finset.mem_Ico.mpr ⟨variableWidth_pos _ (hr t),hsmall t ht⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun t => (augmented rule a t ∩ cut).card),Finset.sum_mul]
  apply Finset.sum_le_sum
  intro b hb
  let R := S.filter (fun t => w t = b)
  have hsub : R ⊆ S := Finset.filter_subset _ _
  have hcard := rank_class_card orders rule a hi R (Finset.Ioc ((b-1)^2) (b^2))
    (fun t ht => hfirst t (hsub ht)) (fun t ht => sqrt_rank_class (hr t) (Finset.mem_filter.mp ht).2)
  rw [sqrt_rank_class_card (Finset.mem_Ico.mp hb).1] at hcard
  have hf : (R.image f).card ≤ cap := (Finset.card_le_card (Finset.image_subset_image hsub)).trans hcap
  have hc : R.card ≤ cap*(k+1)*(2*b-1) := hcard.trans (by gcongr)
  calc
    _ ≤ ∑ _t ∈ R, mass b := Finset.sum_le_sum (fun t ht =>
      (hmass t (hsub ht)).trans_eq (congrArg mass (Finset.mem_filter.mp ht).2))
    _ = R.card * mass b := by simp
    _ ≤ (cap*(k+1)*(2*b-1))*mass b := Nat.mul_le_mul_right _ hc
    _ = _ := by ring

/-- D.5, including the coefficient of each width in the source sum. -/
theorem lemma_D_5 (O : OracleFamily) (orders : Fin (k+1) → Equiv.Perm ℕ) {a : ℕ → ℕ} {z : ℕ}
    (hp : Presents a (O.language z)) (hi : Function.Injective a) :
    let rule := variablePairedRule O orders
    ∃ U, ∀ i n T (S : Finset ℕ),
      let cut := headSet (orders i) (O.language z) n
      (∀ t ∈ S, U ≤ t ∧ (∃ x ∈ augmented rule a t, x ∈ cut) ∧ variableWidth (rankAt orders rule a t) < T) →
      ∑ t ∈ S, (augmented rule a t ∩ cut).card ≤
        (∑ b ∈ Finset.Ico 1 T, ((k+1)*b+2)*(k+1)*(2*b-1)) * (2*Nat.log2 n+1) := by
  intro rule
  obtain ⟨U,hU⟩ := lemma_D_3 O orders hp hi
  refine ⟨U,?_⟩
  intro i n T S cut hS
  let sz (m : ℕ) := (variableWidth m,2)
  have hs (m : ℕ) (hm : 0 < m) : 0 < (sz m).1 ∧ 0 < (sz m).2 := ⟨variableWidth_pos m hm,Nat.zero_lt_two⟩
  apply sqrt_small_sum orders rule a hi S cut T _ (fun b => (k+1)*b+2)
    (hU i n S (fun t ht => ⟨(hS t ht).1,(hS t ht).2.1⟩))
  · intro t ht j
    obtain ⟨x,hx,_⟩ := (hS t ht).2.1
    exact multi_first_mem orders sz hs (fun _ _ => Equiv.refl _) true a t j (creation_of_point rule a hx)
  · exact fun t ht => (hS t ht).2.2
  · exact fun t _ => (Finset.card_le_card Finset.inter_subset_left).trans
      (multi_mass orders sz hs (fun _ _ => Equiv.refl _) true a t)

theorem groupedSizes_mono {r s : ℕ} (h : r ≤ s) :
    (groupedSizes r).1 ≤ (groupedSizes s).1 ∧ (groupedSizes r).2 ≤ (groupedSizes s).2 := by
  have h' : (r : ℝ) ≤ s := by exact_mod_cast h
  constructor <;> exact Nat.ceil_mono (Real.rpow_le_rpow (by positivity) h' (by norm_num))

/-- E.5 for every priority realization and every minimum-rank cutoff. -/
theorem lemma_E_5 (O : OracleFamily) (orders : Fin (k+1) → Equiv.Perm ℕ) (π : Priorities)
    {a : ℕ → ℕ} {z : ℕ} (hp : Presents a (O.language z)) (hi : Function.Injective a) :
    let rule := groupedRule O orders π
    ∃ U, ∀ i n T (S : Finset ℕ),
      let cut := headSet (orders i) (O.language z) n
      (∀ t ∈ S, U ≤ t ∧ (∃ x ∈ augmented rule a t, x ∈ cut) ∧ rankAt orders rule a t < T) →
      ∑ t ∈ S, (augmented rule a t ∩ cut).card ≤
        ((k+1)*(T-1)*((k+1)*(groupedSizes T).1+(groupedSizes T).2+1))*(2*Nat.log2 n+1) := by
  intro rule
  obtain ⟨U,hU⟩ := lemma_E_3 O orders π hp hi
  refine ⟨U,?_⟩
  intro i n T S cut hS
  have hc := rank_class_card orders rule a hi S (Finset.Ico 1 T) (fun t ht j => by
    obtain ⟨x,hx,_⟩ := (hS t ht).2.1
    exact multi_first_mem orders groupedSizes groupedSizes_pos π false a t j (creation_of_point rule a hx))
    (fun t ht => Finset.mem_Ico.mpr ⟨leastRank_pos orders _ _,(hS t ht).2.2⟩)
  rw [Nat.card_Ico] at hc
  have hf := hU i n S (fun t ht => ⟨(hS t ht).1,(hS t ht).2.1⟩)
  have hcard : S.card ≤ (2*Nat.log2 n+1)*(k+1)*(T-1) := hc.trans (by gcongr)
  let M := (k+1)*(groupedSizes T).1+(groupedSizes T).2+1
  calc
    _ ≤ ∑ _t ∈ S, M := Finset.sum_le_sum (fun t ht => by
      have hb := (Finset.card_le_card (Finset.inter_subset_left (s₁ := augmented rule a t) (s₂ := cut))).trans
        (multi_mass orders groupedSizes groupedSizes_pos π false a t)
      have hh := groupedSizes_mono (hS t ht).2.2.le
      exact hb.trans ((Nat.add_le_add (Nat.mul_le_mul_left _ hh.1) hh.2).trans (Nat.le_succ _)))
    _ = S.card*M := by simp
    _ ≤ ((2*Nat.log2 n+1)*(k+1)*(T-1))*M := Nat.mul_le_mul_right _ hcard
    _ = _ := by dsimp [M]; ring

end GenLimit.DenseGeneration.MultiOrder
