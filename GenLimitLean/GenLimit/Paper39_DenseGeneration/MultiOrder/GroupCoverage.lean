import GenLimit.Paper39_DenseGeneration.MultiOrder.GroupedFactor
import GenLimit.Paper39_DenseGeneration.MultiOrder.PrefixDensity

/-! # Prefix mass covered by complete partition groups

Each crossed group misses at least one of its points. Its contribution to
the prefix is therefore at most g−1. The unused unit in a crossed group,
or the positive crossing allowance when there is no such group, also
covers the possible creation trigger.
-/

namespace GenLimit.DenseGeneration.MultiOrder

open scoped Classical BigOperators

theorem complete_group_mass {S cut : Finset ℕ} (P : Finpartition S) (rank : ℕ → ℕ) (q g : ℕ)
    (hcut : ∀ x ∈ S, x ∈ cut ↔ rank x < q) (hs : ∀ G ∈ P.parts, G.card = g) :
    (S ∩ cut).card ≤ (∑ G ∈ P.parts.filter (· ⊆ cut), G.card) + crossingNumber P rank q * (g-1) := by
  classical
  have hdis : (P.parts : Set (Finset ℕ)).PairwiseDisjoint (fun G => G ∩ cut) :=
    fun _ hG _ hH hn => (P.disjoint hG hH hn).mono Finset.inter_subset_left Finset.inter_subset_left
  have he : P.parts.biUnion (fun G => G ∩ cut) = S ∩ cut := by
    ext x
    simp only [Finset.mem_biUnion,Finset.mem_inter]
    constructor
    · rintro ⟨G,hG,hx,hc⟩; exact ⟨P.subset hG hx,hc⟩
    · rintro ⟨hx,hc⟩; obtain ⟨G,hG,hx⟩ := P.exists_mem hx; exact ⟨G,hG,hx,hc⟩
  have local_le (G : Finset ℕ) (hG : G ∈ P.parts) : (G ∩ cut).card ≤ (if G ⊆ cut then G.card else 0) +
      (if Crossed rank q G then g-1 else 0) := by
    by_cases hc : G ⊆ cut
    · rw [if_pos hc,Finset.inter_eq_left.mpr hc]; omega
    rw [if_neg hc,zero_add]
    by_cases h : (G ∩ cut).Nonempty
    · obtain ⟨x,hx⟩ := h
      obtain ⟨y,hy,hn⟩ := Finset.not_subset.mp hc
      have hcross : Crossed rank q G := ⟨⟨x,(Finset.mem_inter.mp hx).1,
        (hcut x (P.subset hG (Finset.mem_inter.mp hx).1)).mp (Finset.mem_inter.mp hx).2⟩,
        y,hy,le_of_not_gt (fun h => hn ((hcut y (P.subset hG hy)).mpr h))⟩
      rw [if_pos hcross]
      have hl := Finset.card_lt_card (Finset.ssubset_iff_of_subset (Finset.inter_subset_left (s₁ := G) (s₂ := cut))
        |>.mpr ⟨y,hy,fun h => hn (Finset.mem_inter.mp h).2⟩)
      rw [hs G hG] at hl
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty]; exact Nat.zero_le _
  rw [← he,Finset.card_biUnion hdis]
  have h := Finset.sum_le_sum local_le
  simpa only [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,crossingNumber] using h

theorem augmented_group_mass {S cut aug : Finset ℕ} (P : Finpartition S) (rank : ℕ → ℕ) (q g b : ℕ)
    (hg : 0 < g) (hb : 0 < b) (hcut : ∀ x ∈ S, x ∈ cut ↔ rank x < q)
    (hs : ∀ G ∈ P.parts, G.card = g) (haug : (aug ∩ cut).card ≤ (S ∩ cut).card+1)
    (hhead : b ≤ (aug ∩ cut).card) (κ : ℝ) (hκ : 1 ≤ κ) (hcross : (crossingNumber P rank q : ℝ) ≤ κ) :
    (1-κ*g/b)*((aug ∩ cut).card : ℝ) ≤ (∑ G ∈ P.parts.filter (· ⊆ cut), G.card : ℕ) := by
  let C := crossingNumber P rank q
  have hbudget : ((C*(g-1)+1 : ℕ) : ℝ) ≤ κ*g := by
    by_cases hz : C = 0
    · simp only [hz,zero_mul,zero_add,Nat.cast_one]
      exact one_le_mul_of_one_le_of_one_le hκ (by exact_mod_cast hg)
    have hc : 1 ≤ (C:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
    have hg' : 1 ≤ g := hg
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hg',Nat.cast_one]
    exact (show (C:ℝ)*(g-1)+1 ≤ C*g by linarith).trans (mul_le_mul_of_nonneg_right hcross (Nat.cast_nonneg _))
  let M : ℝ := (aug ∩ cut).card
  let W : ℝ := (∑ G ∈ P.parts.filter (· ⊆ cut), G.card : ℕ)
  have hcover := complete_group_mass P rank q g hcut hs
  have hw : M ≤ W + ((C*(g-1)+1 : ℕ) : ℝ) := by
    change ((aug ∩ cut).card : ℝ) ≤ ((∑ G ∈ P.parts.filter (· ⊆ cut), G.card : ℕ) : ℝ) + _
    exact_mod_cast (haug.trans (Nat.add_le_add_right hcover 1) |>.trans_eq (Nat.add_assoc ..))
  have hM : (b:ℝ) ≤ M := Nat.cast_le.mpr hhead
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hδ : 0 ≤ κ*g := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have hscale : κ*g ≤ (κ*g/b)*M := by
    calc
      _ = (κ*g/b)*b := (div_mul_cancel₀ _ hb'.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hM (div_nonneg hδ hb'.le)
  change (1-κ*g/b)*M ≤ W
  linarith

end GenLimit.DenseGeneration.MultiOrder
