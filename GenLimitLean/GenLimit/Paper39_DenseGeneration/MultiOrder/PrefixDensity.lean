import GenLimit.Paper39_DenseGeneration.MultiOrder.Heads

/-!
# Density in the finite ordered heads of a sparse target

The canonical increasing enumeration of target ranks turns Definition 5.1
into the liminf of the fractions won inside its first `n` strings. This
also identifies the ambient cutoff needed by the finite pairing estimate.
-/

namespace GenLimit.DenseGeneration.MultiOrder

open Filter KleinbergWei
open scoped Classical Topology

theorem head_cutoff_iff (σ : Equiv.Perm ℕ) {K : Language} (hK : K.Infinite) (n : ℕ) {x : ℕ} (hx : x ∈ K) :
    x ∈ headSet σ K n ↔ σ.symm x < σ.symm (orderedAt σ K n) := by
  have hmem : σ.symm x ∈ σ ⁻¹' K := by simpa using hx
  have hcount := Nat.count_nth_of_infinite (p := (· ∈ σ ⁻¹' K)) (infinite_ranks σ hK) n
  constructor
  · intro h
    apply head_before σ hK (orderedAt_mem σ hK n) _ h
    intro hn
    have hlt := ((head_mem_iff σ hK n _).mp hn).2
    rw [orderedAt,Equiv.symm_apply_apply,hcount] at hlt
    exact hlt.false
  · intro h
    apply (head_mem_iff σ hK _ _).mpr ⟨hx,?_⟩
    rw [orderedAt,Equiv.symm_apply_apply] at h
    exact (Nat.count_strict_mono hmem h).trans_eq hcount

theorem filter_target_cut (σ : Equiv.Perm ℕ) {K : Language} (hK : K.Infinite) (n : ℕ)
    (S : Finset ℕ) (hS : (S : Set ℕ) ⊆ K) :
    S.filter (fun x => σ.symm x < σ.symm (orderedAt σ K n)) = S ∩ headSet σ K n := by
  ext x
  simp only [Finset.mem_filter,Finset.mem_inter]
  exact and_congr_right (fun hx => (head_cutoff_iff σ hK n (hS hx)).symm)

theorem densityIn_head (σ : Equiv.Perm ℕ) (D K : Language) (hK : K.Infinite) :
    densityIn σ D K hK = liminf (fun n : ℕ => (((headSet σ K n).filter (· ∈ D)).card : ℝ) / n) atTop := by
  let E := OrderedLanguage.increasing (σ ⁻¹' K) (infinite_ranks σ hK)
  have hc (n : ℕ) : E.prefixCount (σ ⁻¹' (D ∩ K)) n = ((headSet σ K n).filter (· ∈ D)).card := by
    classical
    rw [headSet,Finset.filter_image,Finset.card_image_of_injective _ (orderedAt_inj σ hK)]
    unfold OrderedLanguage.prefixCount
    apply congrArg Finset.card
    ext j
    simp only [Finset.mem_filter]
    apply and_congr_right
    intro _
    change (orderedAt σ K j ∈ D ∧ orderedAt σ K j ∈ K) ↔ _
    simp only [orderedAt_mem σ hK,and_true]
  change liminf (E.prefixRatio (σ ⁻¹' (D ∩ K))) atTop = _
  apply congrArg (fun f : ℕ → ℝ => liminf f atTop)
  funext n
  by_cases hn : n = 0
  · simp [hn]
  · rw [OrderedLanguage.prefixRatio,if_neg hn,hc]

/-- A lower estimate for all positive prefix sizes with a vanishing
normalized additive error implies the same lower density. -/
theorem densityIn_of_error (σ : Equiv.Perm ℕ) (D K : Language) (hK : K.Infinite) (γ : ℝ)
    (err : ℕ → ℝ) (hz : Tendsto (fun n : ℕ => err n / n) atTop (𝓝 0))
    (h : ∀ n, 0 < n → γ * n ≤ ((headSet σ K n).filter (· ∈ D)).card + err n) :
    γ ≤ densityIn σ D K hK := by
  rw [densityIn_head]
  let u (n : ℕ) := (((headSet σ K n).filter (· ∈ D)).card : ℝ) / n
  have hle : ∀ᶠ n : ℕ in atTop, γ - err n / n ≤ u n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hp : (0 : ℝ) < n := by exact_mod_cast hn
    dsimp only [u]
    rw [le_div_iff₀ hp,sub_mul,div_mul_cancel₀ _ hp.ne']
    linarith [h n hn]
  have hu (n : ℕ) : u n ≤ 1 := by
    apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
    exact_mod_cast (Finset.card_filter_le ..).trans_eq (head_card σ hK n)
  have hlim : Tendsto (fun n : ℕ => γ - err n / n) atTop (𝓝 γ) := by
    simpa using (tendsto_const_nhds (x := γ)).sub hz
  exact hlim.liminf_eq.ge.trans (liminf_le_liminf hle hlim.isBoundedUnder_ge
    (isCoboundedUnder_ge_of_le atTop hu))

end GenLimit.DenseGeneration.MultiOrder
