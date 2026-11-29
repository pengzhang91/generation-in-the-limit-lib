import GenLimit.Paper39_DenseGeneration.MultiOrder.PatientCredit
import GenLimit.Paper39_DenseGeneration.MultiOrder.Incomplete
import GenLimit.Paper39_DenseGeneration.MultiOrder.PrefixDensity
import GenLimit.Paper39_DenseGeneration.Blocks.Sums

/-!
# Theorem 5.3: density of the fixed-width paired machine

On each ordered target prefix, sum the genuine complete-head credits.
Only the finite initial segment and logarithmically many subsequent
incomplete heads can lose credit. The width and number of orders are
fixed, so their normalized loss vanishes.
-/

namespace GenLimit.DenseGeneration.MultiOrder

open Blocks Filter
open scoped Classical BigOperators Topology

variable {k : ℕ} {O : OracleFamily}

theorem paired_body (orders : Fin (k+1) → Equiv.Perm ℕ) (w : ℕ → ℕ) (hw : ∀ m, 0 < m → 0 < w m)
    (a : ℕ → ℕ) (t : ℕ) (ht : tick (pairedRule O orders w hw) a t = true) :
    let rule := pairedRule O orders w hw
    blockSet rule a t = padded orders (eligibleAt rule a t) (w (rankAt orders rule a t)) 2 :=
  blockSet_makeRule orders (fun m => (w m,2)) (fun m hm => ⟨hw m hm,Nat.zero_lt_two⟩)
    (fun _ _ => Equiv.refl _) true a t ht

/-- Operational complete-head credit on the first `n` target positions,
for fixed or varying paired widths. -/
theorem paired_target_credit (orders : Fin (k+1) → Equiv.Perm ℕ) (w : ℕ → ℕ)
    (hw : ∀ m, 0 < m → 0 < w m) {a : ℕ → ℕ} {z : ℕ} (hp : Presents a (O.language z))
    (t : ℕ) (i : Fin (k+1)) (n : ℕ) :
    let rule := pairedRule O orders w hw
    let b := w (rankAt orders rule a t)
    let K := O.language z
    let cut := headSet (orders i) K n
    (blockSet rule a t : Set ℕ) ⊆ K →
      CompleteHead (orders i) (blockSet rule a t) b cut →
      (1/2 : ℝ) * pairedFactor (k+1) b * (augmented rule a t ∩ cut).card ≤
        ((blockSet rule a t ∩ cut.filter (· ∈ GeneratorFirst a (output rule a))).card : ℝ) := by
  intro rule b K cut hsub hc
  cases he : (play rule a t).newBlock with
  | none => simp [blockSet,augmented,he]
  | some B =>
    have ht : tick rule a t = true := by simp [tick,he]
    have hshape := paired_body orders w hw a t ht
    have hau : augmented rule a t = withTrigger rule a t (blockSet rule a t) := by simp [blockSet,augmented,he]
    have hpres : Set.range a = K := hp
    have hcov : (augmented rule a t : Set ℕ) ⊆ K := by
      intro x hx
      rcases Finset.mem_insert.mp (augmented_subset rule a t hx) with rfl | h
      · exact hpres ▸ Set.mem_range_self _
      · exact hsub h
    have h := paired_credit O orders w hw a t B he
    dsimp only at hshape
    change (blockSet rule a t) = padded orders (eligibleAt rule a t) b 2 at hshape
    let S := padded orders (eligibleAt rule a t) b 2
    change (S : Set ℕ) ⊆ Set.range a → ∀ j r,
      (∀ x ∈ finiteHead (orders j) S b, (orders j).symm x < r) →
      (1/2 : ℝ) * pairedFactor (k+1) b *
        ((withTrigger rule a t S).filter (fun x => (orders j).symm x < r)).card ≤
          ((S.filter (fun x => (orders j).symm x < r ∧ x ∈ GeneratorFirst a (output rule a))).card : ℝ) at h
    change blockSet rule a t = S at hshape
    rw [← hshape,← hau] at h
    let r := (orders i).symm (orderedAt (orders i) K n)
    have hvisit : (blockSet rule a t : Set ℕ) ⊆ Set.range a := hpres.symm ▸ hsub
    have hwin := h hvisit i r (fun x hx =>
      (head_cutoff_iff (orders i) (O.infinite' z) n (hsub (Finset.filter_subset _ _ hx))).mp (hc hx))
    have hleft := filter_target_cut (orders i) (O.infinite' z) n (augmented rule a t) hcov
    let D := GeneratorFirst a (output rule a)
    have hright : (blockSet rule a t).filter (fun x => (orders i).symm x < r ∧ x ∈ D) =
        blockSet rule a t ∩ cut.filter (· ∈ D) := by
      ext x
      simp only [Finset.mem_filter,Finset.mem_inter]
      constructor
      · rintro ⟨hx,hr,hd⟩
        exact ⟨hx,(head_cutoff_iff (orders i) (O.infinite' z) n (hsub hx)).mpr hr,hd⟩
      · rintro ⟨hx,hc,hd⟩
        exact ⟨hx,(head_cutoff_iff (orders i) (O.infinite' z) n (hsub hx)).mp hc,hd⟩
    change (1/2 : ℝ) * pairedFactor (k+1) b * ((augmented rule a t).filter (fun x => (orders i).symm x < r)).card ≤
      (((blockSet rule a t).filter (fun x => (orders i).symm x < r ∧ x ∈ D)).card : ℝ) at hwin
    rwa [hleft,hright] at hwin

private theorem fixed_mass (orders : Fin (k+1) → Equiv.Perm ℕ) (m : ℕ) (hm : 0 < m) (a : ℕ → ℕ) (t : ℕ) :
    (augmented (fixedPairedRule O orders m hm) a t).card ≤ (k+1)*m+2 := by
  let rule := fixedPairedRule O orders m hm
  cases he : (play rule a t).newBlock with
  | none =>
    change (augmented rule a t).card ≤ _
    simp [augmented,he]
  | some B =>
    have ht : tick rule a t = true := by simp [tick,he]
    have hshape := paired_body orders (fun _ => m) (fun _ _ => hm) a t ht
    change blockSet rule a t = padded orders (eligibleAt rule a t) m 2 at hshape
    have hA := eligibleAt_infinite rule a t
    have hsize : (blockSet rule a t).card < (k+1)*m+2 := by
      rw [hshape]
      exact (padded_size_bounds orders hA (b := m) Nat.zero_lt_two).2
    have haug := (Finset.card_le_card (augmented_subset rule a t)).trans (Finset.card_insert_le ..)
    change (augmented rule a t).card ≤ _
    omega

theorem fixed_prefix_bound (orders : Fin (k+1) → Equiv.Perm ℕ) (m : ℕ) (hm : 0 < m)
    {a : ℕ → ℕ} {z : ℕ} (hp : Presents a (O.language z)) (hi : Function.Injective a) :
    let rule := fixedPairedRule O orders m hm
    let D := GeneratorFirst a (output rule a)
    let γ := (1/2 : ℝ) * pairedFactor (k+1) m
    ∃ T, ∀ i n, γ * n ≤ ((headSet (orders i) (O.language z) n).filter (· ∈ D)).card +
      ((T + Nat.log2 n + 1)*((k+1)*m+2) : ℕ) := by
  intro rule D γ
  obtain ⟨U,hU⟩ := lemma_5_7 O orders m hm hp hi
  obtain ⟨V,hV⟩ := eventual_focus_subset O a (tick rule a) hp (cofinal_creation rule a)
  let T := max U V
  let M := (k+1)*m+2
  refine ⟨T,?_⟩
  intro i n
  let K := O.language z
  let cut := headSet (orders i) K n
  have hvisit : (cut : Set ℕ) ⊆ Set.range a := by
    rw [show Set.range a = K from hp]; exact head_subset _ (O.infinite' z) _
  obtain ⟨R,hR,htotal⟩ := prefix_partition rule a hi cut hvisit
  let late := R.filter (fun t => T ≤ t ∧ ¬ CompleteHead (orders i) (blockSet rule a t) m cut)
  let bad := Finset.range T ∪ late
  have hl : late.card ≤ Nat.log2 (n/m)+1 := by
    apply hU i n late
    intro t ht
    obtain ⟨hr,ht,hinc⟩ := Finset.mem_filter.mp ht
    obtain ⟨x,hx⟩ := hR t hr
    exact ⟨(le_max_left U V).trans ht,hinc,x,Finset.mem_inter.mp hx⟩
  have hbc : bad.card ≤ T + Nat.log2 n + 1 := by
    have hlog : Nat.log2 (n/m) ≤ Nat.log2 n := by
      rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
      exact Nat.log_monotone (Nat.div_le_self ..)
    have h := Finset.card_union_le (Finset.range T) late
    rw [Finset.card_range] at h
    change (Finset.range T ∪ late).card ≤ _
    omega
  have hγ : γ ≤ 1 := by
    have hm' : (0:ℝ) ≤ m := by positivity
    have hnn : 0 ≤ (4 * (((k+1 : ℕ) : ℝ)*m+1)^(1-1/((k+1 : ℕ):ℝ))+1) / (m:ℝ) := by positivity
    dsimp [γ,pairedFactor]
    linarith
  have hw := total_credit rule a hi cut R bad D γ hγ htotal (fun t hr ht => by
    have hTt : T ≤ t := by
      by_contra! hlt
      exact ht (Finset.mem_union_left _ (Finset.mem_range.mpr hlt))
    have hcomplete : CompleteHead (orders i) (blockSet rule a t) m cut := by
      by_contra hn
      exact ht (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr,hTt,hn⟩))
    have hsub : (blockSet rule a t : Set ℕ) ⊆ K := by
      intro x hx
      have hf := (block_eligible rule a t hx).1
      rw [decision_focus] at hf
      exact hV (t+1) ((le_max_right U V).trans (hTt.trans (Nat.le_succ t))) hf
    exact paired_target_credit orders (fun _ => m) (fun _ _ => hm) hp t i n hsub hcomplete)
  have hsum : ∑ t ∈ R.filter (· ∈ bad), (augmented rule a t ∩ cut).card ≤ (T+Nat.log2 n+1)*M := by
    calc
      _ ≤ ∑ _t ∈ R.filter (· ∈ bad), M := Finset.sum_le_sum (fun t _ =>
        (Finset.card_le_card Finset.inter_subset_left).trans (fixed_mass orders m hm a t))
      _ = (R.filter (· ∈ bad)).card * M := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ ((Finset.card_le_card (fun _ hx => (Finset.mem_filter.mp hx).2)).trans hbc)
  change γ * n ≤ ((cut.filter (· ∈ D)).card : ℝ) + (((T + Nat.log2 n + 1)*M : ℕ) : ℝ)
  rw [show cut.card = n from head_card (orders i) (O.infinite' z) n] at hw
  exact hw.trans (add_le_add_left (Nat.cast_le.mpr hsum) _)

/-- Theorem 5.3. One paired patient-scope machine achieves the simultaneous
fixed-width density for every repetition-free exact presentation (hence for
every realized adaptive play). -/
theorem theorem_5_3 (O : OracleFamily) (orders : Fin (k+1) → Equiv.Perm ℕ) (m : ℕ) (hm : 0 < m)
    {a : ℕ → ℕ} {z : ℕ} (hp : Presents a (O.language z)) (hi : Function.Injective a) :
    ValidRun (output (fixedPairedRule O orders m hm) a) a (O.language z) ∧
    (1/2 : ℝ) * pairedFactor (k+1) m ≤ lowerDensity orders
      (GeneratorFirst a (output (fixedPairedRule O orders m hm) a)) (O.language z) (O.infinite' z) := by
  refine ⟨lemma_5_4 O orders m hm hp, (le_lowerDensity_iff ..).mpr ?_⟩
  obtain ⟨T,hT⟩ := fixed_prefix_bound orders m hm hp hi
  let M := (k+1)*m+2
  have hz := (GenLimit.tendsto_countingError_div (T+1)).mul_const (M:ℝ)
  have herr : Tendsto (fun n : ℕ => (((T+Nat.log2 n+1)*M : ℕ) : ℝ)/n) atTop (𝓝 0) := by
    simpa only [Nat.cast_mul,mul_div_right_comm,zero_mul,
      show ∀ n, T+Nat.log2 n+1 = T+1+Nat.log2 n by intro n; omega] using hz
  intro i
  exact densityIn_of_error _ _ _ (O.infinite' z) _ _ herr (fun n _ => hT i n)

end GenLimit.DenseGeneration.MultiOrder
