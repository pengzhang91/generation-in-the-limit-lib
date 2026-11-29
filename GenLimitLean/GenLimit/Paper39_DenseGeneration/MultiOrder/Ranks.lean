import GenLimit.Paper39_DenseGeneration.MultiOrder.Foci

/-! # Charging small reservations to distinct focus ranks

A creation reserves the first eligible point in each order. A fixed focus,
coordinate attaining the minimum, and one-based focus rank therefore
identify at most one creation. The resulting weighted bound retains the
individual width classes used in the paper.
-/

namespace GenLimit.DenseGeneration.MultiOrder

open Blocks
open scoped Classical BigOperators

variable {k : ℕ} {O : OracleFamily}

noncomputable def firstFocusRank (σ : Equiv.Perm ℕ) (F A : Language) : ℕ :=
  Nat.count (· ∈ σ ⁻¹' F) (σ.symm (orderedAt σ A 0)) + 1

theorem leastRank_attained (orders : Fin (k+1) → Equiv.Perm ℕ) (F A : Language) :
    ∃ i, firstFocusRank (orders i) F A = leastRank orders F A := by
  unfold leastRank
  let g (i : Fin (k+1)) := firstFocusRank (orders i) F A
  have hm := Finset.min'_mem (Finset.univ.image g) ⟨_,Finset.mem_image_of_mem g (Finset.mem_univ (0 : Fin (k+1)))⟩
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hm
  exact ⟨i,hi⟩

theorem leastRank_le (orders : Fin (k+1) → Equiv.Perm ℕ) (F A : Language) (i : Fin (k+1)) :
    leastRank orders F A ≤ firstFocusRank (orders i) F A :=
  Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)

theorem rankAt_le_prefix (orders : Fin (k+1) → Equiv.Perm ℕ) (rule : Rule O) (a : ℕ → ℕ)
    {t n z x : ℕ} (i : Fin (k+1)) (hx : x ∈ blockSet rule a t)
    (hc : x ∈ headSet (orders i) (O.language z) n)
    (hsub : O.language (decision rule a t).focus ⊆ O.language z) :
    rankAt orders rule a t ≤ n := by
  let σ := orders i
  let A := eligibleAt rule a t
  let F := O.language (decision rule a t).focus
  have hxe : x ∈ A := block_eligible rule a t hx
  have hmem : σ.symm x ∈ σ ⁻¹' A := by simpa using hxe
  have hle : σ.symm (orderedAt σ A 0) ≤ σ.symm x := by
    rw [orderedAt,Equiv.symm_apply_apply,← Nat.nth_count hmem]
    exact Nat.nth_monotone (infinite_ranks σ (eligibleAt_infinite rule a t)) (Nat.zero_le _)
  have hb := ((head_mem_iff σ (O.infinite' z) n x).mp hc).2
  apply (leastRank_le orders F A i).trans
  exact Nat.succ_le_of_lt ((Nat.count_monotone _ hle).trans_lt
    ((Nat.count_mono_left (p := (· ∈ σ ⁻¹' F)) (q := (· ∈ σ ⁻¹' O.language z))
      (fun _ h => hsub h)).trans_lt hb))

/-- Per width-class bound, for any finite set of allowed minimum ranks. -/
theorem rank_class_card (orders : Fin (k+1) → Equiv.Perm ℕ) (rule : Rule O) (a : ℕ → ℕ)
    (hi : Function.Injective a) (S ranks : Finset ℕ)
    (hfirst : ∀ t ∈ S, ∀ i : Fin (k+1), orderedAt (orders i) (eligibleAt rule a t) 0 ∈ blockSet rule a t)
    (hr : ∀ t ∈ S, rankAt orders rule a t ∈ ranks) :
    S.card ≤ (S.image (fun t => (decision rule a t).focus)).card * (k+1) * ranks.card := by
  classical
  let f (t : ℕ) := (decision rule a t).focus
  let A := eligibleAt rule a
  let j (t : ℕ) := (leastRank_attained orders (O.language (f t)) (A t)).choose
  have hj (t : ℕ) : firstFocusRank (orders (j t)) (O.language (f t)) (A t) = rankAt orders rule a t :=
    (leastRank_attained orders (O.language (f t)) (A t)).choose_spec
  let key (t : ℕ) := ((f t,j t),rankAt orders rule a t)
  let keys := ((S.image f) ×ˢ (Finset.univ : Finset (Fin (k+1)))) ×ˢ ranks
  have hinj : Set.InjOn key (S : Set ℕ) := by
    intro u hu v hv he
    by_contra hne
    have hfo : f u = f v := congrArg (fun p => p.1.1) he
    have hco : j u = j v := congrArg (fun p => p.1.2) he
    have hra : rankAt orders rule a u = rankAt orders rule a v := congrArg Prod.snd he
    rw [← hj u,← hj v,hfo,hco] at hra
    let σ := orders (j v)
    have hm (w : ℕ) (hw : w ∈ S) : orderedAt σ (A w) 0 ∈ O.language (f w) :=
      (block_eligible rule a w (hfirst w hw (j v))).1
    have hmu := hm u hu
    rw [hfo] at hmu
    have hpoint : orderedAt σ (A u) 0 = orderedAt σ (A v) 0 := by
      apply σ.symm.injective
      exact Nat.count_injective (p := (· ∈ σ ⁻¹' O.language (f v))) (by simpa using hmu)
        (by simpa using hm v hv) (Nat.succ.inj hra)
    exact Finset.disjoint_left.mp (augmented_disjoint rule a hi hne)
      (block_subset_augmented rule a u (hfirst u hu (j v)))
      (hpoint.symm ▸ block_subset_augmented rule a v (hfirst v hv (j v)))
  have hle := Finset.card_le_card_of_injOn (s := S) (t := keys) key (fun t ht =>
    Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ht,Finset.mem_univ _⟩,hr t ht⟩) hinj
  simpa [keys,f] using hle

theorem sqrt_rank_class {r b : ℕ} (hr : 0 < r) (he : variableWidth r = b) :
    r ∈ Finset.Ioc ((b-1)^2) (b^2) := by
  have hb : 0 < b := he ▸ variableWidth_pos r hr
  have h := (Nat.ceil_eq_iff hb.ne').mp he
  have h1 := (Real.lt_sqrt (by positivity : 0 ≤ ((b-1 : ℕ) : ℝ))).mp h.1
  have h2 := (Real.sqrt_le_iff).mp h.2
  exact Finset.mem_Ioc.mpr ⟨by exact_mod_cast h1,by exact_mod_cast h2.2⟩

theorem sqrt_rank_class_card {b : ℕ} (hb : 0 < b) :
    (Finset.Ioc ((b-1)^2) (b^2)).card = 2*b-1 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  rw [Nat.card_Ioc]
  simp only [Nat.succ_sub_one]
  have h : (j+1)^2 = j^2+(2*j+1) := by ring
  change (j+1)^2-j^2 = 2*(j+1)-1
  rw [h,Nat.add_sub_cancel_left]
  omega

theorem multi_first_mem (orders : Fin (k+1) → Equiv.Perm ℕ) (sizes : ℕ → ℕ × ℕ)
    (hs : ∀ m, 0 < m → 0 < (sizes m).1 ∧ 0 < (sizes m).2) (π : Priorities) (paired : Bool)
    (a : ℕ → ℕ) (t : ℕ) (i : Fin (k+1)) :
    let rule := makeRule O orders sizes hs π paired
    tick rule a t = true → orderedAt (orders i) (eligibleAt rule a t) 0 ∈ blockSet rule a t := by
  intro rule ht
  rw [blockSet_makeRule orders sizes hs π paired a t ht]
  apply heads_subset_padded
  apply head_subset_heads _ _ _ i
  exact Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (hs _ (leastRank_pos orders _ _)).1,rfl⟩

end GenLimit.DenseGeneration.MultiOrder
