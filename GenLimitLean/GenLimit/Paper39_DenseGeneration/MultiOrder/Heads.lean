import GenLimit.Paper39_DenseGeneration.MultiOrder.Density
import GenLimit.Paper39_DenseGeneration.MultiOrder.Partition
import GenLimit.Paper39_DenseGeneration.Blocks.Machine

/-!
# Multi-order heads and padding

Take a head in each prescribed enumeration order, then pad their union in
the first order until its size is divisible by the group size. Theorem 2.5
supplies equal-size groups with simultaneous low crossing.
-/

namespace GenLimit.DenseGeneration.MultiOrder

open Blocks
open scoped Classical

variable {k : ℕ}

/-- The string at position `j` among eligible elements in order `σ`. -/
noncomputable def orderedAt (σ : Equiv.Perm ℕ) (A : Language) (j : ℕ) : ℕ :=
  σ (Nat.nth (· ∈ σ ⁻¹' A) j)

theorem orderedAt_mem (σ : Equiv.Perm ℕ) {A : Language} (hA : A.Infinite) (j : ℕ) :
    orderedAt σ A j ∈ A := Nat.nth_mem_of_infinite (infinite_ranks σ hA) j

theorem orderedAt_inj (σ : Equiv.Perm ℕ) {A : Language} (hA : A.Infinite) :
    Function.Injective (orderedAt σ A) := σ.injective.comp (Nat.nth_injective (infinite_ranks σ hA))

noncomputable def headSet (σ : Equiv.Perm ℕ) (A : Language) (b : ℕ) : Finset ℕ :=
  (Finset.range b).image (orderedAt σ A)

theorem head_card (σ : Equiv.Perm ℕ) {A : Language} (hA : A.Infinite) (b : ℕ) :
    (headSet σ A b).card = b := by
  rw [headSet,Finset.card_image_of_injective _ (orderedAt_inj σ hA),Finset.card_range]

theorem head_subset (σ : Equiv.Perm ℕ) {A : Language} (hA : A.Infinite) (b : ℕ) :
    (headSet σ A b : Set ℕ) ⊆ A := by
  rintro x hx
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
  exact orderedAt_mem σ hA j

theorem head_mem_iff (σ : Equiv.Perm ℕ) {A : Language} (hA : A.Infinite) (b x : ℕ) :
    x ∈ headSet σ A b ↔ x ∈ A ∧ Nat.count (· ∈ σ ⁻¹' A) (σ.symm x) < b := by
  constructor
  · intro hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    refine ⟨orderedAt_mem σ hA _,?_⟩
    rw [orderedAt,Equiv.symm_apply_apply]
    exact (Nat.count_nth_of_infinite (p := (· ∈ σ ⁻¹' A)) (infinite_ranks σ hA) j).trans_lt (Finset.mem_range.mp hj)
  · rintro ⟨hx,hr⟩
    have hrank : σ.symm x ∈ σ ⁻¹' A := by simpa using hx
    exact Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr hr,
      (congrArg σ (Nat.nth_count hrank)).trans (σ.apply_symm_apply x)⟩

theorem head_before (σ : Equiv.Perm ℕ) {A : Language} (hA : A.Infinite) {b x y : ℕ}
    (hx : x ∈ A) (hnot : x ∉ headSet σ A b) (hy : y ∈ headSet σ A b) :
    σ.symm y < σ.symm x := by
  by_contra! he
  apply hnot
  exact (head_mem_iff σ hA b x).mpr ⟨hx,(Nat.count_monotone _ he).trans_lt ((head_mem_iff σ hA b y).mp hy).2⟩

variable (orders : Fin (k+1) → Equiv.Perm ℕ)

noncomputable def heads (A : Language) (b : ℕ) : Finset ℕ :=
  Finset.univ.biUnion fun i => headSet (orders i) A b

theorem head_subset_heads (A : Language) (b : ℕ) (i : Fin (k+1)) :
    headSet (orders i) A b ⊆ heads orders A b :=
  fun _ hx => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩

theorem heads_card_le (A : Language) (hA : A.Infinite) (b : ℕ) :
    (heads orders A b).card ≤ (k+1)*b := by
  apply Finset.card_biUnion_le.trans
  simp [head_card _ hA]

private def padCount (n s : ℕ) := if n % s = 0 then 0 else s - n % s

private theorem pad_divides (n s : ℕ) (hs : 0 < s) : s ∣ n + padCount n s := by
  by_cases h : n % s = 0
  · simpa [padCount,h] using Nat.dvd_of_mod_eq_zero h
  · refine ⟨n/s + 1,?_⟩
    have hd := Nat.mod_add_div n s
    have hr := Nat.mod_lt n hs
    simp only [padCount,if_neg h,Nat.mul_add,Nat.mul_one]
    omega

/-- The first order supplies exactly the missing number of new elements. -/
noncomputable def padded (A : Language) (b s : ℕ) : Finset ℕ :=
  let H := heads orders A b
  H ∪ headSet (orders 0) (A \ (H : Set ℕ)) (padCount H.card s)

theorem heads_subset_padded (A : Language) (b s : ℕ) :
    heads orders A b ⊆ padded orders A b s := Finset.subset_union_left

theorem padded_subset {A : Language} (hA : A.Infinite) (b s : ℕ) :
    (padded orders A b s : Set ℕ) ⊆ A := by
  intro x hx
  rcases Finset.mem_union.mp hx with h | h
  · obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h
    exact head_subset _ hA _ hi
  · exact (head_subset _ (hA.diff (heads orders A b).finite_toSet) _ h).1

theorem padded_card {A : Language} (hA : A.Infinite) (b s : ℕ) :
    (padded orders A b s).card = (heads orders A b).card + padCount (heads orders A b).card s := by
  let H := heads orders A b
  let extra := headSet (orders 0) (A \ (H : Set ℕ)) (padCount H.card s)
  have ha := hA.diff H.finite_toSet
  have hdis : Disjoint H extra := by
    apply Finset.disjoint_left.mpr
    intro x hx he
    exact (head_subset _ ha _ he).2 hx
  exact (Finset.card_union_of_disjoint hdis).trans (congrArg (H.card + ·) (head_card _ ha _))

theorem first_mem_padded (A : Language) {b : ℕ} (hb : 0 < b) (s : ℕ) :
    orderedAt (orders 0) A 0 ∈ padded orders A b s :=
  heads_subset_padded orders A b s (head_subset_heads orders A b 0
    (Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr hb,rfl⟩))

theorem padded_size_bounds {A : Language} (hA : A.Infinite) {b s : ℕ} (hs : 0 < s) :
    s ∣ (padded orders A b s).card ∧ (padded orders A b s).card < (k+1)*b+s := by
  rw [padded_card orders hA]
  refine ⟨pad_divides _ _ hs,?_⟩
  have h := heads_card_le orders A hA b
  unfold padCount
  split <;> omega

/-- The first `b` points of a finite block with respect to `σ`. -/
def finiteHead (σ : Equiv.Perm ℕ) (S : Finset ℕ) (b : ℕ) : Finset ℕ :=
  S.filter (fun x => (S.filter (fun y => σ.symm y < σ.symm x)).card < b)

/-- Definition 5.5 with the target prefix displayed explicitly. -/
def CompleteHead (σ : Equiv.Perm ℕ) (S : Finset ℕ) (b : ℕ) (cut : Finset ℕ) : Prop :=
  finiteHead σ S b ⊆ cut

/-- Padding and points included for other orders do not change a block's own head. -/
theorem finiteHead_padded {A : Language} (hA : A.Infinite) (b s : ℕ) (i : Fin (k+1)) :
    finiteHead (orders i) (padded orders A b s) b = headSet (orders i) A b := by
  let σ := orders i
  let S := padded orders A b s
  let H := headSet σ A b
  have hsub : H ⊆ S := (head_subset_heads orders A b i).trans (heads_subset_padded orders A b s)
  have hcard : H.card = b := head_card σ hA b
  have hsep {x y : ℕ} (hx : x ∈ H) (hy : y ∈ S) (hyn : y ∉ H) : σ.symm x < σ.symm y := by
    exact head_before σ hA (padded_subset orders hA b s hy) hyn hx
  ext x
  change x ∈ S.filter (fun x => (S.filter (fun y => σ.symm y < σ.symm x)).card < b) ↔ x ∈ H
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hx,hn⟩
    by_contra he
    have hle : H ⊆ S.filter (fun y => σ.symm y < σ.symm x) := fun y hy =>
      Finset.mem_filter.mpr ⟨hsub hy,hsep hy hx he⟩
    have := Finset.card_le_card hle
    omega
  · intro hx
    refine ⟨hsub hx,?_⟩
    rw [← hcard]
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨x,hx,by simp⟩
    intro y hy
    obtain ⟨hy,hlt⟩ := Finset.mem_filter.mp hy
    by_contra he
    exact (not_lt_of_ge (hsep hx hy he).le) hlt

/-- The chosen partition retains all conclusions of the low-crossing theorem. -/
noncomputable def partition {A : Language} (hA : A.Infinite) {b s : ℕ} (hb : 0 < b) (hs : 0 < s) :
    Finpartition (padded orders A b s) :=
  (theorem_2_5 (Nat.succ_pos k) hs _ ⟨_,first_mem_padded orders A hb s⟩
    (padded_size_bounds orders hA hs).1 (fun i => (orders i).symm.toEmbedding)).choose

theorem partition_spec {A : Language} (hA : A.Infinite) {b s : ℕ} (hb : 0 < b) (hs : 0 < s) :
    let S := padded orders A b s
    let P := partition orders hA hb hs
    P.parts.card = S.card / s ∧ (∀ G ∈ P.parts, G.card = s) ∧
      ∀ i : Fin (k+1), ∀ n, (crossingNumber P (orders i).symm n : ℝ) ≤
        4 * ((S.card / s : ℕ) : ℝ)^(1-1/((k+1 : ℕ) : ℝ)) :=
  (theorem_2_5 (Nat.succ_pos k) hs _ ⟨_,first_mem_padded orders A hb s⟩
    (padded_size_bounds orders hA hs).1 (fun i => (orders i).symm.toEmbedding)).choose_spec

/-- Least one-based focus rank of any eligible element in any order. -/
noncomputable def leastRank (F A : Language) : ℕ :=
  let ranks := Finset.univ.image (fun i => Nat.count (· ∈ (orders i) ⁻¹' F)
    ((orders i).symm (orderedAt (orders i) A 0)) + 1)
  ranks.min' ⟨_,Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩⟩

theorem leastRank_pos (F A : Language) : 0 < leastRank orders F A := by
  unfold leastRank
  have h := Finset.min'_mem (Finset.univ.image (fun i => Nat.count (· ∈ (orders i) ⁻¹' F)
    ((orders i).symm (orderedAt (orders i) A 0)) + 1))
    ⟨_,Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩⟩
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
  exact hi ▸ Nat.succ_pos _

end GenLimit.DenseGeneration.MultiOrder
