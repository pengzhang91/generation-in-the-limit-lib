import GenLimit.Paper44_StableCertifiableGeneration.Proofs.Teaching

/-!
# Proposition C.1: the odd-tail collection

`L_{i,j} = {2k − 1 : 1 ≤ k < i} ∪ {2, 4, …, 2j} ∪ {2k − 1 : k ≥ j}` for
`1 ≤ i < j`. The singleton `{2j}` is a stable non-clashing witness, so
`SNC⁺ ≤ 1`; the common intersection of the collection is finite, so
`SNC⁺ ≥ 1`; and no finite set has an infinite common core, so `CGTD = ∞`.
-/

namespace GenLimit.StableCertifiableGeneration

open Examples

theorem oddTailLanguage_mem_iff {i j m : ℕ} (hj : 1 ≤ j) :
    m ∈ oddTailLanguage i j ↔
      (m % 2 = 1 ∧ 1 ≤ (m + 1) / 2 ∧ (m + 1) / 2 < i) ∨
      (m % 2 = 0 ∧ 1 ≤ m / 2 ∧ m / 2 ≤ j) ∨
      (m % 2 = 1 ∧ j ≤ (m + 1) / 2) := by
  constructor
  · rintro ((⟨k, h1, h2, rfl⟩ | ⟨k, h1, h2, rfl⟩) | ⟨k, h1, rfl⟩)
    · left; omega
    · right; left; omega
    · right; right; omega
  · rintro (h | h | h)
    · exact Or.inl (Or.inl ⟨(m + 1) / 2, by omega, by omega, by omega⟩)
    · exact Or.inl (Or.inr ⟨m / 2, by omega, by omega, by omega⟩)
    · exact Or.inr ⟨(m + 1) / 2, by omega, by omega⟩

theorem oddTailClass_countable : oddTailClass.Countable := by
  refine (Set.countable_range (fun p : ℕ × ℕ => oddTailLanguage p.1 p.2)).mono ?_
  rintro L ⟨i, j, -, -, rfl⟩
  exact ⟨(i, j), rfl⟩

theorem oddTailClass_uus : Generic.UUS oddTailClass := by
  rintro L ⟨i, j, hi, hij, rfl⟩
  refine Set.infinite_of_forall_exists_gt (fun a => ?_)
  refine ⟨2 * (a + j) + 1, ?_, by omega⟩
  rw [oddTailLanguage_mem_iff (by omega)]
  omega

/-- The largest even element of `L_{i,j}` is `2j`, so `j` is determined by the
language. -/
theorem oddTailLanguage_index_eq {i j i' j' : ℕ} (hij : 1 ≤ i ∧ i < j)
    (hij' : 1 ≤ i' ∧ i' < j') (h : oddTailLanguage i j = oddTailLanguage i' j') : j = j' := by
  have h1 : 2 * j ∈ oddTailLanguage i j := by
    rw [oddTailLanguage_mem_iff (by omega)]; omega
  have h2 : 2 * j' ∈ oddTailLanguage i' j' := by
    rw [oddTailLanguage_mem_iff (by omega)]; omega
  rw [h] at h1
  rw [← h] at h2
  rw [oddTailLanguage_mem_iff (by omega)] at h1 h2
  omega

open Classical in
/-- The index `j` of a language of the form `L_{i,j}`. -/
noncomputable def oddTailIndex (L : Set ℕ) : ℕ :=
  if h : ∃ j i : ℕ, 1 ≤ i ∧ i < j ∧ L = oddTailLanguage i j then Classical.choose h else 0

theorem oddTailIndex_eq {i j : ℕ} (hij : 1 ≤ i ∧ i < j) : oddTailIndex (oddTailLanguage i j) = j := by
  have h : ∃ j' i' : ℕ, 1 ≤ i' ∧ i' < j' ∧ oddTailLanguage i j = oddTailLanguage i' j' :=
    ⟨j, i, hij.1, hij.2, rfl⟩
  unfold oddTailIndex
  rw [dif_pos h]
  obtain ⟨i', h1, h2, h3⟩ := Classical.choose_spec h
  exact (oddTailLanguage_index_eq hij ⟨h1, h2⟩ h3).symm

theorem oddTailClass_sncPlus_le_one : SNCPlus oddTailClass ≤ 1 := by
  have := (SNCPlus_le_iff oddTailClass 1).2 ⟨fun L => {2 * oddTailIndex L}, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact_mod_cast this
  · rintro L ⟨i, j, hi, hij, rfl⟩
    beta_reduce
    rw [oddTailIndex_eq ⟨hi, hij⟩]
    intro x hx
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx
    subst hx
    rw [oddTailLanguage_mem_iff (by omega)]; omega
  · rintro L ⟨i, j, hi, hij, rfl⟩
    refine Set.infinite_of_forall_exists_gt (fun a => ?_)
    refine ⟨2 * (a + j) + 1, ?_, by omega⟩
    intro L' ⟨⟨i', j', hi', hij', hL'⟩, hT⟩
    subst hL'
    beta_reduce at hT
    rw [oddTailIndex_eq ⟨hi, hij⟩, oddTailIndex_eq ⟨hi', hij'⟩] at hT
    simp only [Finset.singleton_inj] at hT
    rw [oddTailLanguage_mem_iff (by omega)]; omega
  · rintro L ⟨i, j, hi, hij, rfl⟩ L' ⟨i', j', hi', hij', rfl⟩ h1 h2
    beta_reduce at h1 h2 ⊢
    simp only [oddTailIndex_eq ⟨hi, hij⟩, oddTailIndex_eq ⟨hi', hij'⟩] at h1 h2 ⊢
    simp only [Finset.coe_singleton, Set.singleton_subset_iff] at h1 h2
    rw [oddTailLanguage_mem_iff (by omega)] at h1 h2
    have : j = j' := by omega
    rw [this]
  · intro L _
    simp

theorem oddTailClass_core_finite : (Generic.subclassCore oddTailClass).Finite := by
  refine (Set.finite_Iic 5).subset ?_
  intro x hx
  have h1 := hx (oddTailLanguage 1 2) ⟨1, 2, le_rfl, by omega, rfl⟩
  have h2 := hx (oddTailLanguage 1 (x + 2)) ⟨1, x + 2, le_rfl, by omega, rfl⟩
  rw [oddTailLanguage_mem_iff (by omega)] at h1 h2
  show x ≤ 5
  omega

theorem oddTailClass_one_le_sncPlus : 1 ≤ SNCPlus oddTailClass := by
  by_contra hlt
  push_neg at hlt
  have h0 : SNCPlus oddTailClass ≤ ((0 : ℕ) : ℕ∞) := by
    have := ENat.lt_one_iff_eq_zero.1 hlt
    simp [this]
  obtain ⟨T, hT, hc⟩ := (SNCPlus_le_iff oddTailClass 0).1 h0
  have hT0 : ∀ L ∈ oddTailClass, T L = ∅ := fun L hL => by
    have := hc L hL
    exact Finset.card_eq_zero.1 (Nat.le_zero.1 this)
  have hL : oddTailLanguage 1 2 ∈ oddTailClass := ⟨1, 2, le_rfl, by omega, rfl⟩
  have h := hT.2.1 _ hL
  have heq : {L' | L' ∈ oddTailClass ∧ T L' = T (oddTailLanguage 1 2)} = oddTailClass := by
    ext L'
    constructor
    · exact fun h => h.1
    · intro h'
      exact ⟨h', by rw [hT0 _ h', hT0 _ hL]⟩
  rw [heq] at h
  exact h oddTailClass_core_finite

theorem oddTailClass_cgtd_eq_top : CGTD oddTailClass = ⊤ := by
  refine cgtd_eq_top_of_no_witness (K := oddTailLanguage 1 2) ⟨1, 2, le_rfl, by omega, rfl⟩ ?_
  intro T hT
  set m : ℕ := T.sup id + 1 with hm
  have hTm : ∀ t ∈ T, t < m := fun t ht => by
    have : t ≤ T.sup id := Finset.le_sup (f := id) ht
    omega
  refine (Set.finite_Iic (2 * m + 3)).subset ?_
  intro x hx
  have hmem : ∀ j, m < j → x ∈ oddTailLanguage m j := by
    intro j hj
    refine hx _ ⟨⟨m, j, by omega, hj, rfl⟩, ?_⟩
    intro t ht
    have h1 := hT ht
    have h2 := hTm t ht
    rw [oddTailLanguage_mem_iff (by omega)] at h1 ⊢
    omega
  have h1 := hmem (m + 1) (by omega)
  have h2 := hmem (x + m + 1) (by omega)
  rw [oddTailLanguage_mem_iff (by omega)] at h1 h2
  show x ≤ 2 * m + 3
  omega

end GenLimit.StableCertifiableGeneration
