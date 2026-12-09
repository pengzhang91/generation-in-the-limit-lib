import GenLimit.Paper48_BeyondAdversarialGeneration.Examples
import GenLimit.Support.FreeSets

/-!
# Beyond adversarial generation: Theorem 3.2 (the diagonal language)

For a fixed generator `G`, the elements `h₀, h₁, …` of the target are chosen
one at a time from shrinking infinite reservoirs. At stage `j`, Lemma 3.3
(`Support.exists_infinite_closedOff`) is applied to all templates of length at
most `2 (j + 1)` whose fixed entries are among `h₀, …, h_{j-1}`; the next
element `h_j` is any point of the resulting set `S_j`, and the next reservoir
is `S_j ∖ {h_j}`. Templates of arity `0` are allowed by the Support lemma, so
the paper's finite set `E_j` is not needed. A counting argument (equation
(4) of the paper) then shows that no enumeration of `{h₀, h₁, …}` makes `G`
correct without repetition from some time on.
-/

namespace GenLimit.BeyondAdversarialGeneration.Proofs

open GenLimit.BeyondAdversarialGeneration

/-- DG1: one stage of the construction. For a finite set `P` of fixed strings,
an infinite reservoir `R` and a length bound `n`, there is an infinite `S ⊆ R`
such that `G` on any injective input of length at most `n` from `P ∪ S` never
returns a point of `S` outside the input. -/
theorem diagonal_step (G : Generic.Generator ℕ) (n : ℕ) (P : Finset ℕ) {R : Set ℕ}
    (hR : R.Infinite) :
    ∃ S ⊆ R, S.Infinite ∧ ∀ σ : List ℕ, σ.Nodup → (∀ y ∈ σ, y ∈ P ∨ y ∈ S) →
      σ.length ≤ n → G σ.length σ.get ∉ S \ {y | y ∈ σ} := by
  classical
  let ι := Σ m : Fin (n + 1), (Fin m → Option P)
  let r : ι → ℕ := fun τ => τ.1
  let g : (τ : ι) → (Fin (r τ) → ℕ) → ℕ := fun τ y =>
    G τ.1 fun a => (τ.2 a).elim (y a) fun v => (v : ℕ)
  obtain ⟨S, hSR, hS, hSg⟩ := Support.exists_infinite_closedOff r g hR
  refine ⟨S, hSR, hS, fun σ hσ hσPS hσn hmem => ?_⟩
  obtain ⟨hzS, hzσ⟩ := hmem
  have hzσ' : G σ.length σ.get ∉ σ := hzσ
  have hS' : (S \ (↑σ.toFinset ∪ {G σ.length σ.get})).Infinite := hS.diff (Set.toFinite _)
  let f := hS'.natEmbedding _
  have hf : ∀ a : ℕ, (f a : ℕ) ∈ S ∧ (f a : ℕ) ∉ σ ∧ (f a : ℕ) ≠ G σ.length σ.get := by
    intro a
    obtain ⟨h1, h2⟩ := (f a).2
    simp only [Set.mem_union, Finset.mem_coe, List.mem_toFinset, Set.mem_singleton_iff,
      not_or] at h2
    exact ⟨h1, h2.1, h2.2⟩
  let τ : ι := ⟨⟨σ.length, Nat.lt_succ_of_le hσn⟩, fun a =>
    if h : σ.get a ∈ S then none
    else some ⟨σ.get a, (hσPS _ (List.get_mem σ a)).resolve_right h⟩⟩
  let y : Fin σ.length → ℕ := fun a => if σ.get a ∈ S then σ.get a else (f a : ℕ)
  have hyinj : Function.Injective y := by
    intro a b hab
    simp only [y] at hab
    split_ifs at hab with ha hb hb
    · exact (hσ.get_inj_iff).mp hab
    · exact absurd (hab ▸ List.get_mem σ a) (hf b).2.1
    · exact absurd (hab.symm ▸ List.get_mem σ b) (hf a).2.1
    · exact Fin.ext (f.injective (Subtype.ext hab))
  have hyS : ∀ a, y a ∈ S := by
    intro a
    simp only [y]
    split_ifs with ha
    · exact ha
    · exact (hf a).1
  have hgy : g τ y = G σ.length σ.get := by
    show G σ.length (fun a => (τ.2 a).elim (y a) fun v => (v : ℕ)) = G σ.length σ.get
    congr 1
    funext a
    by_cases ha : σ.get a ∈ S
    · simp only [τ, y, dif_pos ha, if_pos ha, Option.elim]
    · simp only [τ, y, dif_neg ha, if_neg ha, Option.elim]
  have key := hSg τ y hyinj hyS
  rw [hgy] at key
  apply key
  refine ⟨hzS, ?_⟩
  rintro ⟨a, ha⟩
  simp only [y] at ha
  split_ifs at ha with h
  · exact hzσ' (ha ▸ List.get_mem σ a)
  · exact (hf a).2.2 ha

/-- DG2: the diagonal property (1) of Theorem 3.2 (statement of
`Results.theorem_3_2_diagonal`). -/
theorem theorem_3_2_diagonal_proof (G : Generic.Generator ℕ) :
    ∃ h : ℕ → ℕ, Function.Injective h ∧
      ∀ j (σ : List ℕ), σ.Nodup → (∀ y ∈ σ, y ∈ Set.range h ∧ y ≠ h j) →
        1 ≤ σ.length → σ.length ≤ 2 * (j + 1) → G σ.length σ.get ≠ h j := by
  classical
  have step : ∀ (P : Finset ℕ) (n : ℕ) (R : {R : Set ℕ // R.Infinite}),
      ∃ S : {S : Set ℕ // S.Infinite}, S.1 ⊆ R.1 ∧ ∀ σ : List ℕ, σ.Nodup →
        (∀ y ∈ σ, y ∈ P ∨ y ∈ S.1) → σ.length ≤ n →
          G σ.length σ.get ∉ S.1 \ {y | y ∈ σ} := by
    intro P n R
    obtain ⟨S, hSR, hS, hSG⟩ := diagonal_step G n P R.2
    exact ⟨⟨S, hS⟩, hSR, hSG⟩
  choose Sf hSfR hSf using step
  let st : ℕ → Finset ℕ × {R : Set ℕ // R.Infinite} := fun j =>
    Nat.rec (motive := fun _ => Finset ℕ × {R : Set ℕ // R.Infinite})
      (∅, ⟨Set.univ, Set.infinite_univ⟩)
      (fun j p => (insert (sInf (Sf p.1 (2 * (j + 1)) p.2).1) p.1,
        ⟨(Sf p.1 (2 * (j + 1)) p.2).1 \ {sInf (Sf p.1 (2 * (j + 1)) p.2).1},
          (Sf p.1 (2 * (j + 1)) p.2).2.diff (Set.finite_singleton _)⟩)) j
  let S : ℕ → Set ℕ := fun j => (Sf (st j).1 (2 * (j + 1)) (st j).2).1
  let h : ℕ → ℕ := fun j => sInf (S j)
  have hS_inf : ∀ j, (S j).Infinite := fun j => (Sf (st j).1 (2 * (j + 1)) (st j).2).2
  have hmem : ∀ j, h j ∈ S j := fun j => Nat.sInf_mem (hS_inf j).nonempty
  have hst_succ : ∀ j, st (j + 1) =
      (insert (h j) (st j).1, ⟨S j \ {h j}, (hS_inf j).diff (Set.finite_singleton _)⟩) :=
    fun j => rfl
  have hSR : ∀ j, S j ⊆ (st j).2.1 := fun j => hSfR _ _ _
  have hanti : Antitone (fun j => (st j).2.1) := by
    apply antitone_nat_of_succ_le
    intro j
    show (st (j + 1)).2.1 ⊆ (st j).2.1
    rw [hst_succ]
    exact Set.diff_subset.trans (hSR j)
  have hlater : ∀ i j, j < i → h i ∈ S j \ {h j} := by
    intro i j hji
    have h1 : h i ∈ (st (j + 1)).2.1 := hanti (Nat.succ_le_of_lt hji) (hSR i (hmem i))
    rw [hst_succ] at h1
    exact h1
  have hP : ∀ j, (st j).1 = (Finset.range j).image h := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [hst_succ, ih, Finset.range_add_one, Finset.image_insert]
  have hinj : Function.Injective h := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (hlater b a hlt).2 hab.symm
    · exact (hlater a b hlt).2 hab
  refine ⟨h, hinj, fun j σ hσ hσK _ hlen2 hG => ?_⟩
  have hkey := hSf (st j).1 (2 * (j + 1)) (st j).2 σ hσ ?_ hlen2
  · apply hkey
    refine ⟨by rw [hG]; exact hmem j, ?_⟩
    intro hjσ
    rw [Set.mem_setOf_eq, hG] at hjσ
    exact (hσK _ hjσ).2 rfl
  · intro y hy
    obtain ⟨⟨i, rfl⟩, hne⟩ := hσK y hy
    rcases lt_trichotomy i j with hij | rfl | hij
    · left
      rw [hP]
      exact Finset.mem_image_of_mem h (Finset.mem_range.mpr hij)
    · exact absurd rfl hne
    · right
      exact (hlater i j hij).1

/-- DG3: Theorem 3.2's witness (statement of `Results.theorem_3_2_witness`). -/
theorem theorem_3_2_witness_proof : ¬ ActivelyGeneratable .NR allInfinite := by
  rintro ⟨G, hG⟩
  obtain ⟨h, hinj, hdiag⟩ := theorem_3_2_diagonal_proof G
  obtain ⟨x, hx, T, hT⟩ := hG _ (Set.infinite_range_of_injective hinj : Set.range h ∈ allInfinite)
  have hcast : ∀ (t n : ℕ) (g : Fin n → ℕ), n = t → (∀ i : Fin n, g i = x i) →
      G n g = G t (fun i => x i) := by
    intro t n g hn hg
    subst hn
    congr 1
    funext i
    exact hg i
  have hbound : ∀ t, T ≤ t → 1 ≤ t → ∃ j, Generic.output G x t = h j ∧ 2 * (j + 1) < t := by
    intro t hTt ht1
    obtain ⟨⟨hmemK, hnew⟩, -⟩ := hT t hTt
    obtain ⟨j, hj⟩ := hmemK
    refine ⟨j, hj.symm, ?_⟩
    by_contra hle
    push_neg at hle
    apply hdiag j (List.ofFn fun i : Fin t => x i)
    · rw [List.nodup_ofFn]
      intro a b hab
      exact Fin.ext (hx.1 hab)
    · intro y hy
      rw [List.mem_ofFn] at hy
      obtain ⟨i, rfl⟩ := hy
      refine ⟨?_, ?_⟩
      · rw [← hx.2]
        exact Set.mem_range_self (i : ℕ)
      · rw [hj]
        intro hxi
        exact hnew (Generic.mem_sample_iff.mpr ⟨i, i.2, hxi⟩)
    · simpa using ht1
    · simpa using hle
    · rw [hcast t _ _ (by simp) (fun i => by simp)]
      exact hj.symm
  choose! j hj hjt using hbound
  set N := max T 1 with hN
  have hmaps : Set.MapsTo j ↑(Finset.Ico N (2 * N + 1)) ↑(Finset.range N) := by
    intro t ht
    simp only [Finset.coe_Ico, Set.mem_Ico, Finset.coe_range, Set.mem_Iio] at ht ⊢
    have := hjt t (le_trans (le_max_left _ _) ht.1) (le_trans (le_max_right _ _) ht.1)
    omega
  have hinjOn : Set.InjOn j ↑(Finset.Ico N (2 * N + 1)) := by
    intro a ha b hb hab
    simp only [Finset.coe_Ico, Set.mem_Ico] at ha hb
    have hTa : T ≤ a := le_trans (le_max_left _ _) ha.1
    have hTb : T ≤ b := le_trans (le_max_left _ _) hb.1
    have h1a : 1 ≤ a := le_trans (le_max_right _ _) ha.1
    have h1b : 1 ≤ b := le_trans (le_max_right _ _) hb.1
    have hout : Generic.output G x a = Generic.output G x b := by
      rw [hj a hTa h1a, hj b hTb h1b, hab]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (hT b hTb).2 a (by omega) hlt hout
    · exact (hT a hTa).2 b (by omega) hlt hout.symm
  have := Finset.card_le_card_of_injOn j hmaps hinjOn
  simp only [Nat.card_Ico, Finset.card_range] at this
  omega

end GenLimit.BeyondAdversarialGeneration.Proofs
