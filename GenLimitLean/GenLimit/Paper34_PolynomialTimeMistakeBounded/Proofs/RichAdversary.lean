import GenLimit.Paper34_PolynomialTimeMistakeBounded.Proofs.Staged
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic

/-!
# Paper 34 proofs: the random-permutation adversary of Proposition 23

Source: Jimenez, Kozachinskiy, Opazo, arXiv:2606.16077v3, pp. 14–15.

The paper averages over a uniformly random permutation `π` of the `Q` pierceable
sets. Here the average is a count over `Equiv.Perm (Fin Q)` (`π` sends a
position to an index):

* RA1 (conditional uniformity as counting). If an index `f π` depends only on
  the first `i` positions of `π` and is not among them, its position is
  uniform on the remaining `Q - i` positions; so it lies in the last `p`
  positions for exactly a `p / (Q - i)` fraction of the permutations. Proof:
  composing `π` with a transposition of two positions `≥ i` keeps `f π` and
  moves its position. This step is paper-independent and lives in
  `GenLimit.Support.PermutationPositions.card_perm_late_mul`; RA3 (the sum
  over stages) is `GenLimit.Support.CountingEstimates.sum_stages_eq_harmonic_tail`.
* RA2 (the staged play). For each `π` the adversary lists
  `A_k = ⋂_{l ≥ k} B_{π l}` stage by stage up to `k = Q - p`; at the end of
  stage `i < Q - p` the output misses some unpierced `B_{f i π}`, and it is a
  mistake whenever that index survives to the last `p` positions.
-/

namespace GenLimit.PolynomialTimeMistakeBounded.Proofs

open GenLimit.Generic GenLimit.PolynomialTimeMistakeBounded GenLimit.Support.StagedHistories

universe u

variable {α : Type u}

open Classical in
/-- The chain of the adversary for `π`: the words lying in every `B j` whose index
`j` is not among the first `k` positions of `π`. -/
noncomputable def richChain [Fintype α] {Q : ℕ} (B : Fin Q → Set α) (π : Equiv.Perm (Fin Q))
    (k : ℕ) : Finset α :=
  Finset.univ.filter fun a => ∀ j : Fin Q, (∀ l : Fin Q, (l : ℕ) < k → π l ≠ j) → a ∈ B j

theorem mem_richChain_iff [Fintype α] {Q : ℕ} (B : Fin Q → Set α) (π : Equiv.Perm (Fin Q))
    (k : ℕ) (a : α) :
    a ∈ richChain B π k ↔ ∀ j : Fin Q, (∀ l : Fin Q, (l : ℕ) < k → π l ≠ j) → a ∈ B j := by
  classical
  simp [richChain]

theorem richChain_mono [Fintype α] {Q : ℕ} (B : Fin Q → Set α) (π : Equiv.Perm (Fin Q)) :
    Monotone (richChain B π) := by
  intro k k' hkk' a ha
  rw [mem_richChain_iff] at ha ⊢
  intro j hj
  exact ha j fun l hl => hj l (by omega)

theorem richChain_ssubset [Fintype α] {Q : ℕ} {B : Fin Q → Set α} (hB : Pierceable B)
    (π : Equiv.Perm (Fin Q)) {k : ℕ} (hk : k < Q) :
    richChain B π k ⊂ richChain B π (k + 1) := by
  refine ⟨richChain_mono B π (Nat.le_succ k), ?_⟩
  obtain ⟨w, hw1, hw2⟩ := hB (π ⟨k, hk⟩)
  intro hsub
  have hw : w ∈ richChain B π (k + 1) := by
    rw [mem_richChain_iff]
    intro j hj
    apply hw2
    intro h
    exact hj ⟨k, hk⟩ (by simp) h.symm
  have := hsub hw
  rw [mem_richChain_iff] at this
  exact hw1 (this _ fun l hl h => by
    have := π.injective h
    have := congrArg Fin.val this
    simp at this
    omega)

theorem richChain_congr [Fintype α] {Q : ℕ} (B : Fin Q → Set α) {π π' : Equiv.Perm (Fin Q)} {i : ℕ}
    (h : ∀ l : Fin Q, (l : ℕ) < i → π l = π' l) {k : ℕ} (hk : k ≤ i) :
    richChain B π k = richChain B π' k := by
  ext a
  rw [mem_richChain_iff, mem_richChain_iff]
  constructor
  · intro ha j hj
    exact ha j fun l hl => by rw [h l (by omega)]; exact hj l hl
  · intro ha j hj
    exact ha j fun l hl => by rw [← h l (by omega)]; exact hj l hl

theorem richChain_card_lt [Fintype α] {Q : ℕ} {B : Fin Q → Set α} (hB : Pierceable B)
    (π : Equiv.Perm (Fin Q)) {i j : ℕ} (hij : i < j) (hj : j ≤ Q) :
    (richChain B π i).card < (richChain B π j).card := by
  induction j, hij using Nat.le_induction with
  | base =>
    exact Finset.card_lt_card (richChain_ssubset hB π (by omega))
  | succ j hij ih =>
    have := ih (by omega)
    have h2 := Finset.card_lt_card (richChain_ssubset hB π (show j < Q by omega))
    omega

theorem rich_stage_play_aux [Fintype α] [Nonempty α] (F : Generic.LanguageClass α) {p Q : ℕ}
    (hQ : 0 < Q) (hpQ : p ≤ Q) {B : Fin Q → Set α} (hB : Pierceable B)
    (hF : ∀ T : Finset (Fin Q), T.card = p → (⋂ j ∈ T, B j) ∈ F) (G : Generic.Generator α) :
    ∃ f : ℕ → Equiv.Perm (Fin Q) → Fin Q,
      (∀ i (π π' : Equiv.Perm (Fin Q)), (∀ l : Fin Q, (l : ℕ) < i → π l = π' l) →
        f i π = f i π') ∧
      (∀ i, i < Q → ∀ (π : Equiv.Perm (Fin Q)) (l : Fin Q), (l : ℕ) < i → π l ≠ f i π) ∧
      ∀ π : Equiv.Perm (Fin Q), ∃ L ∈ F, ∃ x m, ListsExactly x L m ∧
        ((Finset.range (Q - p)).filter fun i => Q - p ≤ (π.symm (f i π) : ℕ)).card ≤
          mistakes G L x m := by
  classical
  haveI : Nonempty (Fin Q) := ⟨⟨0, hQ⟩⟩
  let d : α := Classical.arbitrary α
  let A : Equiv.Perm (Fin Q) → ℕ → Finset α := fun π k => richChain B π k
  let out : Equiv.Perm (Fin Q) → ℕ → α := fun π i =>
    G (stagedList (A π) i).length
      (fun j : Fin (stagedList (A π) i).length => historyThenFallback (stagedList (A π) i) d j)
  let f : ℕ → Equiv.Perm (Fin Q) → Fin Q := fun i π =>
    Classical.epsilon fun j : Fin Q => (∀ l : Fin Q, (l : ℕ) < i → π l ≠ j) ∧
      (out π i ∉ B j ∨ ∀ j' : Fin Q, (∀ l : Fin Q, (l : ℕ) < i → π l ≠ j') → out π i ∈ B j')
  have hex : ∀ i, i < Q → ∀ π : Equiv.Perm (Fin Q), ∃ j : Fin Q,
      (∀ l : Fin Q, (l : ℕ) < i → π l ≠ j) ∧
      (out π i ∉ B j ∨ ∀ j' : Fin Q, (∀ l : Fin Q, (l : ℕ) < i → π l ≠ j') → out π i ∈ B j') := by
    intro i hi π
    have hU : ∀ l : Fin Q, (l : ℕ) < i → π l ≠ π ⟨i, hi⟩ := by
      intro l hl h
      have := congrArg Fin.val (π.injective h)
      simp at this
      omega
    by_cases hall : ∀ j' : Fin Q, (∀ l : Fin Q, (l : ℕ) < i → π l ≠ j') → out π i ∈ B j'
    · exact ⟨π ⟨i, hi⟩, hU, Or.inr hall⟩
    · push_neg at hall
      obtain ⟨j', hj', hnot⟩ := hall
      exact ⟨j', hj', Or.inl hnot⟩
  have hspec : ∀ i, i < Q → ∀ π : Equiv.Perm (Fin Q),
      (∀ l : Fin Q, (l : ℕ) < i → π l ≠ f i π) ∧
      (out π i ∉ B (f i π) ∨ ∀ j' : Fin Q, (∀ l : Fin Q, (l : ℕ) < i → π l ≠ j') → out π i ∈ B j') :=
    fun i hi π => Classical.epsilon_spec (hex i hi π)
  refine ⟨f, ?_, fun i hi π l hl => (hspec i hi π).1 l hl, ?_⟩
  · intro i π π' h
    have hS : stagedList (A π) i = stagedList (A π') i :=
      stagedList_congr fun k hk => richChain_congr B h hk
    have hout : out π i = out π' i := by
      show G (stagedList (A π) i).length _ = G (stagedList (A π') i).length _
      rw [hS]
    have hU : ∀ j : Fin Q, (∀ l : Fin Q, (l : ℕ) < i → π l ≠ j) ↔
        (∀ l : Fin Q, (l : ℕ) < i → π' l ≠ j) := by
      intro j
      constructor
      · intro hj l hl; rw [← h l hl]; exact hj l hl
      · intro hj l hl; rw [h l hl]; exact hj l hl
    show Classical.epsilon _ = Classical.epsilon _
    congr 1
    funext j
    rw [hout]
    exact propext (and_congr (hU j) (or_congr Iff.rfl (forall_congr' fun j' => imp_congr (hU j') Iff.rfl)))
  · intro π
    have hmono : Monotone (A π) := richChain_mono B π
    obtain ⟨hnodup, hmemS⟩ := stagedList_nodup_mem hmono (Q - p)
    set S := stagedList (A π) (Q - p) with hSdef
    let x : Generic.Stream α := historyThenFallback S d
    let T : Finset (Fin Q) := Finset.univ.filter fun j => ∀ l : Fin Q, (l : ℕ) < Q - p → π l ≠ j
    have hTeq : T = (Finset.univ.filter fun l : Fin Q => Q - p ≤ (l : ℕ)).image π := by
      ext j
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hj
        refine ⟨π.symm j, ?_, by simp⟩
        by_contra hlt
        exact hj (π.symm j) (by omega) (by simp)
      · rintro ⟨l, hl, rfl⟩ l' hl' h
        have := congrArg Fin.val (π.injective h)
        omega
    have hTcard : T.card = p := by
      rw [hTeq, Finset.card_image_of_injective _ π.injective]
      have hc : (Finset.univ.filter fun l : Fin Q => Q - p ≤ (l : ℕ)).card = (Finset.Ico (Q - p) Q).card := by
        apply Finset.card_bij (fun (q : Fin Q) _ => (q : ℕ))
        · intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
          simp [hq, q.2]
        · intro a _ b _ h; exact Fin.ext h
        · intro k hk
          simp only [Finset.mem_Ico] at hk
          exact ⟨⟨k, hk.2⟩, by simp; omega, rfl⟩
      rw [hc, Nat.card_Ico]
      omega
    have hLeq : (↑(A π (Q - p)) : Set α) = ⋂ j ∈ T, B j := by
      ext a
      simp only [Finset.mem_coe, Set.mem_iInter]
      change a ∈ richChain B π (Q - p) ↔ _
      rw [mem_richChain_iff]
      simp [T]
    have hLF : (↑(A π (Q - p)) : Set α) ∈ F := by rw [hLeq]; exact hF T hTcard
    have hlist : ListsExactly x (↑(A π (Q - p))) S.length := by
      have := historyThenFallback_listsExactly hnodup d
      have heq : {a | a ∈ S} = (↑(A π (Q - p)) : Set α) := by
        ext a; simp only [Set.mem_setOf_eq, Finset.mem_coe]; exact hmemS a
      rw [heq] at this; exact this
    refine ⟨_, hLF, x, S.length, hlist, ?_⟩
    let r : ℕ → ℕ := fun i => (stagedList (A π) i).length
    have hr : ∀ i, r i = (A π i).card := fun i => length_stagedList hmono i
    have hrlt : ∀ i j, i < j → j ≤ Q → r i < r j := fun i j hij hj => by
      rw [hr, hr]; exact richChain_card_lt hB π hij hj
    have hbad : ∀ i, i < Q - p → Q - p ≤ (π.symm (f i π) : ℕ) →
        ¬ Generic.CorrectAt G (↑(A π (Q - p)) : Set α) x (r i) := by
      intro i hi hq ⟨hc1, hc2⟩
      have hprefix : stagedList (A π) i <+: S := stagedList_prefix (A π) (show i ≤ Q - p by omega)
      have hsample : sample x (r i) = A π i := by
        have := sample_historyThenFallback_prefix hprefix d
        show sample (historyThenFallback S d) (stagedList (A π) i).length = A π i
        rw [this]
        ext a
        rw [List.mem_toFinset]
        exact (stagedList_nodup_mem hmono i).2 a
      have hout : output G x (r i) = out π i := by
        show G (stagedList (A π) i).length (fun j : Fin (stagedList (A π) i).length => historyThenFallback S d j) =
          G (stagedList (A π) i).length
            (fun j : Fin (stagedList (A π) i).length => historyThenFallback (stagedList (A π) i) d j)
        congr 1
        funext j
        exact historyThenFallback_prefix_eq hprefix (List.prefix_refl _) d d j j.2
      rw [hout] at hc1 hc2
      rw [hsample] at hc2
      rcases (hspec i (by omega) π).2 with ha | hb
      · apply ha
        have h1 : out π i ∈ richChain B π (Q - p) := hc1
        rw [mem_richChain_iff] at h1
        refine h1 _ (fun l hl h => ?_)
        have : l = π.symm (f i π) := by rw [← h]; simp
        have := congrArg Fin.val this
        omega
      · exact hc2 ((mem_richChain_iff B π i _).2 hb)
    have hinj : Set.InjOn r ↑((Finset.range (Q - p)).filter fun i => Q - p ≤ (π.symm (f i π) : ℕ)) := by
      intro i hi j hj hij
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hi hj
      rcases lt_trichotomy i j with h | h | h
      · have := hrlt i j h (by omega); omega
      · exact h
      · have := hrlt j i h (by omega); omega
    calc ((Finset.range (Q - p)).filter fun i => Q - p ≤ (π.symm (f i π) : ℕ)).card
        = (((Finset.range (Q - p)).filter fun i => Q - p ≤ (π.symm (f i π) : ℕ)).image r).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((((Finset.range (Q - p)).filter fun i => Q - p ≤ (π.symm (f i π) : ℕ)).image r).filter
            fun t => ¬ Generic.CorrectAt G (↑(A π (Q - p)) : Set α) x t).card := by
          apply Finset.card_le_card
          intro t ht
          refine Finset.mem_filter.2 ⟨ht, ?_⟩
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ht
          simp only [Finset.mem_filter, Finset.mem_range] at hi
          exact hbad i hi.1 hi.2
      _ ≤ mistakes G (↑(A π (Q - p)) : Set α) x S.length := by
          apply card_filter_le_mistakes
          intro t ht
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ht
          simp only [Finset.mem_filter, Finset.mem_range] at hi
          exact hrlt i (Q - p) hi.1 (by omega)

/-- RA2. The staged adversary for one permutation. Against a fixed generator, the
index functions `f i` depend only on the first `i` positions and avoid them,
and for every `π` some language of `F` (the intersection of the sets at the
last `p` positions) has a listing on which every stage `i < Q - p` whose index
lies in the last `p` positions is a mistake. `0 < Q` is needed for `f` to exist
(`Fin 0` is empty); the case `Q = 0` of Proposition 23 is trivial. -/
theorem rich_stage_play [Fintype α] [Nonempty α] (F : Generic.LanguageClass α) {p Q : ℕ}
    (hQ : 0 < Q) (hpQ : p ≤ Q) {B : Fin Q → Set α} (hB : Pierceable B)
    (hF : ∀ T : Finset (Fin Q), T.card = p → (⋂ j ∈ T, B j) ∈ F) (G : Generic.Generator α) :
    ∃ f : ℕ → Equiv.Perm (Fin Q) → Fin Q,
      (∀ i (π π' : Equiv.Perm (Fin Q)), (∀ l : Fin Q, (l : ℕ) < i → π l = π' l) →
        f i π = f i π') ∧
      (∀ i, i < Q → ∀ (π : Equiv.Perm (Fin Q)) (l : Fin Q), (l : ℕ) < i → π l ≠ f i π) ∧
      ∀ π : Equiv.Perm (Fin Q), ∃ L ∈ F, ∃ x m, ListsExactly x L m ∧
        ((Finset.range (Q - p)).filter fun i => Q - p ≤ (π.symm (f i π) : ℕ)).card ≤
          mistakes G L x m := by
  exact rich_stage_play_aux F hQ hpQ hB hF G

end GenLimit.PolynomialTimeMistakeBounded.Proofs
