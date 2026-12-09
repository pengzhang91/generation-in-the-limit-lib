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
  moves its position.
* RA2 (the staged play). For each `π` the adversary lists
  `A_k = ⋂_{l ≥ k} B_{π l}` stage by stage up to `k = Q - p`; at the end of
  stage `i < Q - p` the output misses some unpierced `B_{f i π}`, and it is a
  mistake whenever that index survives to the last `p` positions.
-/

namespace GenLimit.PolynomialTimeMistakeBounded.Proofs

open GenLimit.Generic GenLimit.PolynomialTimeMistakeBounded

universe u

variable {α : Type u}

/-- RA1. Counting form of the paper's conditional-uniformity step. -/
theorem card_perm_late_mul {Q i p : ℕ} (hip : i + p ≤ Q) (f : Equiv.Perm (Fin Q) → Fin Q)
    (hdep : ∀ π π' : Equiv.Perm (Fin Q), (∀ l : Fin Q, (l : ℕ) < i → π l = π' l) → f π = f π')
    (hfree : ∀ (π : Equiv.Perm (Fin Q)) (l : Fin Q), (l : ℕ) < i → π l ≠ f π) :
    (Q - i) * (Finset.univ.filter fun π : Equiv.Perm (Fin Q) => Q - p ≤ (π.symm (f π) : ℕ)).card =
      p * Q.factorial := by
  classical
  have hcardge : ∀ a : ℕ, (Finset.univ.filter fun q : Fin Q => a ≤ (q : ℕ)).card = Q - a := by
    intro a
    rw [← Nat.card_Ico a Q]
    apply Finset.card_bij (fun (q : Fin Q) _ => (q : ℕ))
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      simp [hq, q.2]
    · intro a _ b _ h; exact Fin.ext h
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      exact ⟨⟨k, hk.2⟩, by simp [hk.1], rfl⟩
  let c : Fin Q → ℕ := fun q => (Finset.univ.filter fun π : Equiv.Perm (Fin Q) => π.symm (f π) = q).card
  have hzero : ∀ q : Fin Q, (q : ℕ) < i → c q = 0 := by
    intro q hq
    simp only [c, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies]
    intro π hπ
    apply hfree π q hq
    rw [← hπ]; simp
  have hfib : ∀ q q' : Fin Q, i ≤ (q : ℕ) → i ≤ (q' : ℕ) → c q = c q' := by
    intro q q' hq hq'
    apply Finset.card_nbij' (fun π => π * Equiv.swap q q') (fun π => π * Equiv.swap q q')
    · intro π hπ
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hπ ⊢
      have hf : f (π * Equiv.swap q q') = f π := by
        apply hdep
        intro l hl
        have h1 : l ≠ q := fun h => by rw [h] at hl; omega
        have h2 : l ≠ q' := fun h => by rw [h] at hl; omega
        simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
      rw [hf]
      simp [Equiv.Perm.mul_def, Equiv.symm_trans_apply, hπ]
    · intro π hπ
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hπ ⊢
      have hf : f (π * Equiv.swap q q') = f π := by
        apply hdep
        intro l hl
        have h1 : l ≠ q := fun h => by rw [h] at hl; omega
        have h2 : l ≠ q' := fun h => by rw [h] at hl; omega
        simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
      rw [hf]
      simp [Equiv.Perm.mul_def, Equiv.symm_trans_apply, hπ]
    · intro π _; simp [mul_assoc]
    · intro π _; simp [mul_assoc]
  have htot : Q.factorial = ∑ q : Fin Q, c q := by
    have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Equiv.Perm (Fin Q))))
      (t := (Finset.univ : Finset (Fin Q))) (f := fun π => π.symm (f π))
      (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at this
    exact this
  have hN : (Finset.univ.filter fun π : Equiv.Perm (Fin Q) => Q - p ≤ (π.symm (f π) : ℕ)).card =
      ∑ q ∈ Finset.univ.filter (fun q : Fin Q => Q - p ≤ (q : ℕ)), c q := by
    obtain ⟨N, hNdef⟩ : ∃ N : Finset (Equiv.Perm (Fin Q)), N = Finset.univ.filter fun π : Equiv.Perm (Fin Q) => Q - p ≤ (π.symm (f π) : ℕ) := ⟨_, rfl⟩
    obtain ⟨T, hTdef⟩ : ∃ T : Finset (Fin Q), T = Finset.univ.filter (fun q : Fin Q => Q - p ≤ (q : ℕ)) := ⟨_, rfl⟩
    have hH : ∀ π ∈ N, (fun π : Equiv.Perm (Fin Q) => π.symm (f π)) π ∈ T := by
      intro π hπ
      rw [hNdef, Finset.mem_filter] at hπ
      rw [hTdef, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hπ.2⟩
    have := Finset.card_eq_sum_card_fiberwise hH
    rw [← hNdef, ← hTdef]
    rw [this]
    apply Finset.sum_congr rfl
    intro q hq
    have hq' : Q - p ≤ (q : ℕ) := by
      rw [hTdef, Finset.mem_filter] at hq; exact hq.2
    show _ = (Finset.univ.filter fun π : Equiv.Perm (Fin Q) => π.symm (f π) = q).card
    congr 1
    ext π
    rw [hNdef]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact ⟨by rw [h]; exact hq', h⟩
  rcases Nat.lt_or_ge i Q with hiQ | hiQ
  · set c0 := c ⟨i, hiQ⟩ with hc0
    have hc : ∀ q : Fin Q, c q = if i ≤ (q : ℕ) then c0 else 0 := by
      intro q
      split_ifs with h
      · exact hfib q ⟨i, hiQ⟩ h le_rfl
      · exact hzero q (by omega)
    have h1 : Q.factorial = (Q - i) * c0 := by
      rw [htot]
      simp only [hc]
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, hcardge]
    have h2 : (Finset.univ.filter fun π : Equiv.Perm (Fin Q) => Q - p ≤ (π.symm (f π) : ℕ)).card =
        p * c0 := by
      rw [hN]
      have : ∀ q ∈ Finset.univ.filter (fun q : Fin Q => Q - p ≤ (q : ℕ)), c q = c0 := by
        intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        rw [hc q, if_pos (by omega)]
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, hcardge]
      congr 1
      omega
    rw [h2, h1]
    ring
  · have hp : p = 0 := by omega
    subst hp
    have : (Finset.univ.filter fun π : Equiv.Perm (Fin Q) => Q - 0 ≤ (π.symm (f π) : ℕ)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro π _
      have := (π.symm (f π)).2
      omega
    rw [this]
    simp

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
      (fun j : Fin (stagedList (A π) i).length => listStream (stagedList (A π) i) d j)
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
    let x : Generic.Stream α := listStream S d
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
      have := listStream_listsExactly hnodup d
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
        have := sample_listStream_prefix hprefix d
        show sample (listStream S d) (stagedList (A π) i).length = A π i
        rw [this]
        ext a
        rw [List.mem_toFinset]
        exact (stagedList_nodup_mem hmono i).2 a
      have hout : output G x (r i) = out π i := by
        show G (stagedList (A π) i).length (fun j : Fin (stagedList (A π) i).length => listStream S d j) =
          G (stagedList (A π) i).length
            (fun j : Fin (stagedList (A π) i).length => listStream (stagedList (A π) i) d j)
        congr 1
        funext j
        exact listStream_prefix_eq hprefix (List.prefix_refl _) d d j j.2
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

/-- RA3. The paper's sum `p/Q + p/(Q-1) + ⋯ + p/(p+1)` as a sum over stages. -/
theorem sum_stages_eq_harmonic_tail {p Q : ℕ} (hpQ : p ≤ Q) :
    ∑ i ∈ Finset.range (Q - p), (1 : ℝ) / ((Q - i : ℕ) : ℝ) = ∑ j ∈ Finset.Ioc p Q, (1 : ℝ) / j := by
  apply Finset.sum_nbij' (fun i => Q - i) (fun j => Q - j)
  · intro i hi
    simp only [Finset.mem_range] at hi
    simp only [Finset.mem_Ioc]
    omega
  · intro j hj
    simp only [Finset.mem_Ioc] at hj
    simp only [Finset.mem_range]
    omega
  · intro i hi
    simp only [Finset.mem_range] at hi
    omega
  · intro j hj
    simp only [Finset.mem_Ioc] at hj
    omega
  · intro i _
    rfl

end GenLimit.PolynomialTimeMistakeBounded.Proofs
