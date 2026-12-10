import Mathlib.Combinatorics.Hall.Finite

/-!
# Chains and word-indexed families of sets

Order facts about families of sets:

* a strict chain `c 0 ⊃ c 1 ⊃ ⋯` is antitone on its range
  (`strictChain_anti`), and a strictly decreasing natural measure along a
  chain of length `d` drops by at least `j` in `j` steps (`chain_measure_le`);
* a family `L` indexed by words that is nested along one-letter extensions is
  nested along all extensions (`ext_nest`), and if moreover the two children
  of every word meet in a finite set, the labels of two distinct words of
  equal length meet in a finite set (`diverge_finite`);
* finitely many infinite sets have distinct representatives
  (`exists_injective_mem`, from Hall's theorem).

Paper-independent; first used for P45 (Di Wang and Peng Ye).
-/

namespace GenLimit.Support.SetFamilies

universe u

variable {X : Type u}

/-- A strict chain is antitone on its range. -/
theorem strictChain_anti {c : ℕ → Set X} {d : ℕ} (hcs : ∀ i, i + 1 < d → c (i + 1) ⊂ c i)
    {i j : ℕ} (hij : i ≤ j) (hj : j < d) : c j ⊆ c i := by
  induction j, hij using Nat.le_induction with
  | base => exact subset_rfl
  | succ j hij ih => exact (hcs j hj).subset.trans (ih (by omega))

/-- A strictly decreasing natural measure along a chain of length `d`. -/
theorem chain_measure_le {c : ℕ → Set X} {d : ℕ} (f : Set X → ℕ)
    (hf : ∀ i, i + 1 < d → f (c (i + 1)) < f (c i)) :
    ∀ j, j < d → f (c j) + j ≤ f (c 0) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have := hf j hj
    have := ih (by omega)
    omega

/-- Nesting along word extensions. -/
theorem ext_nest {α : Type*} {L : List α → Set X} {D : ℕ}
    (hnest : ∀ w b, w.length < D → L (w ++ [b]) ⊆ L w) :
    ∀ (r q : List α), (q ++ r).length ≤ D → L (q ++ r) ⊆ L q := by
  intro r
  induction r with
  | nil => intro q _; simp
  | cons c r ih =>
    intro q hq
    have e : q ++ c :: r = (q ++ [c]) ++ r := by simp
    rw [e] at hq ⊢
    refine (ih _ hq).trans (hnest q c ?_)
    simp at hq ⊢
    omega

/-- Labels of two distinct words of equal length have finite intersection. -/
theorem diverge_finite {L : List Bool → Set X} {D : ℕ}
    (hnest : ∀ w b, w.length < D → L (w ++ [b]) ⊆ L w)
    (hsib : ∀ w, w.length < D → (L (w ++ [true]) ∩ L (w ++ [false])).Finite) :
    ∀ (u v q : List Bool), u.length = v.length → u ≠ v → (q ++ u).length ≤ D →
      (L (q ++ u) ∩ L (q ++ v)).Finite := by
  intro u
  induction u with
  | nil => intro v q hl hne _; exact absurd (List.eq_nil_of_length_eq_zero hl.symm).symm hne
  | cons b u ih =>
    intro v q hl hne hq
    obtain ⟨b', v, rfl⟩ : ∃ b' v', v = b' :: v' := by
      cases v with
      | nil => simp at hl
      | cons b' v' => exact ⟨b', v', rfl⟩
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    have hqb : ∀ c : Bool, ∀ r : List Bool, q ++ c :: r = (q ++ [c]) ++ r := fun c r => by simp
    by_cases hbb : b = b'
    · subst hbb
      have hne' : u ≠ v := fun h => hne (by rw [h])
      rw [hqb b u, hqb b v]
      exact ih v (q ++ [b]) hl hne' (by rw [← hqb]; exact hq)
    · have hlen : (q ++ [b]).length ≤ D := by simp at hq ⊢; omega
      have h1 : L (q ++ b :: u) ⊆ L (q ++ [b]) := by
        rw [hqb]; exact ext_nest hnest u _ (by rw [← hqb]; exact hq)
      have h2 : L (q ++ b' :: v) ⊆ L (q ++ [b']) := by
        rw [hqb]; exact ext_nest hnest v _ (by rw [← hqb]; simp at hq ⊢; omega)
      have hs := hsib q (by simp at hlen; omega)
      refine Set.Finite.subset ?_ (Set.inter_subset_inter h1 h2)
      cases b <;> cases b'
      · exact absurd rfl hbb
      · rw [Set.inter_comm]; exact hs
      · exact hs
      · exact absurd rfl hbb

/-- Distinct representatives in finitely many infinite sets (Hall's theorem). -/
theorem exists_injective_mem {ι : Type*} [Fintype ι] {K : ι → Set X}
    (hK : ∀ i, (K i).Infinite) : ∃ f : ι → X, Function.Injective f ∧ ∀ i, f i ∈ K i := by
  classical
  choose t ht htc using fun i => (hK i).exists_subset_card_eq (Fintype.card ι)
  obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).1 (fun s => by
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    · calc s.card ≤ Fintype.card ι := Finset.card_le_univ s
        _ = (t i).card := (htc i).symm
        _ ≤ (s.biUnion t).card := Finset.card_le_card (Finset.subset_biUnion_of_mem t hi))
  exact ⟨f, hf, fun i => ht i (hft i)⟩

end GenLimit.Support.SetFamilies
