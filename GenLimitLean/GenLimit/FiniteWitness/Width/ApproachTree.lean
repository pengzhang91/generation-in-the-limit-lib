import GenLimit.FiniteWitness.Width.CoverConditions
import Mathlib.Data.List.GetD

/-!
# A countable width-one class that is not a finite union of EUC classes

Points are pairs `(s, i)` of a node `s : List ℕ` of the infinitely branching tree and an index
`i : ℕ`, so the block of `s` is `{s} × ℕ`. The target `L_s` contains its own block and, for
every proper prefix `t` of `s`, the first `s[|t|]` points of the block of `t`. Thus the child
`s ++ [n]`, and every node above it, sees exactly the first `n` points of the block of `s`.

The class is countable and consists of infinite languages, so it has an increasing EUC cover
(the hypothesis of Theorem 44 of Li--Raman--Tewari). The singleton witnesses `(s, 0)` separate
it, and its width is exactly one. It is nevertheless not a finite union of EUC classes, and
neither is any class containing it, so the hypothesis of their Theorem 42 fails.

An EUC class containing `L_s` has a finite closure witness `F ⊆ L_s` with infinite positive
closure. Above the child `s ++ [N]`, for `N` beyond the indices in `F`, every target contains
`F` but shares only finitely many points with `L_s`, so the class omits that whole subtree
(`escape`). Walking up the tree and discarding one class at a time exhausts any finite palette
(`no_finite_euc_cover`).
-/

namespace GenLimit.FiniteWitness.ApproachTree

open GenLimit.FiniteWitness

/-- The point `(s, i)` is the `i`-th point of the block of the node `s`. -/
abbrev Point := List ℕ × ℕ

/-- The target of the node `s`: its own block, and the first `s[|t|]` points of the block of
each proper prefix `t` of `s`. -/
def target (s : List ℕ) : Set Point :=
  {x | x.1 = s ∨ (x.1 <+: s ∧ x.1 ≠ s ∧ x.2 < s.getD x.1.length 0)}

/-- The class of all targets. -/
def family : Set (Set Point) := Set.range target

theorem mem_target_self (s : List ℕ) (i : ℕ) : (s, i) ∈ target s := Or.inl rfl

theorem target_infinite (s : List ℕ) : (target s).Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun i : ℕ => ((s, i) : Point))
    (fun _ _ h => (Prod.mk.inj h).2) (mem_target_self s)

theorem family_uus : Generic.UUS family := by
  rintro _ ⟨s, rfl⟩
  exact target_infinite s

theorem family_countable : family.Countable := Set.countable_range target

/-- Every point of a target lies in the block of a prefix of its node. -/
theorem prefix_of_mem_target {s : List ℕ} {x : Point} (hx : x ∈ target s) : x.1 <+: s := by
  rcases hx with h | h
  · exact h ▸ List.prefix_refl s
  · exact h.1

theorem length_lt_of_prefix_of_ne {t s : List ℕ} (h : t <+: s) (hne : t ≠ s) :
    t.length < s.length :=
  lt_of_le_of_ne h.length_le (fun hl => hne (h.eq_of_length hl))

theorem getD_le_sum (l : List ℕ) (k : ℕ) : l.getD k 0 ≤ l.sum := by
  induction l generalizing k with
  | nil => simp
  | cons a l ih =>
    cases k with
    | zero => simp
    | succ k =>
      have := ih k
      simp only [List.getD_cons_succ, List.sum_cons]
      omega

/-- Every node above the child `s ++ [n]` sees exactly the first `n` points of the block of
`s`. -/
theorem mem_target_iff_lt {s v : List ℕ} {n : ℕ} (hv : s ++ [n] <+: v) (i : ℕ) :
    (s, i) ∈ target v ↔ i < n := by
  obtain ⟨t, rfl⟩ := hv
  have hne : s ≠ s ++ [n] ++ t := by
    intro h
    have := congrArg List.length h
    simp only [List.length_append, List.length_singleton] at this
    omega
  have hget : (s ++ [n] ++ t).getD s.length 0 = n := by
    rw [List.append_assoc, List.getD_append_right _ _ _ _ le_rfl]
    simp
  constructor
  · rintro (h | ⟨_, _, h⟩)
    · exact absurd h hne
    · rw [← hget]
      exact h
  · intro hi
    refine Or.inr ⟨(List.prefix_append s [n]).trans (List.prefix_append _ t), hne, ?_⟩
    show i < (s ++ [n] ++ t).getD s.length 0
    rw [hget]
    exact hi

theorem mem_target_of_lt {s v : List ℕ} {n i : ℕ} (hv : s ++ [n] <+: v) (hi : i < n) :
    (s, i) ∈ target v :=
  (mem_target_iff_lt hv i).mpr hi

/-- Every node above a child of `s` keeps the points of `L_s` outside the block of `s`. -/
theorem mem_target_of_mem_target {s v : List ℕ} {n : ℕ} (hv : s ++ [n] <+: v) {x : Point}
    (hx : x ∈ target s) (hxs : x.1 ≠ s) : x ∈ target v := by
  obtain ⟨hpre, hne, hlt⟩ := hx.resolve_left hxs
  have hlen := length_lt_of_prefix_of_ne hpre hne
  have hsv : s <+: v := (List.prefix_append s [n]).trans hv
  have hsvl : s.length < v.length := by
    have := hv.length_le
    simp only [List.length_append, List.length_singleton] at this
    omega
  refine Or.inr ⟨hpre.trans hsv, fun h => ?_, ?_⟩
  · rw [h] at hlen
    omega
  · obtain ⟨t, rfl⟩ := hsv
    rw [List.getD_append _ _ _ _ hlen]
    exact hlt

/-- The target of `s` and the target of a node above a child of `s` share only finitely many
points. -/
theorem inter_finite {s v : List ℕ} {n : ℕ} (hv : s ++ [n] <+: v) :
    (target s ∩ target v).Finite := by
  classical
  apply (Finset.finite_toSet (s.inits.toFinset ×ˢ Finset.range v.sum)).subset
  rintro ⟨a, i⟩ ⟨hxs, hxv⟩
  have hpre : a <+: s := prefix_of_mem_target hxs
  rw [Finset.mem_coe, Finset.mem_product, List.mem_toFinset, List.mem_inits, Finset.mem_range]
  refine ⟨hpre, ?_⟩
  rcases hxv with h | ⟨_, _, hlt⟩
  · exfalso
    have h1 := hpre.length_le
    have h2 := hv.length_le
    simp only [List.length_append, List.length_singleton] at h2
    change a = v at h
    rw [h] at h1
    omega
  · exact lt_of_lt_of_le hlt (getD_le_sum v _)

/-- **Escape.** An EUC class containing `L_s` omits every target above some child of `s`. -/
theorem escape {K : Set (Set Point)} (hK : EventuallyUnboundedClosure K) {s : List ℕ}
    (hs : target s ∈ K) : ∃ N, ∀ v, s ++ [N] <+: v → target v ∉ K := by
  obtain ⟨F, hFs, hC⟩ := hK (target s) hs
  refine ⟨F.sup (fun x => x.2 + 1), fun v hv hvK => hC ?_⟩
  have hFv : (↑F : Set Point) ⊆ target v := by
    rintro ⟨a, i⟩ hx
    by_cases ha : a = s
    · subst ha
      apply mem_target_of_lt hv
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self i)
        (Finset.le_sup (f := fun x : Point => x.2 + 1) (Finset.mem_coe.mp hx))
    · exact mem_target_of_mem_target hv (hFs hx) ha
  apply (inter_finite hv).subset
  intro x hx
  exact ⟨hx (target s) hs hFs, hx (target v) hvK hFv⟩

/-- **Palette induction.** No finite palette of EUC classes covers every target above a node. -/
theorem no_finite_euc_cover {ι : Type*} (K : ι → Set (Set Point))
    (hEUC : ∀ i, EventuallyUnboundedClosure (K i)) (P : Finset ι) (s : List ℕ)
    (hs : ∀ v, s <+: v → ∃ i ∈ P, target v ∈ K i) : False := by
  classical
  induction P using Finset.strongInduction generalizing s with
  | H P ih =>
    obtain ⟨i, hiP, hi⟩ := hs s (List.prefix_refl s)
    obtain ⟨N, hN⟩ := escape (hEUC i) hi
    refine ih (P.erase i) (Finset.erase_ssubset hiP) (s ++ [N]) fun v hv => ?_
    obtain ⟨j, hjP, hj⟩ := hs v ((List.prefix_append s [N]).trans hv)
    refine ⟨j, Finset.mem_erase.mpr ⟨?_, hjP⟩, hj⟩
    rintro rfl
    exact hN v hv hj

/-- No class containing all targets is a finite union of EUC classes. -/
theorem not_isFiniteEUCUnion_of_superset {H : Set (Set Point)} (hH : family ⊆ H) :
    ¬ IsFiniteEUCUnion H := by
  rintro ⟨k, K, hcover, hEUC⟩
  refine no_finite_euc_cover K hEUC Finset.univ [] fun v _ => ?_
  have hv : target v ∈ H := hH ⟨v, rfl⟩
  rw [hcover] at hv
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hv
  exact ⟨i, Finset.mem_univ i, hi⟩

/-- The class is not a finite union of EUC classes: Theorem 42 of Li--Raman--Tewari does not
apply to it. -/
theorem not_isFiniteEUCUnion : ¬ IsFiniteEUCUnion family :=
  not_isFiniteEUCUnion_of_superset subset_rfl

/-- The class is countable, so it has an increasing EUC cover: Theorem 44 of
Li--Raman--Tewari applies to it. -/
theorem hasIncreasingEUCCover : HasIncreasingEUCCover family :=
  countable_hasIncreasingEUCCover family_countable family_uus

/-- Two nodes whose targets contain each other's blocks are equal. -/
theorem eq_of_mem_target {s v : List ℕ} {i j : ℕ} (hsv : (s, i) ∈ target v)
    (hvs : (v, j) ∈ target s) : s = v :=
  (prefix_of_mem_target hsv).eq_of_length
    (le_antisymm (prefix_of_mem_target hsv).length_le (prefix_of_mem_target hvs).length_le)

theorem target_injective : Function.Injective target := by
  intro s v h
  have hsv : (s, 0) ∈ target v := by
    rw [← h]
    exact mem_target_self s 0
  have hvs : (v, 0) ∈ target s := by
    rw [h]
    exact mem_target_self v 0
  exact eq_of_mem_target hsv hvs

/-- The singleton witness `{(s, 0)}` for `L_s`, and no witness off the class. -/
noncomputable def assignment (L : Set Point) : Finset Point := by
  classical
  exact if h : ∃ s, target s = L then {(h.choose, 0)} else ∅

theorem assignment_target (s : List ℕ) : assignment (target s) = {(s, 0)} := by
  have h : ∃ v, target v = target s := ⟨s, rfl⟩
  rw [assignment, dif_pos h, target_injective h.choose_spec]

/-- The singleton witnesses are valid: two different targets are never active together, so
every active family is a single infinite target. -/
theorem assignment_valid : Valid family assignment := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨s, rfl⟩ x hx
    rw [assignment_target, Finset.coe_singleton, Set.mem_singleton_iff] at hx
    rw [hx]
    exact mem_target_self s 0
  · rintro S ⟨_, ⟨s, rfl⟩, hsS, hSs⟩
    apply (target_infinite s).mono
    rintro x hx _ ⟨⟨v, rfl⟩, hvS, hSv⟩
    rw [assignment_target, Finset.singleton_subset_iff] at hsS hvS
    have hsv : s = v := eq_of_mem_target (hSv hsS) (hSs hvS)
    subst hsv
    exact hx

/-- The class has width exactly one. -/
theorem width_eq_one : separationWidth family = finiteValue 1 := by
  refine width_eq_finite_of_bounds ⟨assignment, assignment_valid, ?_⟩ fun q hq => ?_
  · rintro _ ⟨s, rfl⟩
    simp [assignment_target]
  · rcases Nat.eq_zero_or_pos q with rfl | hq'
    · exfalso
      apply (bounded_zero_iff_core_infinite family).mp hq
      apply (inter_finite (s := []) (n := 0) (v := [0]) (List.prefix_refl _)).subset
      intro x hx
      exact ⟨hx _ ⟨[], rfl⟩, hx _ ⟨[0], rfl⟩⟩
    · exact hq'

end GenLimit.FiniteWitness.ApproachTree
