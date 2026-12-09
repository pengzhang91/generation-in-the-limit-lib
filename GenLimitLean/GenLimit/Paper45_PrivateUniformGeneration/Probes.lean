import GenLimit.Paper45_PrivateUniformGeneration.Bridges

/-!
# Private uniform generation: non-vacuity probes

Small facts, proved outright, checking that the paper-local definitions are
neither vacuous nor trivially satisfied:
* `log*` has the expected values;
* the order `⪯_d` and the set `Ξ_d` behave as described on p. 12–13;
* `C∞∩` contains the infinite languages and never a finite set;
* a depth-2 nested branching tree exists for a three-language class, so ranks
  above one occur, while depth 0 is impossible;
* a constant mechanism is private, is a uniform generator for a trivial class,
  and a mechanism releasing the empty set is not;
* `CDimLT C 0` holds for the one-language class `{ℕ}` and fails for two
  disjoint languages;
* `h_fin` is at least one, and equals one for `{ℕ}`;
* robust closures are empty in the first case of Definition 5.9;
* the interior-point predicate is a real restriction.
-/

namespace GenLimit.PrivateUniformGeneration.Probes

open MeasureTheory GenLimit.Generic GenLimit.PrivateUniformGeneration
open scoped ENNReal

/-! ## The iterated logarithm -/

theorem logStar_one : logStar 1 = 0 := by
  simp [logStar, logStarAux]

theorem logStar_two : logStar 2 = 1 := by
  simp [logStar, logStarAux, Nat.clog_of_two_le]

theorem logStar_three : logStar 3 = 2 := by
  simp [logStar, logStarAux, Nat.clog_of_two_le]

theorem logStar_sixteen : logStar 16 = 3 := by
  simp [logStar, logStarAux, Nat.clog_of_two_le]

theorem logStar_seventeen : logStar 17 = 4 := by
  simp [logStar, logStarAux, Nat.clog_of_two_le]

/-! ## Profiles: `Ξ_d` and `⪯_d` -/

/-- The paper's base case `(1) ⪯_1 ()`, and not conversely. -/
theorem profLE_one : ProfLE 1 [1] [] ∧ ¬ ProfLE 1 [] [1] := by
  unfold ProfLE
  decide

/-- On `Ξ_2` the order is `(2,1) ≺ (2) ≺ (1) ≺ ()`. -/
theorem profLE_two_chain :
    ProfLE 2 [2, 1] [2] ∧ ProfLE 2 [2] [1] ∧ ProfLE 2 [1] [] ∧
      ¬ ProfLE 2 [2] [2, 1] ∧ ¬ ProfLE 2 [1] [2] ∧ ¬ ProfLE 2 [] [1] := by
  unfold ProfLE
  decide

/-- On `Ξ_3`, tails of sequences starting with `3` are compared in the
reverse of `⪯_2` (where `(2,1) ≺ (2) ≺ (1)`), so
`(3,1) ≺ (3,2) ≺ (3,2,1) ≺ (3)`. -/
theorem profLE_three_reversed :
    ProfLE 3 [3, 1] [3, 2] ∧ ProfLE 3 [3, 2] [3, 2, 1] ∧ ProfLE 3 [3, 2, 1] [3] ∧
      ¬ ProfLE 3 [3, 2] [3, 1] ∧ ¬ ProfLE 3 [3] [3, 2, 1] := by
  unfold ProfLE
  decide

theorem mem_Xi_example : [2, 1] ∈ Xi 2 := by
  simp [Xi]

theorem not_mem_Xi_increasing : [1, 2] ∉ Xi 2 := by
  simp [Xi]

theorem not_mem_Xi_large : [3] ∉ Xi 2 := by
  simp [Xi]

theorem nil_mem_Xi (d : ℕ) : [] ∈ Xi d := by
  simp [Xi]

/-! ## The intersection closure -/

theorem mem_infClosure_of_mem {X : Type*} {C : Set (Set X)} {L : Set X} (hL : L ∈ C)
    (hinf : L.Infinite) : L ∈ infClosure C :=
  ⟨{L}, Set.singleton_subset_iff.mpr hL, Set.singleton_nonempty L, by simp, hinf⟩

theorem empty_not_mem_infClosure {X : Type*} (C : Set (Set X)) :
    (∅ : Set X) ∉ infClosure C :=
  fun ⟨_, _, _, _, h⟩ => h Set.finite_empty

/-! ## Nested branching trees -/

/-- The class `{X, ℕ ⊕ ∅, ∅ ⊕ ℕ}` on `X = ℕ ⊕ ℕ`. -/
def sumClass : Set (Set (ℕ ⊕ ℕ)) := {Set.univ, Set.range Sum.inl, Set.range Sum.inr}

/-- A tree with no children. -/
def leafTree (K : Set (ℕ ⊕ ℕ)) : LTree (ℕ ⊕ ℕ) := LTree.mk K PEmpty PEmpty.elim

/-- The root `X` with the two disjoint halves as children. -/
def forkTree : LTree (ℕ ⊕ ℕ) :=
  LTree.mk Set.univ Bool fun b =>
    if b then leafTree (Set.range Sum.inl) else leafTree (Set.range Sum.inr)

theorem forkTree_isNBTree : IsNBTree sumClass ⊤ 2 forkTree := by
  have hl : Set.range (Sum.inl : ℕ → ℕ ⊕ ℕ) ∈ infClosure sumClass :=
    mem_infClosure_of_mem (by simp [sumClass]) (Set.infinite_range_of_injective Sum.inl_injective)
  have hr : Set.range (Sum.inr : ℕ → ℕ ⊕ ℕ) ∈ infClosure sumClass :=
    mem_infClosure_of_mem (by simp [sumClass]) (Set.infinite_range_of_injective Sum.inr_injective)
  have hu : (Set.univ : Set (ℕ ⊕ ℕ)) ∈ infClosure sumClass :=
    mem_infClosure_of_mem (by simp [sumClass]) Set.infinite_univ
  refine ⟨hu, ⟨true⟩, le_top, fun _ => Set.subset_univ _, ?_, ?_⟩
  · refine Set.finite_empty.subset fun x hx => ?_
    have h1 := Set.mem_iInter.mp hx true
    have h2 := Set.mem_iInter.mp hx false
    simp only [forkTree, LTree.child, LTree.label, leafTree, if_true, if_false,
      Bool.false_eq_true] at h1 h2
    obtain ⟨a, rfl⟩ := h1
    obtain ⟨b, hb⟩ := h2
    exact absurd hb Sum.inr_ne_inl
  · intro b
    cases b
    · exact ⟨hr, inferInstanceAs (IsEmpty PEmpty)⟩
    · exact ⟨hl, inferInstanceAs (IsEmpty PEmpty)⟩

/-- Ranks above one occur. -/
theorem two_le_rank_univ : (2 : ℕ∞) ≤ rank sumClass Set.univ := by
  have h : ((2 : ℕ) : ℕ∞) ≤ rank sumClass Set.univ := by
    unfold rank krank
    exact le_iSup₂_of_le (f := fun (d : ℕ) (_ : ∃ T : LTree (ℕ ⊕ ℕ),
      T.label = Set.univ ∧ IsNBTree sumClass ⊤ d T) => (d : ℕ∞)) 2
      ⟨forkTree, rfl, forkTree_isNBTree⟩ le_rfl
  simpa using h

theorem not_isNBTree_zero {X : Type*} (C : Set (Set X)) (k : ℕ∞) (T : LTree X) :
    ¬ IsNBTree C k 0 T :=
  fun h => h

/-- A leaf labeled by a finite set is not a nested branching tree. -/
theorem leaf_empty_not_isNBTree : ¬ IsNBTree sumClass ⊤ 1 (leafTree ∅) :=
  fun h => empty_not_mem_infClosure sumClass h.1

/-! ## Mechanisms: privacy and uniform generation -/

/-- The mechanism that always releases `Z`. -/
noncomputable def constMechanism {X : Type*} (n : ℕ) (Z : Set X) : SetMechanism X n :=
  ⟨fun _ => Measure.dirac Z, fun _ => inferInstance⟩

theorem constMechanism_private {X : Type*} (n : ℕ) (Z : Set X) :
    IsPrivate 0 0 (constMechanism n Z) := by
  intro u v _ E _
  simp [constMechanism]

/-- The constant release of `ℕ` is a uniform generator for `{ℕ}` with sample
size `0`. -/
theorem constMechanism_univ_generator :
    IsUniformGenerator ({Set.univ} : LanguageClass ℕ) 0 (constMechanism 0 Set.univ) := by
  intro L hL S _ _
  rw [Set.mem_singleton_iff] at hL
  subst hL
  apply Measure.dirac_apply_of_mem
  refine ⟨Set.infinite_univ, ?_⟩
  intro x _
  refine ⟨Set.mem_univ x, ?_⟩
  rintro ⟨i, _⟩
  exact i.elim0

/-- Releasing the empty set never generates. -/
theorem constMechanism_empty_not_generator :
    ¬ IsUniformGenerator ({Set.univ} : LanguageClass ℕ) 0 (constMechanism 0 ∅) := by
  intro h
  have h1 := h Set.univ rfl Fin.elim0 (fun i => i.elim0) (by simp)
  simp only [constMechanism] at h1
  rw [Measure.dirac_apply, Set.indicator_of_notMem (by simp)] at h1
  exact zero_ne_one h1

/-! ## The signed closure dimension -/

/-- `{ℕ}` has `CDim = -1`. -/
theorem cdimLT_zero_univ : CDimLT ({Set.univ} : LanguageClass ℕ) 0 := by
  intro T _ _
  refine Set.infinite_univ.mono fun x _ L hL => ?_
  rw [Set.mem_singleton_iff.mp hL.1]
  exact Set.mem_univ x

/-- Two disjoint languages have `CDim ≥ 0`. -/
theorem not_cdimLT_zero_disjoint :
    ¬ CDimLT ({Set.range Sum.inl, Set.range Sum.inr} : LanguageClass (ℕ ⊕ ℕ)) 0 := by
  intro h
  have hinf := h ∅ le_rfl ⟨Set.range Sum.inl, by simp, by simp⟩
  apply hinf
  refine Set.finite_empty.subset fun x hx => ?_
  have h1 := hx (Set.range Sum.inl) ⟨by simp, by simp⟩
  have h2 := hx (Set.range Sum.inr) ⟨by simp, by simp⟩
  obtain ⟨a, rfl⟩ := h1
  obtain ⟨b, hb⟩ := h2
  exact absurd hb Sum.inr_ne_inl

/-! ## The Helly number -/

theorem one_le_hfin {X : Type*} (C : Set (Set X)) : 1 ≤ hfin C :=
  le_iInf₂ fun h hh => by exact_mod_cast hh.1

theorem hfin_univ_le_one : hfin ({Set.univ} : Set (Set ℕ)) ≤ 1 := by
  have hH : HellyAtMost ({Set.univ} : Set (Set ℕ)) 1 := by
    intro F hF _ hfinite
    exfalso
    refine Set.infinite_univ (hfinite.subset ?_)
    exact Set.subset_sInter fun t ht => (Set.mem_singleton_iff.mp (hF ht)).symm ▸ subset_rfl
  have := iInf₂_le (f := fun (h : ℕ) (_ : 1 ≤ h ∧ HellyAtMost ({Set.univ} : Set (Set ℕ)) h) =>
    (h : ℕ∞)) 1 ⟨le_rfl, hH⟩
  simpa [hfin] using this

/-! ## Robust closures -/

theorem robustClosure_of_small {X : Type*} (C : LanguageClass X) {c h t : ℕ}
    {Shat : Finset X} (hs : Shat.card ≤ c + h * t) : robustClosure C c h Shat t = ∅ := by
  simp [robustClosure, hs]

/-! ## Interior points -/

theorem interiorAt_entry {m N : ℕ} (y : Fin m → Fin N) (i : Fin m) : InteriorAt y (y i) :=
  ⟨⟨i, le_rfl⟩, ⟨i, le_rfl⟩⟩

theorem not_interiorAt_example : ¬ InteriorAt (fun _ : Fin 1 => (0 : Fin 2)) 1 := by
  unfold InteriorAt
  decide

end GenLimit.PrivateUniformGeneration.Probes
