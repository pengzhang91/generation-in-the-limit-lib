import GenLimit.Paper36_SuccinctTraces.Proofs.Basic
import Mathlib.Computability.MyhillNerode
import Mathlib.Data.Fintype.Vector

/-!
# P36 proofs: Claim 13 (`k^{2ℓ-1}` colors are necessary for corrupted state
traces)

Witness (p. 20): `S = s₁, …, s_N` lists all `N = k^{2ℓ-1}` strings of length
`2ℓ - 1`, and `M_i` accepts `{s₁, …, s_i}Σ*`. We take for `M_i` the
Myhill–Nerode automaton of its language (states = left quotients), so that
every string of `L(M_i)` reaches the single accepting sink `Σ*` after
`2ℓ - 1` letters, in `M_i` and in every `M_j`, `j > i`. If two of the sink
colors agreed, the two state traces would differ only at the first `2ℓ - 1`
positions, at distance `≤ 2ℓ - 1`. So the sink colors are pairwise distinct.
(The paper's run description (22) has one prefix-tree state too many; the
argument is unaffected.)
-/

namespace GenLimit.SuccinctTraces

variable {σ : Type}

/-! ## The Myhill–Nerode automaton as a `FinDFA` -/

/-- The automaton of left quotients of `L`, when there are finitely many. -/
noncomputable def quotientFinDFA (L : Set (List σ))
    (h : (Set.range (Language.leftQuotient L)).Finite) : FinDFA σ where
  State := Set.range (Language.leftQuotient L)
  instFintype := h.fintype
  dfa := Language.toDFA L

theorem toDFA_eval_val (L : Set (List σ)) (w : List σ) :
    ((Language.toDFA L).eval w).val = Language.leftQuotient L w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    rw [DFA.eval_append_singleton, Language.step_toDFA, ih, Language.leftQuotient_append]

theorem quotientFinDFA_eval (L : Set (List σ))
    (h : (Set.range (Language.leftQuotient L)).Finite) (w : List σ) :
    ((quotientFinDFA L h).dfa.eval w).val = Language.leftQuotient L w :=
  toDFA_eval_val L w

theorem quotientFinDFA_language (L : Set (List σ))
    (h : (Set.range (Language.leftQuotient L)).Finite) :
    (quotientFinDFA L h).language = L :=
  Language.accepts_toDFA L

/-! ## All strings of one length -/

/-- All strings of length `n` over `Fin k`, each once. -/
noncomputable def allStrings (k n : ℕ) : List (List (Fin k)) :=
  (Finset.univ : Finset (List.Vector (Fin k) n)).toList.map List.Vector.toList

theorem allStrings_nodup (k n : ℕ) : (allStrings k n).Nodup :=
  (Finset.nodup_toList _).map List.Vector.toList_injective

theorem allStrings_length (k n : ℕ) : (allStrings k n).length = k ^ n := by
  simp [allStrings, Finset.length_toList, card_vector]

theorem mem_allStrings {k n : ℕ} {y : List (Fin k)} : y ∈ allStrings k n ↔ y.length = n := by
  simp only [allStrings, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v, rfl⟩
    exact v.toList_length
  · intro h
    exact ⟨⟨y, h⟩, rfl⟩

theorem getElem_mem_take {α : Type} {S : List α} {m j : ℕ} (hmj : m < j) (hm : m < S.length) :
    S[m] ∈ S.take j :=
  List.mem_iff_getElem.mpr ⟨m, by simp; omega, by simp⟩

/-! ## The languages `{s₁, …, s_i}Σ*` -/

/-- If all strings of `S` have length `n`, the language `{s₁, …, s_i}Σ*` has
finitely many left quotients: by `u` with `|u| < n`, or `Σ*`, or `∅`. -/
theorem blockPrefixLanguage_leftQuotient_finite [Finite σ] {S : List (List σ)} {n : ℕ}
    (hS : ∀ s ∈ S, s.length = n) (i : ℕ) :
    (Set.range (Language.leftQuotient (blockPrefixLanguage S i))).Finite := by
  refine GenLimit.Support.StringLanguages.finite_range_leftQuotient_of_take (n := n) fun x y hxy => ?_
  simp only [blockPrefixLanguage, Set.mem_setOf_eq]
  constructor
  · rintro ⟨w, hw, hp⟩
    refine ⟨w, hw, ?_⟩
    rw [GenLimit.Support.StringLanguages.prefix_iff_take_eq (hS w (List.mem_of_mem_take hw))] at hp ⊢
    rwa [← hxy]
  · rintro ⟨w, hw, hp⟩
    refine ⟨w, hw, ?_⟩
    rw [GenLimit.Support.StringLanguages.prefix_iff_take_eq (hS w (List.mem_of_mem_take hw))] at hp ⊢
    rwa [hxy]

/-- After reading some `s ∈ {s₁, …, s_i}`, the left quotient is `Σ*`. -/
theorem leftQuotient_blockPrefixLanguage_eq_univ {S : List (List σ)} {i : ℕ} {s w : List σ}
    (hs : s ∈ S.take i) (hw : s <+: w) :
    Language.leftQuotient (blockPrefixLanguage S i) w = Set.univ :=
  Set.eq_univ_of_forall fun y => ⟨s, hs, hw.trans (List.prefix_append w y)⟩

/-- `{s₁, …, s_i}Σ* ⊊ {s₁, …, s_j}Σ*` for `i < j ≤ N` when `S` has no
repetition and all its strings have the same length. -/
theorem blockPrefixLanguage_ssubset {S : List (List σ)} {n : ℕ} (hS : ∀ s ∈ S, s.length = n)
    (hnd : S.Nodup) {i j : ℕ} (hij : i < j) (hj : j ≤ S.length) :
    blockPrefixLanguage S i ⊂ blockPrefixLanguage S j := by
  have hi : i < S.length := lt_of_lt_of_le hij hj
  refine ⟨fun x ⟨w, hw, hp⟩ => ⟨w, List.take_subset_take_left S hij.le hw, hp⟩, fun hsub => ?_⟩
  have hmem : S[i] ∈ blockPrefixLanguage S j :=
    ⟨S[i], getElem_mem_take hij hi, List.prefix_refl _⟩
  obtain ⟨w, hw, hp⟩ := hsub hmem
  have hwlen : w.length = S[i].length := by
    rw [hS w (List.mem_of_mem_take hw), hS _ (List.getElem_mem hi)]
  have hweq : w = S[i] := hp.eq_of_length hwlen
  have hnd' : (S.take i ++ S.drop i).Nodup := by rw [List.take_append_drop]; exact hnd
  have hdrop : S[i] ∈ S.drop i := by
    rw [List.drop_eq_getElem_cons hi]
    exact List.mem_cons_self
  exact List.disjoint_of_nodup_append hnd' (hweq ▸ hw) hdrop

/-! ## The witness collection -/

/-- Claim 13's automata `M₁, …, M_N` (zero-based), `N = k^{2ℓ-1}`. -/
noncomputable def claimThirteenDFA (k ℓ : ℕ) (i : Fin (k ^ (2 * ℓ - 1))) : FinDFA (Fin k) :=
  quotientFinDFA (blockPrefixLanguage (allStrings k (2 * ℓ - 1)) (i.val + 1))
    (blockPrefixLanguage_leftQuotient_finite (fun _ hs => mem_allStrings.mp hs) _)

/-- Every language of the witness collection has a string of length `≥ 2ℓ`
(`s₁` followed by one letter). -/
theorem claimThirteenDFA_long (k ℓ : ℕ) (hk : 1 ≤ k) (hℓ : 0 < ℓ)
    (i : Fin (k ^ (2 * ℓ - 1))) :
    ∃ x ∈ (claimThirteenDFA k ℓ i).language, 2 * ℓ ≤ x.length := by
  have h0 : 0 < (allStrings k (2 * ℓ - 1)).length := by
    rw [allStrings_length]
    exact Nat.pow_pos hk
  have hlang : (claimThirteenDFA k ℓ i).language =
      blockPrefixLanguage (allStrings k (2 * ℓ - 1)) (i.val + 1) :=
    quotientFinDFA_language _ _
  refine ⟨(allStrings k (2 * ℓ - 1))[0] ++ [⟨0, hk⟩], ?_, ?_⟩
  · rw [hlang]
    exact ⟨_, getElem_mem_take (Nat.succ_pos _) h0, List.prefix_append _ _⟩
  · rw [List.length_append, mem_allStrings.mp (List.getElem_mem h0)]
    simp
    omega

/-- Claim 13's counting (p. 20): the sink colors are pairwise distinct. -/
theorem claimThirteenDFA_card (k ℓ : ℕ) (hk : 1 ≤ k) (hℓ : 0 < ℓ) (P : Type) [Fintype P]
    (c : ∀ i, (claimThirteenDFA k ℓ i).State → P)
    (h : RobustStateDistinguishable ℓ (claimThirteenDFA k ℓ) c) :
    k ^ (2 * ℓ - 1) ≤ Fintype.card P := by
  have hS : ∀ s ∈ allStrings k (2 * ℓ - 1), s.length = 2 * ℓ - 1 :=
    fun s hs => mem_allStrings.mp hs
  have hlang : ∀ i, (claimThirteenDFA k ℓ i).language =
      blockPrefixLanguage (allStrings k (2 * ℓ - 1)) (i.val + 1) :=
    fun i => quotientFinDFA_language _ _
  have h0 : 0 < (allStrings k (2 * ℓ - 1)).length := by
    rw [allStrings_length]
    exact Nat.pow_pos hk
  -- the accepting sink `Σ*` is a state of every `M_i`
  have huniv : ∀ i : Fin (k ^ (2 * ℓ - 1)), (Set.univ : Set (List (Fin k))) ∈
      Set.range (Language.leftQuotient
        (blockPrefixLanguage (allStrings k (2 * ℓ - 1)) (i.val + 1))) :=
    fun i => ⟨_, leftQuotient_blockPrefixLanguage_eq_univ
      (getElem_mem_take (Nat.succ_pos i.val) h0) (List.prefix_refl _)⟩
  have key : ∀ i j : Fin (k ^ (2 * ℓ - 1)), i < j →
      c i ⟨Set.univ, huniv i⟩ ≠ c j ⟨Set.univ, huniv j⟩ := by
    intro i j hij he
    have hij' : i.val < j.val := hij
    have hss : (claimThirteenDFA k ℓ i).language ⊂ (claimThirteenDFA k ℓ j).language := by
      rw [hlang, hlang]
      exact blockPrefixLanguage_ssubset hS (allStrings_nodup k _) (by omega)
        (by rw [allStrings_length]; exact j.isLt)
    obtain ⟨x, hx, hd⟩ := h i j hss
    rw [hlang] at hx
    obtain ⟨s, hs, hsx⟩ := hx
    have hsj : s ∈ (allStrings k (2 * ℓ - 1)).take (j.val + 1) :=
      List.take_subset_take_left _ (by omega) hs
    have hslen := hS s (List.mem_of_mem_take hs)
    have hagree : ∀ p, 2 * ℓ - 1 ≤ p → p ≤ x.length →
        c i ((claimThirteenDFA k ℓ i).dfa.eval (x.take p)) =
          c j ((claimThirteenDFA k ℓ j).dfa.eval (x.take p)) := by
      intro p hp _
      have hpre : s <+: x.take p := by
        rw [GenLimit.Support.StringLanguages.prefix_iff_take_eq hslen, List.take_take, min_eq_left hp]
        exact (GenLimit.Support.StringLanguages.prefix_iff_take_eq hslen).mp hsx
      have ei : (claimThirteenDFA k ℓ i).dfa.eval (x.take p) = ⟨Set.univ, huniv i⟩ :=
        Subtype.ext ((quotientFinDFA_eval _ _ _).trans
          (leftQuotient_blockPrefixLanguage_eq_univ hs hpre))
      have ej : (claimThirteenDFA k ℓ j).dfa.eval (x.take p) = ⟨Set.univ, huniv j⟩ :=
        Subtype.ext ((quotientFinDFA_eval _ _ _).trans
          (leftQuotient_blockPrefixLanguage_eq_univ hsj hpre))
      rw [ei, ej, he]
    have hle : traceDist ((claimThirteenDFA k ℓ i).stateTrace (c i) x)
        ((claimThirteenDFA k ℓ j).stateTrace (c j) x) ≤ 2 * ℓ - 1 :=
      traceDist_trace_le_of_agree hagree
    omega
  have hf : Function.Injective (fun i : Fin (k ^ (2 * ℓ - 1)) => c i ⟨Set.univ, huniv i⟩) := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact key i j hlt hij
    · exact key j i hlt hij.symm
  simpa using Fintype.card_le_of_injective _ hf

end GenLimit.SuccinctTraces
