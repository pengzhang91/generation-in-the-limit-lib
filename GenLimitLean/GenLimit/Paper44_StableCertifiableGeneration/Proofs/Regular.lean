import GenLimit.Paper44_StableCertifiableGeneration.Proofs.Teaching
import GenLimit.Paper16_ComplexityBarriers.Results.Overview

/-!
# Theorem 5.10: families of binary regular languages

* (i) P16's Theorem 4.1 lower-bound family is not `2^(n^|F|)`-uniformly
  generatable (through the bridge to `MGeneratable`). Its common
  intersection is therefore finite (otherwise the constant generator would be
  `0`-uniform), so Theorem 5.9 gives `CGTD = 1`.
* (ii) `{Σ*} ∪ {Σ* ∖ {w} : |w| < ℓ}`: every tell-tale for `Σ*` contains all
  `2^ℓ − 1` short words, while the common intersection `Σ* ∖ W` is infinite.
  The language `Σ* ∖ {w}` is accepted by the DFA with `|w| + 2` states that
  tracks the matched prefix of `w` and moves to an accepting sink on a
  mismatch.
-/

namespace GenLimit.StableCertifiableGeneration

open Examples

/-! ## Part (ii) -/

/-- The short words `W = {w : |w| < ℓ}`. -/
def shortWords (ℓ : ℕ) : Set (List Bool) := ↑(ComplexityBarriers.shortWords Bool ℓ)

theorem mem_shortWords_iff {ℓ : ℕ} {w : List Bool} : w ∈ shortWords ℓ ↔ w.length < ℓ := by
  simp [shortWords]

/-- A collection with an infinite common intersection is `0`-uniformly
generatable. -/
theorem uniformAt_zero_of_core_infinite {X : Type*} {H : Set (Set X)}
    (h : (Generic.subclassCore H).Infinite) : UniformlyGeneratableAt H 0 := by
  refine ⟨Generator.const _ h, ?_⟩
  intro K hK e _ n _
  intro x hx
  exact hx K hK

theorem shortWords_succ (ℓ : ℕ) :
    shortWords (ℓ + 1) = shortWords ℓ ∪ {w | w.length = ℓ} := by
  ext w
  simp only [mem_shortWords_iff, Set.mem_setOf_eq, Set.mem_union]
  omega

theorem length_eq_set_eq_image (ℓ : ℕ) :
    {w : List Bool | w.length = ℓ} = (fun v : List.Vector Bool ℓ => v.toList) '' Set.univ := by
  ext w
  simp only [Set.mem_setOf_eq, Set.image_univ, Set.mem_range]
  constructor
  · intro h
    exact ⟨⟨w, h⟩, rfl⟩
  · rintro ⟨v, rfl⟩
    exact v.2

theorem length_eq_finite (ℓ : ℕ) : {w : List Bool | w.length = ℓ}.Finite := by
  rw [length_eq_set_eq_image]
  exact Set.toFinite _

theorem length_eq_ncard (ℓ : ℕ) : {w : List Bool | w.length = ℓ}.ncard = 2 ^ ℓ := by
  rw [length_eq_set_eq_image, Set.ncard_image_of_injective _ List.Vector.toList_injective,
    Set.ncard_univ, Nat.card_eq_fintype_card, card_vector]
  simp

theorem shortWords_finite (ℓ : ℕ) : (shortWords ℓ).Finite :=
  (ComplexityBarriers.shortWords Bool ℓ).finite_toSet

theorem shortWords_ncard (ℓ : ℕ) : (shortWords ℓ).ncard = 2 ^ ℓ - 1 := by
  induction ℓ with
  | zero => simp [shortWords, ComplexityBarriers.shortWords]
  | succ n ih =>
    rw [shortWords_succ, Set.ncard_union_eq _ (shortWords_finite n) (length_eq_finite n),
      ih, length_eq_ncard]
    · have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      rw [pow_succ]; omega
    · rw [Set.disjoint_left]
      intro w hw hw'
      simp only [mem_shortWords_iff, Set.mem_setOf_eq] at hw hw'
      omega

theorem punctureShortWordsFamily_eq (ℓ : ℕ) :
    punctureShortWordsFamily ℓ =
      insert Set.univ ((fun w : List Bool => (Set.univ : Set (List Bool)) \ {w}) '' shortWords ℓ) := by
  ext L
  simp only [punctureShortWordsFamily, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_image,
    mem_shortWords_iff]
  exact or_congr Iff.rfl (exists_congr fun w => and_congr Iff.rfl eq_comm)

theorem punctureShortWordsFamily_ncard (ℓ : ℕ) :
    (punctureShortWordsFamily ℓ).ncard = 2 ^ ℓ := by
  have hinj : Function.Injective (fun w : List Bool => (Set.univ : Set (List Bool)) \ {w}) := by
    intro a b h
    by_contra hne
    have := congrArg (fun S : Set (List Bool) => a ∈ S) h
    simp [hne] at this
  have hfin := (shortWords_finite ℓ).image (fun w : List Bool => (Set.univ : Set (List Bool)) \ {w})
  have hnot : (Set.univ : Set (List Bool)) ∉
      (fun w : List Bool => (Set.univ : Set (List Bool)) \ {w}) '' shortWords ℓ := by
    rintro ⟨w, -, hw⟩
    have h2 : w ∈ (Set.univ : Set (List Bool)) := Set.mem_univ _
    simp only at hw
    rw [← hw] at h2
    simp at h2
  rw [punctureShortWordsFamily_eq, Set.ncard_insert_of_notMem hnot hfin,
    Set.ncard_image_of_injective _ hinj, shortWords_ncard]
  have : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
  omega

/-- `Σ*` is accepted by a one-state DFA. -/
theorem dfaAtMost_univ {s : ℕ} (hs : 1 ≤ s) :
    ComplexityBarriers.Blocks.DFAAtMost s Set.univ := by
  refine ⟨1, hs, ⟨fun _ _ => 0, 0, Set.univ⟩, ?_⟩
  ext x
  rw [DFA.mem_accepts]
  exact ⟨fun _ => trivial, fun _ => trivial⟩

/-- The DFA tracking the matched prefix of `w`. -/
def punctureDFA (w : List Bool) : DFA Bool (Fin (w.length + 2)) where
  step s c := if h : s.val < w.length ∧ w.getD s.val false = c then ⟨s.val + 1, by omega⟩
    else ⟨w.length + 1, by omega⟩
  start := ⟨0, by omega⟩
  accept := {s | s.val ≠ w.length}

theorem isPrefix_append_singleton_iff (x w : List Bool) (c : Bool) :
    x ++ [c] <+: w ↔ x <+: w ∧ x.length < w.length ∧ w.getD x.length false = c := by
  constructor
  · intro h
    have hx : x <+: w := (List.prefix_append x [c]).trans h
    obtain ⟨t, rfl⟩ := h
    simp
  · rintro ⟨⟨t, rfl⟩, hl, hc⟩
    cases t with
    | nil => simp at hl
    | cons d t' =>
      simp at hc
      subst hc
      exact ⟨t', by simp⟩

theorem punctureDFA_eval (w x : List Bool) :
    ((punctureDFA w).eval x).val = if x <+: w then x.length else w.length + 1 := by
  induction x using List.reverseRecOn with
  | nil => simp [punctureDFA, DFA.eval, DFA.evalFrom]
  | append_singleton x c ih =>
    rw [DFA.eval, DFA.evalFrom_append_singleton, ← DFA.eval]
    have key : ∀ s : Fin (w.length + 2), ((punctureDFA w).step s c).val =
        if s.val < w.length ∧ w.getD s.val false = c then s.val + 1 else w.length + 1 := by
      intro s
      simp only [punctureDFA]
      split_ifs <;> rfl
    have hstep : ((punctureDFA w).step ((punctureDFA w).eval x) c).val =
        if (x <+: w ∧ x.length < w.length ∧ w.getD x.length false = c) then x.length + 1
        else w.length + 1 := by
      rw [key, ih]
      by_cases hp : x <+: w <;> simp [hp]
    rw [hstep]
    by_cases h : x <+: w ∧ x.length < w.length ∧ w.getD x.length false = c
    · have h2 := (isPrefix_append_singleton_iff x w c).2 h
      rw [if_pos h, if_pos h2]; simp
    · have h2 : ¬ x ++ [c] <+: w := fun h' => h ((isPrefix_append_singleton_iff x w c).1 h')
      rw [if_neg h, if_neg h2]

theorem punctureDFA_accepts (w : List Bool) :
    (punctureDFA w).accepts = Set.univ \ {w} := by
  ext x
  rw [DFA.mem_accepts]
  have h := punctureDFA_eval w x
  have hmem : (punctureDFA w).eval x ∈ (punctureDFA w).accept ↔
      ((punctureDFA w).eval x).val ≠ w.length := Iff.rfl
  rw [hmem, h]
  show _ ↔ x ∈ Set.univ \ {w}
  rw [Set.mem_diff, Set.mem_singleton_iff]
  simp only [Set.mem_univ, true_and]
  by_cases hp : x <+: w
  · simp only [hp, if_true]
    constructor
    · rintro h1 rfl; exact h1 rfl
    · intro h1 h2; exact h1 (hp.eq_of_length h2)
  · simp only [hp, if_false]
    constructor
    · rintro - rfl; exact hp (List.prefix_refl _)
    · intro _; omega

/-- `Σ* ∖ {w}` is accepted by a DFA with `|w| + 2` states. -/
theorem dfaAtMost_compl_singleton (w : List Bool) :
    ComplexityBarriers.Blocks.DFAAtMost (w.length + 2) (Set.univ \ {w}) :=
  ⟨w.length + 2, le_rfl, punctureDFA w, punctureDFA_accepts w⟩

theorem dfaAtMost_mono {s t : ℕ} {L : Set (List Bool)} (h : s ≤ t)
    (hL : ComplexityBarriers.Blocks.DFAAtMost s L) : ComplexityBarriers.Blocks.DFAAtMost t L := by
  obtain ⟨q, hq, M, hM⟩ := hL
  exact ⟨q, hq.trans h, M, hM⟩

theorem compl_singleton_infinite (w : List Bool) : (Set.univ \ {w} : Set (List Bool)).Infinite :=
  Set.infinite_univ.diff (Set.finite_singleton w)

theorem punctureShortWordsFamily_regular (ℓ : ℕ) :
    ∀ L ∈ punctureShortWordsFamily ℓ,
      L.Infinite ∧ ComplexityBarriers.Blocks.DFAAtMost (ℓ + 1) L := by
  rintro L (rfl | ⟨w, hw, rfl⟩)
  · exact ⟨Set.infinite_univ, dfaAtMost_univ (by omega)⟩
  · exact ⟨compl_singleton_infinite w, dfaAtMost_mono (by omega) (dfaAtMost_compl_singleton w)⟩

theorem punctureShortWordsFamily_itd (ℓ : ℕ) :
    ((2 ^ ℓ - 1 : ℕ) : ℕ∞) ≤ ITD (punctureShortWordsFamily ℓ) := by
  refine le_iInf₂ fun T hT => ?_
  have huniv : (Set.univ : Set (List Bool)) ∈ punctureShortWordsFamily ℓ := Or.inl rfl
  have hsub : shortWords ℓ ⊆ ↑(T Set.univ) := by
    intro w hw
    by_contra hwT
    have hTT := hT _ huniv
    have hmem : (Set.univ : Set (List Bool)) \ {w} ∈ punctureShortWordsFamily ℓ :=
      Or.inr ⟨w, mem_shortWords_iff.1 hw, rfl⟩
    have := hTT.2 _ hmem (fun x hx => ⟨Set.mem_univ _, fun h => hwT (by rw [Set.mem_singleton_iff] at h; rw [← h]; exact hx)⟩)
      Set.diff_subset
    have h2 : w ∈ (Set.univ : Set (List Bool)) := Set.mem_univ _
    rw [← this] at h2
    simp at h2
  have hcard : 2 ^ ℓ - 1 ≤ (T Set.univ).card := by
    rw [← shortWords_ncard]
    exact Set.ncard_le_ncard hsub (Finset.finite_toSet _) |>.trans_eq (by simp)
  calc ((2 ^ ℓ - 1 : ℕ) : ℕ∞) ≤ ((T Set.univ).card : ℕ∞) := by exact_mod_cast hcard
    _ ≤ assignmentSize _ T := le_iSup₂ (f := fun L (_ : L ∈ punctureShortWordsFamily ℓ) =>
        ((T L).card : ℕ∞)) Set.univ huniv

theorem punctureShortWordsFamily_core (ℓ : ℕ) :
    Generic.subclassCore (punctureShortWordsFamily ℓ) = Set.univ \ shortWords ℓ := by
  ext x
  simp only [Generic.subclassCore, Set.mem_setOf_eq, Set.mem_diff, Set.mem_univ, true_and,
    mem_shortWords_iff]
  constructor
  · intro h hx
    have := h (Set.univ \ {x}) (Or.inr ⟨x, hx, rfl⟩)
    simp at this
  · intro h L hL
    rcases hL with rfl | ⟨w, hw, rfl⟩
    · trivial
    · refine ⟨trivial, fun hxw => h ?_⟩
      rw [Set.mem_singleton_iff] at hxw
      rw [hxw]; exact hw

theorem punctureShortWordsFamily_core_infinite (ℓ : ℕ) :
    (Generic.subclassCore (punctureShortWordsFamily ℓ)).Infinite := by
  rw [punctureShortWordsFamily_core]
  exact Set.infinite_univ.diff (shortWords_finite ℓ)

theorem punctureShortWordsFamily_cgtd (ℓ : ℕ) : CGTD (punctureShortWordsFamily ℓ) = 0 :=
  cgtd_eq_zero_of_core_infinite (punctureShortWordsFamily_core_infinite ℓ)

theorem punctureShortWordsFamily_uniformAt_zero (ℓ : ℕ) :
    UniformlyGeneratableAt (punctureShortWordsFamily ℓ) 0 :=
  uniformAt_zero_of_core_infinite (punctureShortWordsFamily_core_infinite ℓ)

/-! ## Part (i) -/

theorem regular_lower_bound :
    ∃ k : ℕ, ∀ ℓ n : ℕ, 1 ≤ ℓ → 1 ≤ n → ∃ F : Finset (Set (List Bool)),
      F.card = 2 ^ ℓ ∧
      (∀ L ∈ F, L.Infinite ∧ ComplexityBarriers.Blocks.DFAAtMost (k * ℓ * n) L) ∧
      ¬ UniformlyGeneratableAt (↑F : Set (Set (List Bool))) (2 ^ (n ^ F.card)) ∧
      CGTD (↑F : Set (Set (List Bool))) = 1 := by
  obtain ⟨k, hk⟩ := (ComplexityBarriers.Results.theorem_4_1).2
  refine ⟨k, fun ℓ n hℓ hn => ?_⟩
  obtain ⟨F, hcard, hF, hnot⟩ := hk ℓ n hℓ hn
  have hUUS : Generic.UUS (↑F : Set (Set (List Bool))) := fun L hL => (hF L hL).1
  have hnotU : ¬ UniformlyGeneratableAt (↑F : Set (Set (List Bool))) (2 ^ (n ^ F.card)) := by
    rw [uniformlyGeneratableAt_iff_mGeneratable_proof hUUS]
    exact hnot
  refine ⟨F, hcard, fun L hL => ⟨(hF L hL).1, (hF L hL).2.1⟩, hnotU, ?_⟩
  have hfin := (finite_dimensions hUUS F.finite_toSet).2
  have hcore : (Generic.subclassCore (↑F : Set (Set (List Bool)))).Finite := by
    by_contra hinf
    exact hnotU ((uniformAt_zero_of_core_infinite hinf).mono (Nat.zero_le _))
  exact (hfin hcore).2.2.2

theorem regular_tellTale_family (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ∃ F : Finset (Set (List Bool)),
      F.card = 2 ^ ℓ ∧
      (∀ L ∈ F, L.Infinite ∧ ComplexityBarriers.Blocks.DFAAtMost (ℓ + 1) L) ∧
      ITD (↑F : Set (Set (List Bool))) ≤ NCTDPlus (↑F : Set (Set (List Bool))) ∧
      ((F.card - 1 : ℕ) : ℕ∞) ≤ ITD (↑F : Set (Set (List Bool))) ∧
      CGTD (↑F : Set (Set (List Bool))) = 0 ∧
      UniformlyGeneratableAt (↑F : Set (Set (List Bool))) 0 := by
  have hfin : (punctureShortWordsFamily ℓ).Finite := by
    apply Set.finite_of_ncard_ne_zero
    rw [punctureShortWordsFamily_ncard]
    positivity
  refine ⟨hfin.toFinset, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ hfin, punctureShortWordsFamily_ncard]
  · intro L hL
    exact punctureShortWordsFamily_regular ℓ L (hfin.mem_toFinset.1 hL)
  · rw [Set.Finite.coe_toFinset]
    exact itd_le_nctdPlus _
  · rw [Set.Finite.coe_toFinset, ← Set.ncard_eq_toFinset_card _ hfin,
      punctureShortWordsFamily_ncard]
    exact punctureShortWordsFamily_itd ℓ
  · rw [Set.Finite.coe_toFinset]
    exact punctureShortWordsFamily_cgtd ℓ
  · rw [Set.Finite.coe_toFinset]
    exact punctureShortWordsFamily_uniformAt_zero ℓ

end GenLimit.StableCertifiableGeneration
