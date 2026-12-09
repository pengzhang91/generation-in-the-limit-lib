import GenLimit.Paper35_SpaceEfficientGeneration.Proofs.Automata

/-!
# P35 proofs: the languages of the `INDEX_n` reduction

Blueprint ids `E1`–`E14`: encodings, blocks, the explicit automaton for
`Base(i, q)` with `2p + ℓ + 4 ≤ 2p + ℓ + 5` states, and the symmetric
difference of two targets (Appendix D).
-/

namespace GenLimit.SpaceEfficientGeneration.Proofs

open GenLimit.SpaceEfficientGeneration
open scoped symmDiff

universe u

variable (κ : ℕ) [NeZero κ]

/-- E1. `enc_k(j)` has `p` digits. -/
theorem enc_length (p j : ℕ) : (enc κ p j).length = p := by
  induction p generalizing j with
  | zero => rfl
  | succ p ih => simp [enc, ih]

/-- E2. Distinct numbers below `κ^p` have distinct encodings. -/
theorem enc_injective {p j j' : ℕ} (hj : j < κ ^ p) (hj' : j' < κ ^ p)
    (h : enc κ p j = enc κ p j') : j = j' := by
  have hκ : 0 < κ := Nat.pos_of_neZero κ
  induction p generalizing j j' with
  | zero => simp at hj hj'; omega
  | succ p ih =>
    simp only [enc] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by rw [enc_length, enc_length])
    rw [pow_succ] at hj hj'
    have hq : j / κ = j' / κ :=
      ih ((Nat.div_lt_iff_lt_mul hκ).mpr hj) ((Nat.div_lt_iff_lt_mul hκ).mpr hj') h1
    have hr : j % κ = j' % κ := by
      have h3 : digit κ j = digit κ j' := by simpa using h2
      simpa [digit, Fin.ext_iff] using h3
    rw [← Nat.div_add_mod j κ, ← Nat.div_add_mod j' κ, hq, hr]

/-- E3. Every block has exactly `κ^ℓ` strings. -/
theorem blockLanguage_encard (p ℓ j : ℕ) :
    (blockLanguage κ p ℓ j).encard = ((κ ^ ℓ : ℕ) : ℕ∞) := by
  have himg : blockLanguage κ p ℓ j =
      (fun u => (1 : Fin κ) :: (enc κ p j ++ u)) '' {u | u.length = ℓ} := by
    ext x
    simp only [blockLanguage, Set.mem_setOf_eq, Set.mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩
  have hinj : Function.Injective (fun u : List (Fin κ) => (1 : Fin κ) :: (enc κ p j ++ u)) := by
    intro u v h
    simpa using h
  rw [himg, hinj.encard_image, encard_length_eq, Fintype.card_fin]

/-- E4. Blocks are code strings. -/
theorem blockLanguage_subset_codeStrings (p ℓ j : ℕ) :
    blockLanguage κ p ℓ j ⊆ codeStrings κ p ℓ := by
  rintro x ⟨u, hu, rfl⟩
  exact ⟨enc κ p j ++ u, by simp [enc_length, hu], rfl⟩

/-- E5. Blocks with distinct indices below `κ^p` are disjoint. -/
theorem blockLanguage_disjoint {p ℓ j j' : ℕ} (hj : j < κ ^ p) (hj' : j' < κ ^ p)
    (hne : j ≠ j') : Disjoint (blockLanguage κ p ℓ j) (blockLanguage κ p ℓ j') := by
  rw [Set.disjoint_left]
  rintro x ⟨u, hu, rfl⟩ ⟨v, hv, hx⟩
  have h1 : enc κ p j ++ u = enc κ p j' ++ v := List.cons_injective hx
  obtain ⟨h2, -⟩ := List.append_inj h1 (by rw [enc_length, enc_length])
  exact hne (enc_injective κ hj hj' h2)

/-- E6. There are finitely many code strings. -/
theorem codeStrings_finite (p ℓ : ℕ) : (codeStrings κ p ℓ).Finite := by
  refine (shortStrings_finite (Fin κ) (1 + p + ℓ)).subset ?_
  rintro x ⟨v, hv, rfl⟩
  simp only [shortStrings, Set.mem_setOf_eq, List.length_cons, hv]
  omega

/-- E7. Strings starting with `0` are not code strings (`κ ≥ 2`). -/
theorem zeroStrings_disjoint_codeStrings (hκ : 1 < κ) (p ℓ : ℕ) :
    Disjoint (zeroStrings κ) (codeStrings κ p ℓ) := by
  rw [Set.disjoint_left]
  rintro x ⟨u, rfl⟩ ⟨v, -, h⟩
  have h01 : (0 : Fin κ) = 1 := (List.cons_eq_cons.mp h).1
  rw [Fin.ext_iff, Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt hκ] at h01
  exact absurd h01 (by norm_num)

omit [NeZero κ] in
/-- E8. `map(i, q) < κ n ≤ κ^p`. -/
theorem indexMap_lt_pow {n p i q : ℕ} (hp : 1 ≤ p) (hnp : n ≤ κ ^ (p - 1)) (hi : i < n)
    (hq : q < κ) : indexMap κ i q < κ ^ p := by
  unfold indexMap
  have h1 : (i + 1) * κ ≤ κ ^ (p - 1) * κ := Nat.mul_le_mul_right _ (by omega)
  have h2 : κ ^ (p - 1) * κ = κ ^ p := by
    rw [← pow_succ]; congr 1; omega
  have h3 : (i + 1) * κ = i * κ + κ := by ring
  omega

omit [NeZero κ] in
/-- E9. `map` is injective on `[n] × [κ]`. -/
theorem indexMap_inj {i i' q q' : ℕ} (hq : q < κ) (hq' : q' < κ)
    (h : indexMap κ i q = indexMap κ i' q') : i = i' ∧ q = q' := by
  unfold indexMap at h
  have hκ : 0 < κ := by omega
  have hqq : q = q' := by
    have h1 := congrArg (· % κ) h
    simp only at h1
    rw [add_comm, Nat.add_mul_mod_self_right, add_comm, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hq'] at h1
    exact h1
  subst hqq
  refine ⟨?_, rfl⟩
  have h2 : i * κ = i' * κ := by omega
  exact Nat.eq_of_mul_eq_mul_right hκ h2

/-- E10. The automaton for `{0 ∘ u} ∪ ({1 ∘ v : |v| = p + ℓ} \ {1 ∘ c ∘ u : |u| = ℓ})`
for a code `c` of length `p`: states `start, accept-all, dead` (`Fin 3`),
`p` matching states and `p + ℓ + 1` counting states. -/
def baseDFA (p ℓ : ℕ) (c : List (Fin κ)) : DFA (Fin κ) (Fin 3 ⊕ Fin p ⊕ Fin (p + ℓ + 1)) where
  step q a :=
    match q with
    | Sum.inl z =>
        if z = 0 then
          (if a = 0 then Sum.inl 1
            else if a = 1 then
              (if h : 0 < p then Sum.inr (Sum.inl ⟨0, h⟩) else Sum.inl 2)
            else Sum.inl 2)
        else z |> Sum.inl
    | Sum.inr (Sum.inl j) =>
        if a = c.getD j.val 0 then
          (if h : j.val + 1 < p then Sum.inr (Sum.inl ⟨j.val + 1, h⟩) else Sum.inl 2)
        else Sum.inr (Sum.inr ⟨j.val + 1, by omega⟩)
    | Sum.inr (Sum.inr i) =>
        if h : i.val < p + ℓ then Sum.inr (Sum.inr ⟨i.val + 1, by omega⟩) else Sum.inl 2
  start := Sum.inl 0
  accept := {q | q = Sum.inl 1 ∨ q = Sum.inr (Sum.inr ⟨p + ℓ, by omega⟩)}

section BaseDFA

variable {κ}

theorem baseDFA_inl_fixed {p ℓ : ℕ} {c : List (Fin κ)} (z : Fin 3) (hz : z ≠ 0) (w : List (Fin κ)) :
    (baseDFA κ p ℓ c).evalFrom (Sum.inl z) w = Sum.inl z := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change (baseDFA κ p ℓ c).evalFrom ((baseDFA κ p ℓ c).step (Sum.inl z) a) w = _
    have : (baseDFA κ p ℓ c).step (Sum.inl z) a = Sum.inl z := by
      simp [baseDFA, hz]
    rw [this, ih]

theorem baseDFA_two_not_accept {p ℓ : ℕ} {c : List (Fin κ)} :
    (Sum.inl 2 : Fin 3 ⊕ Fin p ⊕ Fin (p + ℓ + 1)) ∉ (baseDFA κ p ℓ c).accept := by
  simp [baseDFA]

theorem baseDFA_count {p ℓ : ℕ} {c : List (Fin κ)} (i : Fin (p + ℓ + 1)) (w : List (Fin κ)) :
    (baseDFA κ p ℓ c).evalFrom (Sum.inr (Sum.inr i)) w ∈ (baseDFA κ p ℓ c).accept ↔
      i.val + w.length = p + ℓ := by
  induction w generalizing i with
  | nil =>
    show (Sum.inr (Sum.inr i) : Fin 3 ⊕ Fin p ⊕ Fin (p + ℓ + 1)) ∈ (baseDFA κ p ℓ c).accept ↔ _
    simp only [baseDFA, Set.mem_setOf_eq, reduceCtorEq, false_or, Sum.inr.injEq, Fin.ext_iff,
      List.length_nil, Nat.add_zero]
  | cons a w ih =>
    change (baseDFA κ p ℓ c).evalFrom ((baseDFA κ p ℓ c).step (Sum.inr (Sum.inr i)) a) w ∈ _ ↔ _
    by_cases h : i.val < p + ℓ
    · have hs : (baseDFA κ p ℓ c).step (Sum.inr (Sum.inr i)) a =
          Sum.inr (Sum.inr ⟨i.val + 1, by omega⟩) := by
        simp [baseDFA, h]
      rw [hs, ih]
      simp only [List.length_cons]
      omega
    · have hs : (baseDFA κ p ℓ c).step (Sum.inr (Sum.inr i)) a = Sum.inl 2 := by
        simp [baseDFA, h]
      rw [hs, baseDFA_inl_fixed 2 (by decide)]
      simp only [List.length_cons]
      have hi := i.isLt
      constructor
      · intro h'; exact absurd h' baseDFA_two_not_accept
      · intro h'; omega

theorem baseDFA_match {p ℓ : ℕ} {c : List (Fin κ)} (hc : c.length = p) (j : Fin p)
    (w : List (Fin κ)) :
    (baseDFA κ p ℓ c).evalFrom (Sum.inr (Sum.inl j)) w ∈ (baseDFA κ p ℓ c).accept ↔
      w.length = p + ℓ - j.val ∧ ¬ (c.drop j.val <+: w) := by
  induction w generalizing j with
  | nil =>
    have hj := j.isLt
    simp only [DFA.evalFrom_nil, List.length_nil]
    constructor
    · intro h; simp [baseDFA] at h
    · intro h; omega
  | cons a w ih =>
    have hj := j.isLt
    have hjc : j.val < c.length := by omega
    have hdrop : c.drop j.val = c[j.val] :: c.drop (j.val + 1) := List.drop_eq_getElem_cons hjc
    have hget : c.getD j.val 0 = c[j.val] := by simp [hjc]
    change (baseDFA κ p ℓ c).evalFrom ((baseDFA κ p ℓ c).step (Sum.inr (Sum.inl j)) a) w ∈ _ ↔ _
    rw [hdrop, List.cons_prefix_cons, List.length_cons]
    by_cases ha : a = c[j.val]
    · by_cases hj1 : j.val + 1 < p
      · have hs : (baseDFA κ p ℓ c).step (Sum.inr (Sum.inl j)) a =
            Sum.inr (Sum.inl ⟨j.val + 1, hj1⟩) := by
          simp [baseDFA, hjc, ha, hj1]
        rw [hs, ih]
        simp only [ha, true_and]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      · have hs : (baseDFA κ p ℓ c).step (Sum.inr (Sum.inl j)) a = Sum.inl 2 := by
          simp [baseDFA, hjc, ha, hj1]
        rw [hs, baseDFA_inl_fixed 2 (by decide)]
        have hnil : c.drop (j.val + 1) = [] := List.drop_eq_nil_of_le (by omega)
        simp only [ha, hnil, List.nil_prefix, and_true, not_true_eq_false, and_false, iff_false]
        exact baseDFA_two_not_accept
    · have hs : (baseDFA κ p ℓ c).step (Sum.inr (Sum.inl j)) a =
          Sum.inr (Sum.inr ⟨j.val + 1, by omega⟩) := by
        simp [baseDFA, hjc, ha]
      rw [hs, baseDFA_count]
      have hne : ¬ (c[j.val] = a) := fun h => ha h.symm
      simp only [hne, false_and, not_false_eq_true, and_true]
      omega

/-- The language of `baseDFA` for any code of length `p`. -/
theorem langOf_baseDFA_code (hκ : 1 < κ) {p ℓ : ℕ} {c : List (Fin κ)} (hc : c.length = p) :
    langOf (baseDFA κ p ℓ c) =
      zeroStrings κ ∪ (codeStrings κ p ℓ \ {x | ∃ u : List (Fin κ), u.length = ℓ ∧ x = 1 :: (c ++ u)}) := by
  have h01 : (0 : Fin κ) ≠ 1 := by
    rw [Ne, Fin.ext_iff, Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt hκ]; norm_num
  ext x
  change (baseDFA κ p ℓ c).evalFrom (Sum.inl 0) x ∈ (baseDFA κ p ℓ c).accept ↔ _
  simp only [Set.mem_union, Set.mem_diff, Set.mem_setOf_eq, zeroStrings, codeStrings]
  cases x with
  | nil => simp [baseDFA]
  | cons a w =>
    change (baseDFA κ p ℓ c).evalFrom ((baseDFA κ p ℓ c).step (Sum.inl 0) a) w ∈ _ ↔ _
    by_cases ha0 : a = 0
    · subst ha0
      have hs : (baseDFA κ p ℓ c).step (Sum.inl 0) 0 = Sum.inl 1 := by simp [baseDFA]
      rw [hs, baseDFA_inl_fixed 1 (by decide)]
      simp [baseDFA]
    · have hz : ¬ ∃ u, a :: w = (0 : Fin κ) :: u := by
        rintro ⟨u, hu⟩; exact ha0 (List.cons_eq_cons.mp hu).1
      by_cases ha1 : a = 1
      · subst ha1
        by_cases hp : 0 < p
        · have hs : (baseDFA κ p ℓ c).step (Sum.inl 0) 1 = Sum.inr (Sum.inl ⟨0, hp⟩) := by
            simp [baseDFA, h01.symm, hp]
          rw [hs, baseDFA_match hc]
          simp only [List.drop_zero, Nat.sub_zero, hz, false_or]
          constructor
          · rintro ⟨hlen, hpre⟩
            refine ⟨⟨w, hlen, rfl⟩, ?_⟩
            rintro ⟨u, hu, hw⟩
            exact hpre ⟨u, (List.cons_eq_cons.mp hw).2.symm⟩
          · rintro ⟨⟨v, hv, hw⟩, hnot⟩
            have hwv : w = v := (List.cons_eq_cons.mp hw).2
            subst hwv
            refine ⟨hv, ?_⟩
            rintro ⟨u, hu⟩
            apply hnot
            refine ⟨u, ?_, by rw [hu]⟩
            have := congrArg List.length hu
            simp only [List.length_append] at this
            omega
        · have hs : (baseDFA κ p ℓ c).step (Sum.inl 0) 1 = Sum.inl 2 := by
            simp [baseDFA, h01.symm, hp]
          rw [hs, baseDFA_inl_fixed 2 (by decide)]
          simp only [hz, false_or]
          have hc0 : c = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hc0
          constructor
          · intro h; exact absurd h baseDFA_two_not_accept
          · rintro ⟨⟨v, hv, hw⟩, hnot⟩
            exact absurd ⟨v, by omega, by simpa using hw⟩ hnot
      · have hs : (baseDFA κ p ℓ c).step (Sum.inl 0) a = Sum.inl 2 := by
          simp [baseDFA, ha0, ha1]
        rw [hs, baseDFA_inl_fixed 2 (by decide)]
        simp only [hz, false_or]
        constructor
        · intro h; exact absurd h baseDFA_two_not_accept
        · rintro ⟨⟨v, -, hw⟩, -⟩
          exact absurd (List.cons_eq_cons.mp hw).1 ha1

end BaseDFA

/-- E11. The language of `baseDFA` for the code of `map(i, q)` is
`Base(i, q)`. -/
theorem langOf_baseDFA (hκ : 1 < κ) (p ℓ i q : ℕ) :
    langOf (baseDFA κ p ℓ (enc κ p (indexMap κ i q))) = baseLanguage κ p ℓ i q := by
  rw [langOf_baseDFA_code hκ (enc_length κ p _)]
  rfl

/-- E12. p. 12 and Figure 1: `Base(i, q) ∈ C_{2p+ℓ+5, κ}`. -/
theorem baseLanguage_mem_dfaClass (hκ : 1 < κ) (p ℓ i q : ℕ) :
    baseLanguage κ p ℓ i q ∈ dfaClass (Fin κ) (2 * p + ℓ + 5) := by
  classical
  let e := Fintype.equivFin (Fin 3 ⊕ Fin p ⊕ Fin (p + ℓ + 1))
  have hcard : Fintype.card (Fin 3 ⊕ Fin p ⊕ Fin (p + ℓ + 1)) = 2 * p + ℓ + 4 := by
    simp only [Fintype.card_sum, Fintype.card_fin]; ring
  refine ⟨Fintype.card (Fin 3 ⊕ Fin p ⊕ Fin (p + ℓ + 1)), by omega,
    DFA.reindex e (baseDFA κ p ℓ (enc κ p (indexMap κ i q))), ?_⟩
  simp only [langOf, DFA.accepts_reindex]
  exact langOf_baseDFA κ hκ p ℓ i q

section Pattern

variable {α : Type u} [DecidableEq α]

/-- One pattern position: `none` matches every symbol, `some a` matches `a`. -/
def PatOK (o : Option α) (a : α) : Prop := o = none ∨ o = some a

/-- A DFA for the strings that follow the pattern `P` position by position:
states `0, …, |P|` count the matched positions and `|P| + 1` is dead. -/
def patternDFA (P : List (Option α)) : DFA α (Fin (P.length + 2)) where
  step q a :=
    if P[q.val]? = some none ∨ P[q.val]? = some (some a) then
      ⟨min (q.val + 1) (P.length + 1), by omega⟩
    else ⟨P.length + 1, by omega⟩
  start := ⟨0, by omega⟩
  accept := {q | q.val = P.length}

theorem patternDFA_dead (P : List (Option α)) (w : List α) :
    (patternDFA P).evalFrom ⟨P.length + 1, by omega⟩ w = ⟨P.length + 1, by omega⟩ := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change (patternDFA P).evalFrom ((patternDFA P).step _ a) w = _
    have : (patternDFA P).step ⟨P.length + 1, by omega⟩ a = ⟨P.length + 1, by omega⟩ := by
      dsimp only [patternDFA]
      split_ifs
      · exact Fin.ext (by show min (P.length + 1 + 1) (P.length + 1) = P.length + 1; omega)
      · rfl
    rw [this, ih]

theorem patternDFA_evalFrom (P : List (Option α)) (w : List α) (i : ℕ) (hi : i < P.length + 2) :
    (patternDFA P).evalFrom ⟨i, hi⟩ w ∈ (patternDFA P).accept ↔
      i ≤ P.length ∧ List.Forall₂ PatOK (P.drop i) w := by
  induction w generalizing i with
  | nil =>
    show i = P.length ↔ _
    rw [List.forall₂_nil_right_iff, List.drop_eq_nil_iff]
    omega
  | cons a w ih =>
    change (patternDFA P).evalFrom ((patternDFA P).step ⟨i, hi⟩ a) w ∈ _ ↔ _
    by_cases hlt : i < P.length
    · rw [List.drop_eq_getElem_cons hlt, List.forall₂_cons]
      have hget : P[i]? = some P[i] := List.getElem?_eq_getElem hlt
      by_cases hok : PatOK P[i] a
      · have hstep : (patternDFA P).step ⟨i, hi⟩ a = ⟨i + 1, by omega⟩ := by
          dsimp only [patternDFA]
          rw [if_pos]
          · exact Fin.ext (by show min (i + 1) (P.length + 1) = i + 1; omega)
          · rw [hget]
            rcases hok with h | h
            · left; rw [h]
            · right; rw [h]
        rw [hstep, ih]
        constructor
        · rintro ⟨-, h⟩
          exact ⟨by omega, hok, h⟩
        · rintro ⟨-, -, h⟩
          exact ⟨by omega, h⟩
      · have hstep : (patternDFA P).step ⟨i, hi⟩ a = ⟨P.length + 1, by omega⟩ := by
          dsimp only [patternDFA]
          rw [if_neg]
          rw [hget]
          intro h
          apply hok
          rcases h with h | h
          · exact Or.inl (Option.some.inj h)
          · exact Or.inr (Option.some.inj h)
        rw [hstep, patternDFA_dead]
        constructor
        · intro h
          have h' : P.length + 1 = P.length := h
          omega
        · rintro ⟨-, h, -⟩
          exact absurd h hok
    · have hstep : (patternDFA P).step ⟨i, hi⟩ a = ⟨P.length + 1, by omega⟩ := by
        dsimp only [patternDFA]
        have hnone : P[i]? = none := List.getElem?_eq_none (by omega)
        rw [if_neg (by rw [hnone]; simp)]
      rw [hstep, patternDFA_dead, List.drop_eq_nil_of_le (by omega)]
      constructor
      · intro h
        have h' : P.length + 1 = P.length := h
        omega
      · rintro ⟨-, h⟩
        cases h

omit [DecidableEq α] in
theorem forall₂_pattern_replicate (ℓ : ℕ) (x : List α) :
    List.Forall₂ PatOK (List.replicate ℓ (none : Option α)) x ↔ x.length = ℓ := by
  induction ℓ generalizing x with
  | zero =>
    rw [List.replicate_zero, List.forall₂_nil_left_iff, List.length_eq_zero_iff]
  | succ ℓ ih =>
    cases x with
    | nil => simp
    | cons b x =>
      rw [List.replicate_succ, List.forall₂_cons, ih]
      simp [PatOK]

omit [DecidableEq α] in
theorem forall₂_pattern_code (c : List α) (ℓ : ℕ) (x : List α) :
    List.Forall₂ PatOK (c.map some ++ List.replicate ℓ none) x ↔
      ∃ u : List α, u.length = ℓ ∧ x = c ++ u := by
  induction c generalizing x with
  | nil =>
    rw [List.map_nil, List.nil_append, forall₂_pattern_replicate]
    constructor
    · intro h
      exact ⟨x, h, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact hu
  | cons a c ih =>
    cases x with
    | nil =>
      simp
    | cons b x =>
      rw [List.map_cons, List.cons_append, List.forall₂_cons, ih]
      constructor
      · rintro ⟨h | h, u, hu, rfl⟩
        · cases h
        · refine ⟨u, hu, ?_⟩
          rw [← Option.some.inj h]
          rfl
      · rintro ⟨u, hu, h⟩
        rw [List.cons_append, List.cons.injEq] at h
        exact ⟨Or.inr (by rw [h.1]), u, hu, h.2⟩

end Pattern

/-- E13. A block is recognized by a DFA with `p + ℓ + 3` states. -/
theorem blockLanguage_mem_dfaClass (_hκ : 1 < κ) (p ℓ j : ℕ) :
    blockLanguage κ p ℓ j ∈ dfaClass (Fin κ) (p + ℓ + 3) := by
  let P : List (Option (Fin κ)) := some 1 :: ((enc κ p j).map some ++ List.replicate ℓ none)
  have hlen : P.length = p + ℓ + 1 := by
    simp only [P, List.length_cons, List.length_append, List.length_map, List.length_replicate,
      enc_length]
  refine ⟨P.length + 2, by omega, patternDFA P, ?_⟩
  ext x
  show (patternDFA P).evalFrom ⟨0, by omega⟩ x ∈ (patternDFA P).accept ↔ _
  rw [patternDFA_evalFrom, List.drop_zero]
  cases x with
  | nil =>
    constructor
    · rintro ⟨-, h⟩
      have h' := List.forall₂_nil_right_iff.mp h
      simp [P] at h'
    · rintro ⟨u, -, h⟩
      cases h
  | cons b x =>
    rw [List.forall₂_cons, forall₂_pattern_code]
    constructor
    · rintro ⟨-, h | h, u, hu, rfl⟩
      · cases h
      · refine ⟨u, hu, ?_⟩
        rw [← Option.some.inj h]
    · rintro ⟨u, hu, h⟩
      rw [List.cons.injEq] at h
      exact ⟨by omega, Or.inr (by rw [h.1]), u, hu, h.2⟩

/-- E14. Appendix D: `|Base(i, q) △ Base(i, q')| = 2κ^ℓ` for `q ≠ q'`. -/
theorem baseLanguage_symmDiff_encard (hκ : 1 < κ) {n p ℓ i q q' : ℕ} (hp : 1 ≤ p)
    (hnp : n ≤ κ ^ (p - 1)) (hi : i < n) (hq : q < κ) (hq' : q' < κ) (hne : q ≠ q') :
    (baseLanguage κ p ℓ i q ∆ baseLanguage κ p ℓ i q').encard = ((2 * κ ^ ℓ : ℕ) : ℕ∞) := by
  have hκ0 : 0 < κ := by omega
  set b := blockLanguage κ p ℓ (indexMap κ i q) with hbdef
  set b' := blockLanguage κ p ℓ (indexMap κ i q') with hb'def
  have hb := blockLanguage_subset_codeStrings κ p ℓ (indexMap κ i q)
  have hb' := blockLanguage_subset_codeStrings κ p ℓ (indexMap κ i q')
  have hdis : Disjoint b b' :=
    blockLanguage_disjoint κ (indexMap_lt_pow κ hp hnp hi hq) (indexMap_lt_pow κ hp hnp hi hq')
      (fun h => hne (indexMap_inj κ hq hq' h).2)
  have hZC := zeroStrings_disjoint_codeStrings κ hκ p ℓ
  have heq : baseLanguage κ p ℓ i q ∆ baseLanguage κ p ℓ i q' = b ∪ b' := by
    ext x
    have f1 : x ∈ b → x ∈ codeStrings κ p ℓ := fun h => hb h
    have f2 : x ∈ b' → x ∈ codeStrings κ p ℓ := fun h => hb' h
    have f3 : x ∈ b → x ∉ b' := fun h => Set.disjoint_left.mp hdis h
    have f4 : x ∈ zeroStrings κ → x ∉ codeStrings κ p ℓ := fun h => Set.disjoint_left.mp hZC h
    simp only [baseLanguage, Set.mem_symmDiff, Set.mem_union, Set.mem_diff, ← hbdef, ← hb'def]
    tauto
  rw [heq, Set.encard_union_eq hdis, hbdef, hb'def, blockLanguage_encard, blockLanguage_encard]
  push_cast
  ring

end GenLimit.SpaceEfficientGeneration.Proofs
