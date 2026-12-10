import GenLimit.Paper48_BeyondAdversarialGeneration.Bridges

/-!
# Beyond adversarial generation: non-vacuity probes

Small facts, proved outright, checking that the paper-local definitions are
neither vacuous nor trivially satisfied:
* the rank coding of Theorem 3.5 lists `p₀, p₁, m₀, p₂, m₁` in the paper's
  order, and agrees with "length first, then `0 < 1 < #`" on short strings;
* on `ℕ` with the natural order the induced enumeration of `ℕ` is the
  identity;
* a generator can be correct with repetition at every time while failing the
  no-repetition condition at infinitely many times;
* the output on the empty history is ignored by the no-repetition condition;
* positive instances of neutral, active and adversarial generation and of
  active identification;
* Theorem 5.1's lower bound for `k = 2`: `{L₀, L₁}` is not neutrally
  `1`-generatable, even with repetition.
-/

namespace GenLimit.BeyondAdversarialGeneration.Probes

open GenLimit.BeyondAdversarialGeneration GenLimit.BeyondAdversarialGeneration.Results
open GenLimit.BeyondAdversarialGeneration.Bridges

/-! ## The rank coding of Theorem 3.5 -/

/-- Shortlex with `0 < 1 < #` on the strings of length at most one:
`"" < "0" < "1" < "#"`. -/
theorem hashCode_short :
    hashCode ([], false) = 1 ∧ hashCode ([false], false) = 3 ∧
      hashCode ([true], false) = 4 ∧ hashCode ([], true) = 5 := by
  decide

/-- Length two: `"00" < "01" < "0#" < "10"`, interleaving words with and
without `#`. -/
theorem hashCode_length_two :
    hashCode ([false, false], false) < hashCode ([false, true], false) ∧
      hashCode ([false, true], false) < hashCode ([false], true) ∧
      hashCode ([false], true) < hashCode ([true, false], false) := by
  decide

/-- The neutral enumeration `p₀, p₁, m₀, p₂, m₁` of `L_α` for `α = 000…`
(p. 11) is increasing in rank. -/
theorem hashCode_enumeration_order :
    let a : ℕ → Bool := fun _ => false
    hashCode (bitPrefix a 0, false) < hashCode (bitPrefix a 1, false) ∧
      hashCode (bitPrefix a 1, false) < hashCode (bitPrefix a 0, true) ∧
      hashCode (bitPrefix a 0, true) < hashCode (bitPrefix a 2, false) ∧
      hashCode (bitPrefix a 2, false) < hashCode (bitPrefix a 1, true) := by
  decide

/-! ## The induced enumeration of `ℕ` -/

theorem isOrderedEnumeration_univ_id :
    IsOrderedEnumeration natOrder id (Set.univ : Set ℕ) :=
  ⟨⟨Function.injective_id, Set.range_id⟩, strictMono_id⟩

/-- On `ℕ` with the natural order, the only induced enumeration of `ℕ` is
the identity. -/
theorem isOrderedEnumeration_univ_eq_id {x : ℕ → ℕ}
    (hx : IsOrderedEnumeration natOrder x (Set.univ : Set ℕ)) : x = id := by
  have hmono : StrictMono x := hx.2
  refine (StrictMono.range_inj hmono strictMono_id).mp ?_
  rw [hx.1.2, Set.range_id]

/-! ## Repetition matters at the level of a single generator -/

/-- Outputs `t + (t mod 2)`: `0, 2, 2, 4, 4, …`. -/
def evenGenerator : Generic.Generator ℕ := fun t _ => t + t % 2

/-- `evenGenerator` neutrally `0`-generates `{ℕ}` with repetition, but does not
neutrally generate it in the limit without repetition. -/
theorem evenGenerator_R_not_NR :
    NeutrallyKGenerates .R natOrder 0 evenGenerator {Set.univ} ∧
      ¬ NeutrallyGenerates .NR natOrder evenGenerator {Set.univ} := by
  constructor
  · intro L hL x hx t _
    rw [Set.mem_singleton_iff] at hL
    subst hL
    obtain rfl := isOrderedEnumeration_univ_eq_id hx
    refine ⟨Set.mem_univ _, fun hmem => ?_⟩
    obtain ⟨s, hs, hseq⟩ := Generic.mem_sample_iff.mp hmem
    simp only [Generic.output, evenGenerator, id] at hseq
    omega
  · intro h
    obtain ⟨T, hT⟩ := h Set.univ rfl id isOrderedEnumeration_univ_id
    have h2 := (hT (2 * T + 2) (by omega)).2 (2 * T + 1) (by omega) (by omega)
    apply h2
    simp only [Generic.output, evenGenerator]
    omega

/-- Outputs `1` on the empty history and `t` at every time `t ≥ 1`. -/
def shiftGenerator : Generic.Generator ℕ := fun t _ => if t = 0 then 1 else t

/-- The empty-history output (`1`) equals the output at time `1`, yet the
no-repetition condition from time `1` holds: time `0` is not a paper time. -/
theorem shiftGenerator_NR :
    Generic.output shiftGenerator id 0 = Generic.output shiftGenerator id 1 ∧
      NeutrallyKGenerates .NR natOrder 1 shiftGenerator {Set.univ} := by
  refine ⟨rfl, ?_⟩
  intro L hL x hx t ht
  rw [Set.mem_singleton_iff] at hL
  subst hL
  obtain rfl := isOrderedEnumeration_univ_eq_id hx
  have hout : ∀ s, 0 < s → Generic.output shiftGenerator id s = s := by
    intro s hs
    simp only [Generic.output, shiftGenerator]
    rw [if_neg (by omega)]
  refine ⟨⟨Set.mem_univ _, fun hmem => ?_⟩, fun s hs hst => ?_⟩
  · obtain ⟨s, hs, hseq⟩ := Generic.mem_sample_iff.mp hmem
    rw [hout t (by omega)] at hseq
    simp only [id] at hseq
    omega
  · rw [hout s hs, hout t (by omega)]
    omega

/-! ## Positive instances -/

/-- Output `t` at time `t`. -/
def countGenerator : Generic.Generator ℕ := fun t _ => t

theorem countGenerator_correct (t : ℕ) : CorrectIn .NR countGenerator Set.univ id t := by
  refine ⟨⟨Set.mem_univ _, fun hmem => ?_⟩, fun s _ hst heq => ?_⟩
  · obtain ⟨s, hs, hseq⟩ := Generic.mem_sample_iff.mp hmem
    simp only [Generic.output, countGenerator, id] at hseq
    omega
  · simp only [Generic.output, countGenerator] at heq
    omega

/-- `{ℕ}` is neutrally `0`-generatable without repetition. -/
theorem neutral_univ : NeutrallyKGenerates .NR natOrder 0 countGenerator {Set.univ} := by
  intro L hL x hx t _
  rw [Set.mem_singleton_iff] at hL
  subst hL
  obtain rfl := isOrderedEnumeration_univ_eq_id hx
  exact countGenerator_correct t

/-- `{ℕ}` is actively `0`-generatable without repetition. -/
theorem active_univ : ActivelyKGenerates .NR 0 countGenerator {Set.univ} := by
  intro L hL
  rw [Set.mem_singleton_iff] at hL
  subst hL
  exact ⟨id, isOrderedEnumeration_univ_id.1, fun t _ => countGenerator_correct t⟩

/-- Output one more than the largest example seen. -/
def supGenerator : Generic.Generator ℕ := fun _ xs => Finset.univ.sup xs + 1

/-- `{ℕ}` is adversarially generatable with repetition by `supGenerator`. -/
theorem adversarial_univ : AdversariallyGenerates .R supGenerator {Set.univ} := by
  intro L hL x _
  rw [Set.mem_singleton_iff] at hL
  subst hL
  refine ⟨0, fun t _ => ⟨Set.mem_univ _, fun hmem => ?_⟩⟩
  obtain ⟨s, hs, hseq⟩ := Generic.mem_sample_iff.mp hmem
  have hle : x s ≤ Finset.univ.sup (fun i : Fin t => x i) :=
    Finset.le_sup (f := fun i : Fin t => x i) (Finset.mem_univ ⟨s, hs⟩)
  simp only [Generic.output, supGenerator] at hseq
  omega

/-- A constant family is actively `0`-identified by the constant index `0`. -/
theorem identify_constant :
    ActivelyKIdentifies (fun _ => (Set.univ : Set ℕ)) 0 (fun _ _ => 0) :=
  fun _ => ⟨id, isOrderedEnumeration_univ_id.1, fun _ _ => rfl⟩

/-! ## Theorem 5.1 at `k = 2` -/

theorem tailEven_two_infinite : (tailEven 2).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => 2 * m + 2) ?_ ?_
  · intro a b h
    simp only at h
    omega
  · intro m
    show 2 * m + 2 ∈ tailEven 2
    right
    exact ⟨by omega, ⟨m, by omega⟩⟩

theorem tailOdd_two_infinite : (tailOdd 2).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => 2 * m + 3) ?_ ?_
  · intro a b h
    simp only at h
    omega
  · intro m
    show 2 * m + 3 ∈ tailOdd 2
    right
    exact ⟨by omega, ⟨m, by omega⟩⟩

/-- An induced enumeration of a set of positive integers containing `1`
starts with `1`. -/
theorem orderedEnumeration_zero_eq_one {L : Set ℕ} {x : ℕ → ℕ}
    (hx : IsOrderedEnumeration natOrder x L) (h1 : 1 ∈ L) (hpos : ∀ n ∈ L, 1 ≤ n) :
    x 0 = 1 := by
  have hmono : StrictMono x := hx.2
  rw [← hx.1.2] at h1 hpos
  obtain ⟨j, hj⟩ := h1
  have hle : x 0 ≤ x j := hmono.monotone (Nat.zero_le j)
  have hge : 1 ≤ x 0 := hpos (x 0) ⟨0, rfl⟩
  omega

/-- Theorem 5.1's lower bound at `k = 2`: `{L₀, L₁}` with
`L₀ = {1, 2, 4, 6, …}` and `L₁ = {1, 3, 5, …}` is not neutrally
`1`-generatable, even with repetition. -/
theorem twoTail_two_not_neutrallyOneGeneratable :
    ¬ NeutrallyKGeneratable .R natOrder 1 (twoTailClass 2) := by
  rintro ⟨G, hG⟩
  have hpos0 : ∀ n ∈ tailEven 2, 1 ≤ n := by
    intro n hn
    rcases hn with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hpos1 : ∀ n ∈ tailOdd 2, 1 ≤ n := by
    intro n hn
    rcases hn with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hone0 : 1 ∈ tailEven 2 := Or.inl ⟨le_rfl, by norm_num⟩
  have hone1 : 1 ∈ tailOdd 2 := Or.inl ⟨le_rfl, by norm_num⟩
  set x₀ := (KleinbergWei.OrderedLanguage.increasing _ tailEven_two_infinite).enumeration
  set x₁ := (KleinbergWei.OrderedLanguage.increasing _ tailOdd_two_infinite).enumeration
  have hx₀ : IsOrderedEnumeration natOrder x₀ (tailEven 2) :=
    (isOrderedEnumeration_natOrder_iff tailEven_two_infinite x₀).mpr rfl
  have hx₁ : IsOrderedEnumeration natOrder x₁ (tailOdd 2) :=
    (isOrderedEnumeration_natOrder_iff tailOdd_two_infinite x₁).mpr rfl
  have h₀ := hG (tailEven 2) (Or.inl rfl) x₀ hx₀ 1 le_rfl
  have h₁ := hG (tailOdd 2) (Or.inr rfl) x₁ hx₁ 1 le_rfl
  have e₀ := orderedEnumeration_zero_eq_one hx₀ hone0 hpos0
  have e₁ := orderedEnumeration_zero_eq_one hx₁ hone1 hpos1
  have hsame : Generic.output G x₀ 1 = Generic.output G x₁ 1 := by
    simp only [Generic.output]
    congr 1
    funext i
    have hi : (i : ℕ) = 0 := by omega
    rw [hi, e₀, e₁]
  obtain ⟨hmem₀, hfresh₀⟩ := h₀
  obtain ⟨hmem₁, hfresh₁⟩ := h₁
  rw [hsame] at hmem₀ hfresh₀
  set z := Generic.output G x₁ 1
  have hz : z ≠ 1 := by
    intro hz
    apply hfresh₀
    exact Generic.mem_sample_iff.mpr ⟨0, by omega, by rw [e₀, hz]⟩
  rcases hmem₀ with ⟨h, h'⟩ | ⟨h, ⟨a, ha⟩⟩ <;> rcases hmem₁ with ⟨g, g'⟩ | ⟨g, ⟨b, hb⟩⟩ <;> omega


/-! ## Adopted audit probes (independent audit of P48) -/

/-! ## Audit probe: the `k = 0` slice -/

/-- The even numbers. -/
def evens : Set ℕ := {n | Even n}
/-- The odd numbers. -/
def odds : Set ℕ := {n | Odd n}

/-- `{evens, odds}`. -/
def parityClass : Generic.LanguageClass ℕ := {evens, odds}

/-- The even numbers form an infinite set. -/
theorem evens_infinite : evens.Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun m : ℕ => 2 * m)
    (fun a b h => by simp only at h; omega) (fun m => ⟨m, by ring⟩)

/-- The odd numbers form an infinite set. -/
theorem odds_infinite : odds.Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun m : ℕ => 2 * m + 1)
    (fun a b h => by simp only at h; omega) (fun m => ⟨m, rfl⟩)

/-- `{evens, odds}` has the unbounded universal-size property. -/
theorem parityClass_uus : Generic.UUS parityClass := by
  intro L hL
  rcases hL with rfl | hL
  · exact evens_infinite
  · rw [Set.mem_singleton_iff.mp hL]
    exact odds_infinite

/-- Paper level `k = 1`: actively `1`-generatable without repetition (the
repo's remark after Theorem C.2). -/
theorem parityClass_one_NR : ActivelyKGeneratable .NR 1 parityClass :=
  countable_activelyOneGeneratable_NR ((Set.finite_singleton _).insert _).countable
    parityClass_uus

/-- Lean level `k = 0`: not even with repetition, since the output on the
empty history would have to be even and odd. -/
theorem parityClass_not_zero_R : ¬ ActivelyKGeneratable .R 0 parityClass := by
  rintro ⟨G, hG⟩
  obtain ⟨x, -, hx⟩ := hG evens (Or.inl rfl)
  obtain ⟨y, -, hy⟩ := hG odds (Or.inr rfl)
  obtain ⟨h1, -⟩ := hx 0 le_rfl
  obtain ⟨h2, -⟩ := hy 0 le_rfl
  have hsame : Generic.output G x 0 = Generic.output G y 0 := by
    simp only [Generic.output]
    congr 1
    funext i
    exact i.elim0
  rw [hsame] at h1
  exact (Nat.not_even_iff_odd.mpr h2) h1

/-- So Lean's `0`-generation is strictly stronger than the paper's
`1`-generation, the paper's smallest level. -/
theorem zero_level_strictly_stronger :
    ∃ C : Generic.LanguageClass ℕ, Generic.UUS C ∧
      ActivelyKGeneratable .NR 1 C ∧ ¬ ActivelyKGeneratable .R 0 C :=
  ⟨parityClass, parityClass_uus, parityClass_one_NR, parityClass_not_zero_R⟩

/-! ## Audit probe: `UUS` is needed for Theorem 3.4 -/

/-- A finite language has no enumeration (an injective sequence with range `L`). -/
theorem no_enumeration_of_finite {α : Type*} {L : Set α} (hL : L.Finite) (x : ℕ → α) :
    ¬ HallucinationRates.Enumeration x L := by
  rintro ⟨hinj, hP⟩
  have hR : (Set.range x).Infinite := Set.infinite_range_of_injective hinj
  rw [show Set.range x = L from hP] at hR
  exact hR hL

/-- The class consisting of the single finite language `{0}`. -/
def finiteClass : Generic.LanguageClass ℕ := {{0}}

/-- `{{0}}` is neutrally generatable with repetition, vacuously: it has no enumeration. -/
theorem finiteClass_neutral : NeutrallyGeneratable .R natOrder finiteClass := by
  refine ⟨fun _ _ => 0, fun L hL x hx => ?_⟩
  rw [Set.mem_singleton_iff.mp hL] at hx
  exact absurd hx.1 (no_enumeration_of_finite (Set.finite_singleton 0) x)

/-- `{{0}}` is not actively generatable, even with repetition. -/
theorem finiteClass_not_active : ¬ ActivelyGeneratable .R finiteClass := by
  rintro ⟨G, hG⟩
  obtain ⟨x, hx, -⟩ := hG {0} rfl
  exact no_enumeration_of_finite (Set.finite_singleton 0) x hx

/-- Theorem 3.4 without `UUS C` is false. -/
theorem theorem_3_4_needs_uus :
    ¬ ∀ C : Generic.LanguageClass ℕ, NeutrallyGeneratable .R natOrder C →
      ActivelyKGeneratable .NR 1 C := by
  intro h
  exact finiteClass_not_active
    (activelyGeneratable_R_of_NR (activelyGeneratable_of_K (h _ finiteClass_neutral)))

/-! ## Audit probe: the universe of Theorem 3.1 -/

/-- On the empty universe, `UUS ∅` holds but no generator exists (the generator would have to output an element of `Empty`). This is why `[Infinite α]` or a nonempty universe is needed. -/
theorem empty_universe :
    Generic.UUS (∅ : Generic.LanguageClass Empty) ∧
      ¬ ActivelyGeneratable .R (∅ : Generic.LanguageClass Empty) := by
  refine ⟨fun L hL => absurd hL (Set.notMem_empty L), ?_⟩
  rintro ⟨G, -⟩
  exact (G 0 Fin.elim0).elim

/-- On a finite universe every class with `UUS` is empty. -/
theorem uus_empty_of_finite {α : Type*} [Finite α] {C : Generic.LanguageClass α}
    (hU : Generic.UUS C) : C = ∅ :=
  Set.eq_empty_of_forall_notMem fun L hL => hU L hL (Set.toFinite L)

/-! ## Audit probe: the size hypothesis of Equation (9) -/

/-- On one input set `A`, output `{0, …, max A}` (and `∅` on the empty history). -/
def bigH : Generic.Generator (Finset ℕ) := fun t xs =>
  if h : 0 < t then Finset.range ((xs ⟨0, h⟩).sup id + 1) else ∅

/-- Without `(H (k - 1) A).card = k`, Equation (9) fails at `k = 2` for `bigH`:
for the three least `a < b < c` of `M`, the output on `{b, c}` contains `a`. -/
theorem eq9_needs_card :
    ¬ ∃ M : Set ℕ, M.Infinite ∧
      ∀ A : Fin (2 - 1) → Finset ℕ, Function.Injective A →
        (∀ i, (A i).card = 2 ∧ (↑(A i) : Set ℕ) ⊆ M) →
          (↑(bigH (2 - 1) A) : Set ℕ) ∩ M ⊆ ⋃ i, (↑(A i) : Set ℕ) := by
  rintro ⟨M, hM, h⟩
  obtain ⟨a, ha⟩ := hM.nonempty
  obtain ⟨b, hb, hab⟩ := hM.exists_gt a
  obtain ⟨c, hc, hbc⟩ := hM.exists_gt b
  let A : Fin (2 - 1) → Finset ℕ := fun _ => {b, c}
  have hinj : Function.Injective A := fun i j _ => Fin.ext (by have := i.2; have := j.2; omega)
  have hA : ∀ i, (A i).card = 2 ∧ (↑(A i) : Set ℕ) ⊆ M := by
    intro i
    refine ⟨Finset.card_pair (by omega), ?_⟩
    intro y hy
    simp only [A, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · exact hb
    · exact hc
  have hsup : b ≤ ({b, c} : Finset ℕ).sup id :=
    Finset.le_sup (f := id) (Finset.mem_insert_self b {c})
  have hmem : a ∈ (↑(bigH (2 - 1) A) : Set ℕ) ∩ M := by
    refine ⟨?_, ha⟩
    simp only [bigH, A, dif_pos (show 0 < 2 - 1 by omega), Finset.coe_range, Set.mem_Iio]
    omega
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (h A hinj hA hmem)
  simp only [A, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hi
  omega

/-! ## Audit probe: `ErdosRado1950` has content and is used as printed -/

/-- Parity of the single element is not canonical on `ℕ` for `m = 1`: it is
not constant, and an injective `Γ` would separate `{0}` and `{2}`. -/
theorem parity_not_canonical : ¬ IsCanonicalOn 1 (fun X => X.sum id % 2) Set.univ := by
  rintro (⟨c, hc⟩ | ⟨D, hD, Γ, hΓ, hχ⟩)
  · have h0 := hc {0} rfl (Set.subset_univ _)
    have h1 := hc {1} rfl (Set.subset_univ _)
    simp only [Finset.sum_singleton, id] at h0 h1
    omega
  · have hDu : D = Finset.univ := by
      obtain ⟨i, hi⟩ := hD
      exact Finset.eq_univ_of_forall fun j => (Subsingleton.elim i j) ▸ hi
    subst hDu
    have hval : ∀ n : ℕ, (n % 2 : ℕ) = Γ {n} := by
      intro n
      have := hχ {n} (Finset.card_singleton n) (Set.subset_univ _)
      simp only [Finset.sum_singleton, id] at this
      rw [this, Finset.image_orderEmbOfFin_univ]
    have hΓeq : Γ {0} = Γ {2} := by rw [← hval 0, ← hval 2]
    have := hΓ {0} {2} (by simp) (by simp) (Set.subset_univ _) (Set.subset_univ _) hΓeq
    simp at this

/-- Canonicity passes to infinite subsets (used to iterate Theorem B.8 in
Lemma B.9). -/
theorem isCanonicalOn_mono {m : ℕ} {χ : Finset ℕ → ℕ} {M M' : Set ℕ} (hsub : M' ⊆ M)
    (h : IsCanonicalOn m χ M) : IsCanonicalOn m χ M' := by
  rcases h with ⟨c, hc⟩ | ⟨D, hD, Γ, hΓ, hχ⟩
  · exact Or.inl ⟨c, fun X hX hXM => hc X hX (hXM.trans hsub)⟩
  · exact Or.inr ⟨D, hD, Γ, fun Y Z hY hZ hYM hZM => hΓ Y Z hY hZ (hYM.trans hsub)
      (hZM.trans hsub), fun X hX hXM => hχ X hX (hXM.trans hsub)⟩

/-- `ErdosRado1950` implies the two-colour infinite Ramsey theorem for
`m`-sets: in the non-constant canonical case three pairwise disjoint
`m`-subsets of `M` would get three distinct colours. So the named proposition
has content (it is not vacuously true). -/
theorem erdosRado_implies_twoColourRamsey (hER : ErdosRado1950) (m : ℕ) (hm : 1 ≤ m)
    (V : Set ℕ) (hV : V.Infinite) (χ : Finset ℕ → ℕ) (h2 : ∀ X, χ X ≤ 1) :
    ∃ M ⊆ V, M.Infinite ∧ ∃ c, ∀ X : Finset ℕ, X.card = m → ↑X ⊆ M → χ X = c := by
  obtain ⟨M, hMV, hM, hcan⟩ := hER m hm V hV χ
  refine ⟨M, hMV, hM, ?_⟩
  rcases hcan with hconst | ⟨D, hD, Γ, hΓ, hχ⟩
  · exact hconst
  · exfalso
    obtain ⟨X₁, hX₁M, hX₁⟩ := hM.exists_subset_card_eq m
    have hM₁ : (M \ ↑X₁).Infinite := hM.diff X₁.finite_toSet
    obtain ⟨X₂, hX₂M, hX₂⟩ := hM₁.exists_subset_card_eq m
    have hM₂ : ((M \ (X₁ : Set ℕ)) \ (X₂ : Set ℕ)).Infinite := hM₁.diff X₂.finite_toSet
    obtain ⟨X₃, hX₃M, hX₃⟩ := hM₂.exists_subset_card_eq m
    have s₁ : (↑X₁ : Set ℕ) ⊆ M := hX₁M
    have s₂ : (↑X₂ : Set ℕ) ⊆ M := fun v hv => (hX₂M hv).1
    have s₃ : (↑X₃ : Set ℕ) ⊆ M := fun v hv => (hX₃M hv).1.1
    have d₁₂ : Disjoint X₁ X₂ :=
      Finset.disjoint_left.mpr fun v h₁ h₂ => (hX₂M h₂).2 h₁
    have d₁₃ : Disjoint X₁ X₃ :=
      Finset.disjoint_left.mpr fun v h₁ h₃ => (hX₃M h₃).1.2 h₁
    have d₂₃ : Disjoint X₂ X₃ :=
      Finset.disjoint_left.mpr fun v h₂ h₃ => (hX₃M h₃).2 h₂
    -- the `D`-part of an `m`-set
    have hpart : ∀ (X : Finset ℕ) (hX : X.card = m),
        (D.image fun i => X.orderEmbOfFin hX i) ⊆ X ∧
          (D.image fun i => X.orderEmbOfFin hX i).card = D.card ∧
          (D.image fun i => X.orderEmbOfFin hX i).Nonempty := by
      intro X hX
      refine ⟨?_, Finset.card_image_of_injective _ (X.orderEmbOfFin hX).injective,
        hD.image _⟩
      intro v hv
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.orderEmbOfFin_mem X hX i
    have hdist : ∀ (X X' : Finset ℕ) (hX : X.card = m) (hX' : X'.card = m),
        (↑X : Set ℕ) ⊆ M → (↑X' : Set ℕ) ⊆ M → Disjoint X X' → χ X ≠ χ X' := by
      intro X X' hX hX' hXM hX'M hdisj heq
      rw [hχ X hX hXM, hχ X' hX' hX'M] at heq
      obtain ⟨p₁, p₂, p₃⟩ := hpart X hX
      obtain ⟨q₁, q₂, q₃⟩ := hpart X' hX'
      have hYM : (↑(D.image fun i => X.orderEmbOfFin hX i) : Set ℕ) ⊆ M :=
        fun v hv => hXM (p₁ hv)
      have hY'M : (↑(D.image fun i => X'.orderEmbOfFin hX' i) : Set ℕ) ⊆ M :=
        fun v hv => hX'M (q₁ hv)
      have hYY := hΓ _ _ p₂ q₂ hYM hY'M heq
      obtain ⟨z, hz⟩ := p₃
      have hz' := hYY ▸ hz
      exact Finset.disjoint_left.mp hdisj (p₁ hz) (q₁ hz')
    have e₁₂ := hdist X₁ X₂ hX₁ hX₂ s₁ s₂ d₁₂
    have e₁₃ := hdist X₁ X₃ hX₁ hX₃ s₁ s₃ d₁₃
    have e₂₃ := hdist X₂ X₃ hX₂ hX₃ s₂ s₃ d₂₃
    have b₁ := h2 X₁
    have b₂ := h2 X₂
    have b₃ := h2 X₃
    omega

/-- The `m = 1` instance of `ErdosRado1950` holds (pigeonhole: some colour
class is infinite, or a section of the colouring is injective). So the formal
encoding (`orderEmbOfFin`, the domain of `Γ`) is not stronger than the theorem
at the base case. -/
theorem erdosRado_one (V : Set ℕ) (hV : V.Infinite) (χ : Finset ℕ → ℕ) :
    ∃ M ⊆ V, M.Infinite ∧ IsCanonicalOn 1 χ M := by
  classical
  let f : ℕ → ℕ := fun n => χ {n}
  by_cases hfib : ∃ c, (V ∩ f ⁻¹' {c}).Infinite
  · obtain ⟨c, hc⟩ := hfib
    refine ⟨V ∩ f ⁻¹' {c}, Set.inter_subset_left, hc, Or.inl ⟨c, fun X hX hXM => ?_⟩⟩
    obtain ⟨n, rfl⟩ := Finset.card_eq_one.mp hX
    exact (hXM (by simp)).2
  · have hfin : ∀ c, (V ∩ f ⁻¹' {c}).Finite := fun c =>
      Set.not_infinite.mp fun h => hfib ⟨c, h⟩
    have himg : (f '' V).Infinite := by
      intro hfinimg
      apply hV
      refine (hfinimg.biUnion fun c _ => hfin c).subset ?_
      intro v hv
      exact Set.mem_biUnion (Set.mem_image_of_mem f hv) ⟨hv, rfl⟩
    let g : ℕ → ℕ := Function.invFunOn f V
    have hg : ∀ b ∈ f '' V, g b ∈ V ∧ f (g b) = b := fun b hb =>
      ⟨Function.invFunOn_mem hb, Function.invFunOn_eq hb⟩
    have hginj : Set.InjOn g (f '' V) := fun b hb b' hb' h => by
      rw [← (hg b hb).2, ← (hg b' hb').2, h]
    refine ⟨g '' (f '' V), ?_, himg.image hginj,
      Or.inr ⟨Finset.univ, Finset.univ_nonempty, χ, ?_, ?_⟩⟩
    · rintro _ ⟨b, hb, rfl⟩
      exact (hg b hb).1
    · intro Y Z hY hZ hYM hZM hYZ
      rw [Finset.card_univ, Fintype.card_fin] at hY hZ
      obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hY
      obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp hZ
      obtain ⟨b, hb, hby⟩ := hYM (by simp : y ∈ (↑({y} : Finset ℕ) : Set ℕ))
      obtain ⟨b', hb', hbz⟩ := hZM (by simp : z ∈ (↑({z} : Finset ℕ) : Set ℕ))
      have hfy : f y = f z := hYZ
      rw [← hby, ← hbz, (hg b hb).2, (hg b' hb').2] at hfy
      rw [← hby, ← hbz, hfy]
    · intro X hX _
      rw [Finset.image_orderEmbOfFin_univ]

/-! ## Audit probe: the density requirement of Appendix D is not automatic -/

/-- A constant generator: its output set `{0}` has lower density `0` in `ℕ`,
so `ActivelyGeneratesWithLowerDensity · · 1` is a real requirement. -/
theorem constant_output_density_zero :
    outputLowerDensity (fun _ _ => 0) Set.univ Set.infinite_univ id = 0 := by
  unfold outputLowerDensity
  apply KleinbergWei.OrderedLanguage.lowerDensity_eq_zero_of_finite
  unfold outputSet
  refine (Set.finite_singleton (0 : ℕ)).subset ?_
  rintro _ ⟨t, rfl⟩
  rfl

end GenLimit.BeyondAdversarialGeneration.Probes
