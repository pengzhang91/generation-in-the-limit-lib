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

end GenLimit.BeyondAdversarialGeneration.Probes
