import GenLimit.Paper48_BeyondAdversarialGeneration.Examples
import GenLimit.Paper04_ExploringFacetsOfLanguageGeneration.NonuniformNoRepetition

/-!
# Beyond adversarial generation: the witnesses of Theorems 3.5, 5.1 and 5.2

* Theorem 5.1: on `{L₀, L₁}` the `k`-th example (zero-based `k - 1`) of the
  natural-order enumeration is `k` or `k + 1` and tells the two languages
  apart; before it, both enumerations are `1, …, k - 1`, and `L₀ ∩ L₁` has no
  other point.
* Theorem 5.2: the countable collection `{ℕ₊ ∖ {i}}` is adversarially
  generatable without repetition (P04); on the prefix `1, …, k` the output `z`
  of a `k`-generator must exceed `k + 1`, and then it fails on `ℕ₊ ∖ {z}`.
* Theorem 3.5: in the rank coding, the natural-order enumeration of `L_a` is
  `p₀, p₁, m₀, p₂, m₁, …`; "hash the longest unhashed string seen" is correct
  from time `1`; a generator without repetition is defeated bit by bit.
-/

namespace GenLimit.BeyondAdversarialGeneration.Proofs

open GenLimit.BeyondAdversarialGeneration

universe u

variable {α : Type u}

/-- NW1: P04's theorem in the paper's no-repetition model: an indexed family
of infinite languages over a countably infinite universe is adversarially
generatable in the limit without repetition. -/
theorem adversariallyGeneratable_NR_of_family [Countable α] [Infinite α]
    (F : Generic.LanguageFamily α) (hF : ∀ i, (F i).Infinite) :
    AdversariallyGeneratable .NR (Set.range F) := by
  obtain ⟨gen, hgen, hrep⟩ :=
    CharikarPabbaraju.countable_collections_nonuniformly_generatable_without_repetition F hF
  refine ⟨gen, ?_⟩
  rintro L ⟨i, rfl⟩ x hx
  obtain ⟨d, hd⟩ := hgen i
  refine ⟨d, fun t ht => ⟨hd x hx.2 t ?_, fun s _ hst heq => ?_⟩⟩
  · rw [Generic.sample_card_of_injective x hx.1 t]
    exact ht
  · exact (Nat.ne_of_lt hst) (hrep x heq)

/-- On `ℕ` with the natural order, a strictly increasing function with range
`L` is the ordered enumeration of `L`. -/
theorem eq_of_isOrderedEnumeration_natOrder {L : Set ℕ} {x e : ℕ → ℕ}
    (hx : IsOrderedEnumeration natOrder x L) (he : StrictMono e) (hr : Set.range e = L) :
    x = e := by
  have hxm : StrictMono x := hx.2
  exact (StrictMono.range_inj hxm he).mp (by rw [hx.1.2, hr])

/-- A strictly increasing function with range `L` is an ordered enumeration
of `L` for the natural order. -/
theorem isOrderedEnumeration_natOrder_of_strictMono {L : Set ℕ} {e : ℕ → ℕ}
    (he : StrictMono e) (hr : Set.range e = L) : IsOrderedEnumeration natOrder e L :=
  ⟨⟨he.injective, hr⟩, he⟩

/-- The ordered enumeration of `L₀ = tailEven k`. -/
def tailEvenEnum (k : ℕ) (i : ℕ) : ℕ := if i + 1 < k then i + 1 else k + 2 * (i + 1 - k)

/-- The ordered enumeration of `L₁ = tailOdd k`. -/
def tailOddEnum (k : ℕ) (i : ℕ) : ℕ := if i + 1 < k then i + 1 else k + 1 + 2 * (i + 1 - k)

theorem tailEvenEnum_strictMono (k : ℕ) : StrictMono (tailEvenEnum k) := by
  apply strictMono_nat_of_lt_succ
  intro i
  simp only [tailEvenEnum]
  split_ifs <;> omega

theorem tailOddEnum_strictMono (k : ℕ) : StrictMono (tailOddEnum k) := by
  apply strictMono_nat_of_lt_succ
  intro i
  simp only [tailOddEnum]
  split_ifs <;> omega

theorem range_tailEvenEnum (k : ℕ) (hk : 1 ≤ k) : Set.range (tailEvenEnum k) = tailEven k := by
  ext n
  simp only [Set.mem_range, tailEvenEnum, tailEven, Set.mem_union, Set.mem_setOf_eq]
  constructor
  · rintro ⟨i, rfl⟩
    split_ifs with h
    · left; omega
    · right; exact ⟨by omega, ⟨i + 1 - k, by omega⟩⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, m, hm⟩)
    · exact ⟨n - 1, by rw [if_pos (by omega)]; omega⟩
    · exact ⟨k - 1 + m, by rw [if_neg (by omega)]; omega⟩

theorem range_tailOddEnum (k : ℕ) (hk : 1 ≤ k) : Set.range (tailOddEnum k) = tailOdd k := by
  ext n
  simp only [Set.mem_range, tailOddEnum, tailOdd, Set.mem_union, Set.mem_setOf_eq]
  constructor
  · rintro ⟨i, rfl⟩
    split_ifs with h
    · left; omega
    · right; exact ⟨by omega, ⟨i + 1 - k, by omega⟩⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, m, hm⟩)
    · exact ⟨n - 1, by rw [if_pos (by omega)]; omega⟩
    · exact ⟨k - 1 + m, by rw [if_neg (by omega)]; omega⟩

/-- NW2: Theorem 5.1's witness (statement of `Results.theorem_5_1_witness`). -/
theorem theorem_5_1_witness_proof (k : ℕ) (hk : 2 ≤ k) :
    Generic.UUS (twoTailClass k) ∧ NeutrallyKGeneratable .NR natOrder k (twoTailClass k) ∧
      ¬ NeutrallyKGeneratable .R natOrder (k - 1) (twoTailClass k) := by
  have hk1 : 1 ≤ k := by omega
  have hEm := tailEvenEnum_strictMono k
  have hOm := tailOddEnum_strictMono k
  have hEr := range_tailEvenEnum k hk1
  have hOr := range_tailOddEnum k hk1
  have hE := isOrderedEnumeration_natOrder_of_strictMono hEm hEr
  have hO := isOrderedEnumeration_natOrder_of_strictMono hOm hOr
  have hmem : ∀ L, L ∈ twoTailClass k → L = tailEven k ∨ L = tailOdd k := fun L hL => hL
  refine ⟨?_, ?_, ?_⟩
  · intro L hL
    rcases hmem L hL with rfl | rfl
    · rw [← hEr]
      exact Set.infinite_range_of_injective hEm.injective
    · rw [← hOr]
      exact Set.infinite_range_of_injective hOm.injective
  · let G : Generic.Generator ℕ := fun t xs =>
      if h : k ≤ t then (if xs ⟨k - 1, by omega⟩ = k then tailEvenEnum k t else tailOddEnum k t)
      else 0
    have hlow : ∀ (e : ℕ → ℕ) s, s < k → Generic.output G e s = 0 := by
      intro e s hs
      simp only [Generic.output, G, dif_neg (show ¬ k ≤ s by omega)]
    have key : ∀ (e : ℕ → ℕ), StrictMono e → (∀ t, k ≤ t → Generic.output G e t = e t) →
        (∀ t, k ≤ t → 0 < e t) → ∀ t, k ≤ t → CorrectIn .NR G (Set.range e) e t := by
      intro e he hG hpos t ht
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [hG t ht]
        exact Set.mem_range_self t
      · rw [hG t ht, Generic.mem_sample_iff]
        rintro ⟨s, hs, hse⟩
        exact absurd (he.injective hse) (by omega)
      · intro s hs0 hst
        rw [hG t ht]
        by_cases hks : k ≤ s
        · rw [hG s hks]
          exact fun h => absurd (he.injective h) (by omega)
        · rw [hlow e s (by omega)]
          exact (hpos t ht).ne
    refine ⟨G, fun L hL x hx t ht => ?_⟩
    rcases hmem L hL with rfl | rfl
    · rw [eq_of_isOrderedEnumeration_natOrder hx hEm hEr, ← hEr]
      refine key _ hEm (fun t ht => ?_) (fun t ht => ?_) t ht
      · simp only [Generic.output, G, dif_pos ht]
        rw [if_pos]
        simp only [tailEvenEnum]
        rw [if_neg (by omega)]
        omega
      · simp only [tailEvenEnum]
        split_ifs <;> omega
    · rw [eq_of_isOrderedEnumeration_natOrder hx hOm hOr, ← hOr]
      refine key _ hOm (fun t ht => ?_) (fun t ht => ?_) t ht
      · simp only [Generic.output, G, dif_pos ht]
        rw [if_neg]
        simp only [tailOddEnum]
        rw [if_neg (by omega)]
        omega
      · simp only [tailOddEnum]
        split_ifs <;> omega
  · rintro ⟨G, hG⟩
    have h0 := hG _ (Or.inl rfl) _ hE (k - 1) le_rfl
    have h1 := hG _ (Or.inr rfl) _ hO (k - 1) le_rfl
    have hsame : Generic.output G (tailOddEnum k) (k - 1) =
        Generic.output G (tailEvenEnum k) (k - 1) := by
      simp only [Generic.output]
      congr 1
      funext i
      have := i.2
      simp only [tailOddEnum, tailEvenEnum]
      rw [if_pos (by omega), if_pos (by omega)]
    obtain ⟨h0mem, h0new⟩ := h0
    obtain ⟨h1mem, -⟩ := h1
    rw [hsame] at h1mem
    set z := Generic.output G (tailEvenEnum k) (k - 1)
    have hz : ¬ (1 ≤ z ∧ z < k) := by
      rintro ⟨hz1, hz2⟩
      apply h0new
      rw [Generic.mem_sample_iff]
      exact ⟨z - 1, by omega, by simp only [tailEvenEnum]; rw [if_pos (by omega)]; omega⟩
    simp only [tailEven, tailOdd, Set.mem_union, Set.mem_setOf_eq] at h0mem h1mem
    rcases h0mem with h | ⟨h0a, m, hm⟩
    · exact hz h
    · rcases h1mem with h | ⟨h1a, m', hm'⟩
      · exact hz h
      · omega

/-- NW3: Theorem 5.2's witness (statement of `Results.theorem_5_2_witness`, minus
the neutral part, which follows from the adversarial part). -/
theorem theorem_5_2_witness_proof :
    coSingletonClass.Countable ∧ Generic.UUS coSingletonClass ∧
      AdversariallyGeneratable .NR coSingletonClass ∧
      ∀ k, ¬ NeutrallyKGeneratable .R natOrder k coSingletonClass := by
  have hrange : coSingletonClass = Set.range fun i => coSingleton (i + 1) := by
    ext L
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i - 1, by simp only [Nat.sub_add_cancel hi]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i + 1, by omega, rfl⟩
  have hinf : ∀ i, (coSingleton i).Infinite := by
    intro i
    apply Set.infinite_of_not_bddAbove
    rintro ⟨b, hb⟩
    have := hb (show b + i + 1 ∈ coSingleton i from ⟨by omega, by omega⟩)
    omega
  -- the ordered enumeration of `ℕ₊ ∖ {i}`
  let e : ℕ → ℕ → ℕ := fun i n => if n + 1 < i then n + 1 else n + 2
  have he : ∀ i, StrictMono (e i) := by
    intro i
    apply strictMono_nat_of_lt_succ
    intro n
    simp only [e]
    split_ifs <;> omega
  have her : ∀ i, 1 ≤ i → Set.range (e i) = coSingleton i := by
    intro i hi
    ext n
    simp only [Set.mem_range, e, coSingleton, Set.mem_setOf_eq]
    constructor
    · rintro ⟨m, rfl⟩
      split_ifs <;> omega
    · rintro ⟨h1, h2⟩
      by_cases hn : n < i
      · exact ⟨n - 1, by rw [if_pos (by omega)]; omega⟩
      · exact ⟨n - 2, by rw [if_neg (by omega)]; omega⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hrange]
    exact Set.countable_range _
  · rintro L ⟨i, -, rfl⟩
    exact hinf i
  · rw [hrange]
    exact adversariallyGeneratable_NR_of_family _ (fun i => hinf (i + 1))
  · rintro k ⟨G, hG⟩
    have hhist : ∀ i, k < i → (fun j : Fin k => e i j) = fun j : Fin k => (j : ℕ) + 1 := by
      intro i hi
      funext j
      have := j.2
      simp only [e]
      rw [if_pos (by omega)]
    have hord : ∀ i, 1 ≤ i → IsOrderedEnumeration natOrder (e i) (coSingleton i) :=
      fun i hi => ⟨⟨(he i).injective, her i hi⟩, he i⟩
    set z := G k fun j : Fin k => (j : ℕ) + 1 with hz
    have h1 := hG _ ⟨k + 1, by omega, rfl⟩ _ (hord (k + 1) (by omega)) k le_rfl
    obtain ⟨h1mem, h1new⟩ := h1
    have hout : ∀ i, k < i → Generic.output G (e i) k = z := by
      intro i hi
      simp only [Generic.output]
      rw [hhist i hi]
    rw [hout (k + 1) (by omega)] at h1mem h1new
    have hzk : k + 1 < z := by
      obtain ⟨hz1, hz2⟩ := h1mem
      by_contra hcon
      apply h1new
      rw [Generic.mem_sample_iff]
      refine ⟨z - 1, by omega, ?_⟩
      simp only [e]
      rw [if_pos (by omega)]
      omega
    have h2 := hG _ ⟨z, by omega, rfl⟩ _ (hord z (by omega)) k le_rfl
    obtain ⟨h2mem, -⟩ := h2
    rw [hout z (by omega)] at h2mem
    exact h2mem.2 rfl

/-- The paper's enumeration `p₀, p₁, m₀, p₂, m₁, …` of `L_a` in rank coding. -/
def hashEnum (a : ℕ → Bool) : ℕ → ℕ
  | 0 => hashCode (bitPrefix a 0, false)
  | n + 1 => if n % 2 = 0 then hashCode (bitPrefix a (n / 2 + 1), false)
      else hashCode (bitPrefix a (n / 2), true)

/-- NW4: the two comparisons of the paper's order that the proof uses:
shorter strings come first, and `p b < p #` for a bit `b` (the first
difference is the last symbol, and `0, 1 < #`). -/
theorem hashCode_lt_hashCode {p q : List Bool} {b c : Bool} :
    (p.length + (if b then 1 else 0) < q.length + (if c then 1 else 0) →
      hashCode (p, b) < hashCode (q, c)) ∧
    ∀ d : Bool, hashCode (p ++ [d], false) < hashCode (p, true) := by
  sorry

/-- NW5: `hashEnum a` is the natural-order enumeration of `L_a`. -/
theorem hashEnum_isOrderedEnumeration (a : ℕ → Bool) :
    IsOrderedEnumeration natOrder (hashEnum a) (hashLanguage a) := by
  sorry

/-- NW6: the upper bound of Theorem 3.5. -/
theorem hashClass_neutrallyKGeneratable_R : NeutrallyKGeneratable .R natOrder 1 hashClass := by
  sorry

/-- NW7: the lower bound of Theorem 3.5. -/
theorem hashClass_not_neutrallyGeneratable_NR : ¬ NeutrallyGeneratable .NR natOrder hashClass := by
  sorry

/-- NW8: Theorem 3.5's witness (statement of `Results.theorem_3_5_witness`). -/
theorem theorem_3_5_witness_proof :
    Generic.UUS hashClass ∧ NeutrallyKGeneratable .R natOrder 1 hashClass ∧
      ¬ NeutrallyGeneratable .NR natOrder hashClass := by
  sorry

end GenLimit.BeyondAdversarialGeneration.Proofs
