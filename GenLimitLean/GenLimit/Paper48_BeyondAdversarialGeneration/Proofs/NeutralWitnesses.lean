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

/-- The base-3 digits of a code, least significant first, without the leading `1`. -/
def hashDigits (s : HashString) : List ℕ :=
  (if s.2 then [2] else []) ++ (s.1.map bitDigit).reverse

theorem bitDigit_lt_two (b : Bool) : bitDigit b < 2 := by cases b <;> simp [bitDigit]

theorem hashCode_eq (s : HashString) : hashCode s = Nat.ofDigits 3 (hashDigits s ++ [1]) := by
  simp [hashCode, hashDigits, List.append_assoc]

theorem hashDigits_lt (s : HashString) : ∀ d ∈ hashDigits s, d < 3 := by
  intro d hd
  simp only [hashDigits, List.mem_append, List.mem_reverse, List.mem_map] at hd
  rcases hd with hd | ⟨b, -, rfl⟩
  · split_ifs at hd <;> simp_all
  · have := bitDigit_lt_two b
    omega

theorem hashDigits_length (s : HashString) :
    (hashDigits s).length = s.1.length + (if s.2 then 1 else 0) := by
  cases s with
  | mk p b => cases b <;> simp [hashDigits]

theorem hashCode_bounds (s : HashString) :
    3 ^ (hashDigits s).length ≤ hashCode s ∧ hashCode s < 2 * 3 ^ (hashDigits s).length := by
  rw [hashCode_eq, Nat.ofDigits_append]
  have h := Nat.ofDigits_lt_base_pow_length (by norm_num : 1 < 3) (hashDigits_lt s)
  simp only [Nat.ofDigits_singleton]
  constructor <;> omega

theorem hashCode_true (p : List Bool) : hashCode (p, true) = 2 + 3 * hashCode (p, false) := by
  simp [hashCode, Nat.ofDigits_cons]

theorem hashCode_false_mod (p : List Bool) : hashCode (p, false) % 3 ≠ 2 := by
  simp only [hashCode, Bool.false_eq_true, ↓reduceIte, List.nil_append]
  rcases h : (p.map bitDigit).reverse with _ | ⟨d, L⟩
  · simp
  · have hd : d ∈ p.map bitDigit := by
      rw [← List.mem_reverse, h]
      exact List.mem_cons_self
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp hd
    rw [List.cons_append, Nat.ofDigits_cons]
    have := bitDigit_lt_two b
    omega

theorem hashCode_injective : Function.Injective hashCode := by
  intro s s' h
  rw [hashCode_eq, hashCode_eq] at h
  have hw : ∀ s : HashString, ∀ (hne : hashDigits s ++ [1] ≠ []),
      (hashDigits s ++ [1]).getLast hne ≠ 0 := fun s hne => by simp
  have hl : ∀ s : HashString, ∀ d ∈ hashDigits s ++ [1], d < 3 := fun s d hd => by
    rcases List.mem_append.mp hd with hd | hd
    · exact hashDigits_lt s d hd
    · simp at hd; omega
  have hD := congrArg (Nat.digits 3) h
  rw [Nat.digits_ofDigits 3 (by norm_num) _ (hl s) (hw s),
    Nat.digits_ofDigits 3 (by norm_num) _ (hl s') (hw s')] at hD
  have hD' := List.append_cancel_right hD
  obtain ⟨p, b⟩ := s
  obtain ⟨q, c⟩ := s'
  have hbit : Function.Injective bitDigit := by
    intro x y hxy
    cases x <;> cases y <;> simp_all [bitDigit]
  have hmem2 : ∀ r : List Bool, 2 ∉ (r.map bitDigit).reverse := by
    intro r h2
    obtain ⟨b, -, hb⟩ := List.mem_map.mp (List.mem_reverse.mp h2)
    have := bitDigit_lt_two b
    omega
  cases b <;> cases c <;>
    simp only [hashDigits, Bool.false_eq_true, ↓reduceIte, List.nil_append,
      List.singleton_append] at hD'
  · rw [List.reverse_inj, List.map_inj_right hbit] at hD'
    rw [hD']
  · exact absurd (hD' ▸ List.mem_cons_self) (hmem2 p)
  · exact absurd (hD' ▸ List.mem_cons_self) (hmem2 q)
  · have hD'' := (List.cons.inj hD').2
    rw [List.reverse_inj, List.map_inj_right hbit] at hD''
    rw [hD'']

/-- NW4: the two comparisons of the paper's order that the proof uses:
shorter strings come first, and `p b < p #` for a bit `b` (the first
difference is the last symbol, and `0, 1 < #`). -/
theorem hashCode_lt_hashCode {p q : List Bool} {b c : Bool} :
    (p.length + (if b then 1 else 0) < q.length + (if c then 1 else 0) →
      hashCode (p, b) < hashCode (q, c)) ∧
    ∀ d : Bool, hashCode (p ++ [d], false) < hashCode (p, true) := by
  constructor
  · intro hlt
    have h1 := (hashCode_bounds (p, b)).2
    have h2 := (hashCode_bounds (q, c)).1
    rw [hashDigits_length] at h1 h2
    simp only at h1 h2
    have h3 : 2 * 3 ^ (p.length + (if b then 1 else 0)) ≤
        3 ^ (q.length + (if c then 1 else 0)) := by
      calc 2 * 3 ^ (p.length + (if b then 1 else 0))
          ≤ 3 * 3 ^ (p.length + (if b then 1 else 0)) := by omega
        _ = 3 ^ (p.length + (if b then 1 else 0) + 1) := by ring
        _ ≤ 3 ^ (q.length + (if c then 1 else 0)) :=
          Nat.pow_le_pow_right (by norm_num) hlt
    omega
  · intro d
    simp only [hashCode, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.map_append,
      List.map_cons, List.map_nil, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.cons_append, Nat.ofDigits_cons]
    have := bitDigit_lt_two d
    omega

theorem bitPrefix_succ (a : ℕ → Bool) (n : ℕ) : bitPrefix a (n + 1) = bitPrefix a n ++ [a n] := by
  simp only [bitPrefix, List.ofFn_succ_last, Fin.coe_castSucc, Fin.val_last]

@[simp] theorem bitPrefix_length (a : ℕ → Bool) (n : ℕ) : (bitPrefix a n).length = n := by
  simp [bitPrefix]

theorem hashEnum_strictMono (a : ℕ → Bool) : StrictMono (hashEnum a) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rcases n with _ | m
  · simp only [hashEnum, Nat.zero_mod, if_true, Nat.zero_div, zero_add]
    exact (hashCode_lt_hashCode.1 (by simp))
  · obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' m
    · have e1 : 2 * j % 2 = 0 := by omega
      have e2 : (2 * j + 1) % 2 = 1 := by omega
      have e3 : 2 * j / 2 = j := by omega
      have e4 : (2 * j + 1) / 2 = j := by omega
      simp only [hashEnum, e1, e2, e3, e4, if_true, one_ne_zero, if_false]
      rw [bitPrefix_succ]
      exact (hashCode_lt_hashCode (p := bitPrefix a j) (q := []) (b := false) (c := false)).2 (a j)
    · have e1 : (2 * j + 1) % 2 = 1 := by omega
      have e2 : (2 * j + 1 + 1) % 2 = 0 := by omega
      have e3 : (2 * j + 1) / 2 = j := by omega
      have e4 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
      simp only [hashEnum, e1, e2, e3, e4, if_true, one_ne_zero, if_false]
      exact hashCode_lt_hashCode.1 (by simp)

theorem hashEnum_odd (a : ℕ → Bool) (j : ℕ) :
    hashEnum a (2 * j + 1) = hashCode (bitPrefix a (j + 1), false) := by
  have e1 : 2 * j % 2 = 0 := by omega
  have e3 : 2 * j / 2 = j := by omega
  simp only [hashEnum, e1, e3, if_true]

theorem hashEnum_even (a : ℕ → Bool) (j : ℕ) :
    hashEnum a (2 * j + 2) = hashCode (bitPrefix a j, true) := by
  have e1 : (2 * j + 1) % 2 = 1 := by omega
  have e3 : (2 * j + 1) / 2 = j := by omega
  simp only [hashEnum, e1, e3, one_ne_zero, if_false]

theorem hashEnum_zero (a : ℕ → Bool) : hashEnum a 0 = hashCode (bitPrefix a 0, false) := rfl

theorem range_hashEnum (a : ℕ → Bool) : Set.range (hashEnum a) = hashLanguage a := by
  ext v
  constructor
  · rintro ⟨n, rfl⟩
    rcases n with _ | m
    · exact ⟨0, Or.inl rfl⟩
    · simp only [hashEnum]
      split_ifs
      · exact ⟨_, Or.inl rfl⟩
      · exact ⟨_, Or.inr rfl⟩
  · rintro ⟨n, rfl | rfl⟩
    · rcases n with _ | j
      · exact ⟨0, rfl⟩
      · exact ⟨2 * j + 1, hashEnum_odd a j⟩
    · exact ⟨2 * n + 2, hashEnum_even a n⟩

/-- NW5: `hashEnum a` is the natural-order enumeration of `L_a`. -/
theorem hashEnum_isOrderedEnumeration (a : ℕ → Bool) :
    IsOrderedEnumeration natOrder (hashEnum a) (hashLanguage a) :=
  isOrderedEnumeration_natOrder_of_strictMono (hashEnum_strictMono a) (range_hashEnum a)

/-- "Hash the longest unhashed string seen": the last example if it is
unhashed, otherwise the one before it. -/
def hashGen : Generic.Generator ℕ := fun t xs =>
  if h : 0 < t then
    if xs ⟨t - 1, by omega⟩ % 3 = 2 ∧ 2 ≤ t then 2 + 3 * xs ⟨t - 2, by omega⟩
    else 2 + 3 * xs ⟨t - 1, by omega⟩
  else 0

theorem hashGen_output (a : ℕ → Bool) {t : ℕ} (ht : 1 ≤ t) :
    Generic.output hashGen (hashEnum a) t = hashEnum a (2 * (t / 2) + 2) := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' t
  · -- `t = 2 j` with `j ≥ 1`: the last example is `m_{j-1}`
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have e1 : 2 * (i + 1) - 1 = 2 * i + 1 := by omega
    have e2 : 2 * (i + 1) / 2 = i + 1 := by omega
    simp only [Generic.output, hashGen, dif_pos (show 0 < 2 * (i + 1) by omega), e1, e2,
      hashEnum_odd, hashEnum_even]
    rw [if_neg (by rintro ⟨h, -⟩; exact hashCode_false_mod _ h), hashCode_true]
  · rcases j with _ | i
    · simp only [Generic.output, hashGen, dif_pos (show 0 < 2 * 0 + 1 by omega)]
      simp only [Nat.mul_zero, zero_add, Nat.sub_self, Nat.reduceDiv, hashEnum_zero]
      rw [if_neg (by rintro ⟨h, -⟩; exact hashCode_false_mod _ h)]
      have h2 := hashEnum_even a 0
      simp only [Nat.mul_zero, zero_add] at h2
      rw [h2, hashCode_true]
    · have e1 : 2 * (i + 1) + 1 - 1 = 2 * i + 2 := by omega
      have e2 : 2 * (i + 1) + 1 - 2 = 2 * i + 1 := by omega
      have e3 : (2 * (i + 1) + 1) / 2 = i + 1 := by omega
      simp only [Generic.output, hashGen, dif_pos (show 0 < 2 * (i + 1) + 1 by omega), e1, e2, e3,
        hashEnum_odd, hashEnum_even]
      rw [if_pos ⟨by rw [hashCode_true]; omega, by omega⟩, hashCode_true]

/-- NW6: the upper bound of Theorem 3.5. -/
theorem hashClass_neutrallyKGeneratable_R : NeutrallyKGeneratable .R natOrder 1 hashClass := by
  refine ⟨hashGen, ?_⟩
  rintro _ ⟨a, rfl⟩ x hx t ht
  have hxe := eq_of_isOrderedEnumeration_natOrder hx (hashEnum_strictMono a) (range_hashEnum a)
  subst hxe
  refine ⟨?_, ?_⟩
  · rw [hashGen_output a ht, ← range_hashEnum]
    exact Set.mem_range_self _
  · rw [hashGen_output a ht, Generic.mem_sample_iff]
    rintro ⟨s, hs, hse⟩
    have := (hashEnum_strictMono a).injective hse
    omega

/-! ### The lower bound of Theorem 3.5 -/

/-- Codes of strings whose binary part extends `r`. -/
def extCodes (r : List Bool) : Set ℕ := {v | ∃ q h, hashCode (q, h) = v ∧ r <+: q}

theorem extCodes_disjoint (r : List Bool) :
    Disjoint (extCodes (r ++ [false])) (extCodes (r ++ [true])) := by
  rw [Set.disjoint_left]
  rintro v ⟨q, h, rfl, hq⟩ ⟨q', h', hv, hq'⟩
  have := hashCode_injective hv
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl, -⟩ := this
  have hlen : (r ++ [true]).length = (r ++ [false]).length := by simp
  have heq := List.prefix_of_prefix_length_le hq' hq hlen.le
  have := heq.eq_of_length hlen
  simp at this

theorem bitPrefix_isPrefix (a : ℕ → Bool) {n m : ℕ} (h : n ≤ m) : bitPrefix a n <+: bitPrefix a m := by
  induction m with
  | zero =>
    obtain rfl : n = 0 := by omega
    exact List.prefix_refl _
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le h with h | rfl
    · rw [bitPrefix_succ]
      exact (ih (by omega)).trans (List.prefix_append _ _)
    · exact List.prefix_refl _

theorem bitPrefix_congr {a b : ℕ → Bool} {n : ℕ} (h : ∀ i < n, a i = b i) {j : ℕ} (hj : j ≤ n) :
    bitPrefix a j = bitPrefix b j := by
  simp only [bitPrefix]
  congr 1
  funext i
  exact h i (by omega)

theorem hashEnum_congr {a b : ℕ → Bool} {n : ℕ} (h : ∀ i < n, a i = b i) {m : ℕ} (hm : m ≤ 2 * n) :
    hashEnum a m = hashEnum b m := by
  rcases m with _ | m
  · rfl
  · simp only [hashEnum]
    split_ifs with hmod
    · rw [bitPrefix_congr h (by omega)]
    · rw [bitPrefix_congr h (by omega)]

theorem output_congr {G : Generic.Generator ℕ} {x y : Generic.Stream ℕ} {t : ℕ}
    (h : ∀ i < t, x i = y i) : Generic.output G x t = Generic.output G y t := by
  simp only [Generic.output]
  congr 1
  funext i
  exact h i i.2

/-- An element of `L_a` that is unseen after `p_n` and is neither `m_{n-1}` nor `m_n`
begins with `p_{n+1}`. -/
theorem unseen_mem_extCodes (a : ℕ → Bool) {n : ℕ} (hn : 1 ≤ n) {v : ℕ}
    (hv : v ∈ hashLanguage a) (hunseen : ∀ i < 2 * n, hashEnum a i ≠ v)
    (h1 : v ≠ hashCode (bitPrefix a (n - 1), true)) (h2 : v ≠ hashCode (bitPrefix a n, true)) :
    v ∈ extCodes (bitPrefix a (n + 1)) := by
  obtain ⟨m, rfl | rfl⟩ := hv
  · by_cases hm : m ≤ n
    · exfalso
      rcases m with _ | j
      · exact hunseen 0 (by omega) rfl
      · exact hunseen (2 * j + 1) (by omega) (hashEnum_odd a j)
    · exact ⟨_, false, rfl, bitPrefix_isPrefix a (by omega)⟩
  · by_cases hm : m + 1 < n
    · exact absurd (hashEnum_even a m) (hunseen (2 * m + 2) (by omega))
    · by_cases hm' : m ≤ n
      · exfalso
        rcases Nat.lt_or_eq_of_le hm' with hlt | rfl
        · obtain rfl : m = n - 1 := by omega
          exact h1 rfl
        · exact h2 rfl
      · exact ⟨_, true, rfl, bitPrefix_isPrefix a (by omega)⟩

/-- The bit chosen after the first `n` bits `b 0, …, b (n - 1)`: it makes the
offending output of `H` (if any) a string outside the target. -/
noncomputable def nwChoice (H : Generic.Generator ℕ) (n : ℕ) (b : ℕ → Bool) : Bool := by
  classical
  exact
    let A := Generic.output H (hashEnum b) (2 * n)
    let B := Generic.output H (hashEnum b) (2 * n + 1)
    let z := if A = hashCode (bitPrefix b (n - 1), true) ∨ A = hashCode (bitPrefix b n, true)
      then B else A
    decide (z ∈ extCodes (bitPrefix b n ++ [false]))

/-- The first `n` chosen bits (later bits `false`). -/
noncomputable def nwPrefix (H : Generic.Generator ℕ) : ℕ → ℕ → Bool
  | 0 => fun _ => false
  | n + 1 => fun i => if i = n then nwChoice H n (nwPrefix H n) else nwPrefix H n i

/-- The diagonal sequence against `H`. -/
noncomputable def nwBits (H : Generic.Generator ℕ) : ℕ → Bool := fun n => nwPrefix H (n + 1) n

theorem nwPrefix_eq (H : Generic.Generator ℕ) : ∀ n, ∀ i < n, nwPrefix H n i = nwBits H i := by
  intro n
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    by_cases hin : i = n
    · subst hin
      rfl
    · simp only [nwPrefix, if_neg hin]
      exact ih i (by omega)

/-- NW7: the lower bound of Theorem 3.5. -/
theorem hashClass_not_neutrallyGeneratable_NR : ¬ NeutrallyGeneratable .NR natOrder hashClass := by
  classical
  rintro ⟨H, hH⟩
  set a := nwBits H with ha
  obtain ⟨T, hT⟩ := hH (hashLanguage a) ⟨a, rfl⟩ (hashEnum a) (hashEnum_isOrderedEnumeration a)
  have key : ∀ n, 1 ≤ n → T ≤ 2 * n →
      (Generic.output H (hashEnum a) (2 * n) = hashCode (bitPrefix a (n - 1), true) ∨
        Generic.output H (hashEnum a) (2 * n) = hashCode (bitPrefix a n, true)) ∧
      Generic.output H (hashEnum a) (2 * n + 1) = hashCode (bitPrefix a n, true) := by
    intro n hn hTn
    let b := nwPrefix H n
    have hab : ∀ i < n, b i = a i := nwPrefix_eq H n
    have hA : Generic.output H (hashEnum b) (2 * n) = Generic.output H (hashEnum a) (2 * n) :=
      output_congr fun i hi => hashEnum_congr hab (by omega)
    have hB : Generic.output H (hashEnum b) (2 * n + 1) =
        Generic.output H (hashEnum a) (2 * n + 1) :=
      output_congr fun i hi => hashEnum_congr hab (by omega)
    have hp1 : bitPrefix b (n - 1) = bitPrefix a (n - 1) := bitPrefix_congr hab (by omega)
    have hp2 : bitPrefix b n = bitPrefix a n := bitPrefix_congr hab le_rfl
    have han : a n = nwChoice H n b := by
      simp only [ha, nwBits, nwPrefix]
      rfl
    obtain ⟨⟨hAmem, hAfr⟩, -⟩ := hT (2 * n) hTn
    obtain ⟨⟨hBmem, hBfr⟩, -⟩ := hT (2 * n + 1) (by omega)
    set A := Generic.output H (hashEnum a) (2 * n)
    set B := Generic.output H (hashEnum a) (2 * n + 1)
    by_contra hbad
    let z := if A = hashCode (bitPrefix a (n - 1), true) ∨ A = hashCode (bitPrefix a n, true)
      then B else A
    have hprev : hashEnum a (2 * n) = hashCode (bitPrefix a (n - 1), true) := by
      have := hashEnum_even a (n - 1)
      rwa [show 2 * (n - 1) + 2 = 2 * n by omega] at this
    have hz : z ∈ extCodes (bitPrefix a (n + 1)) := by
      by_cases hAok : A = hashCode (bitPrefix a (n - 1), true) ∨ A = hashCode (bitPrefix a n, true)
      · have hz' : z = B := if_pos hAok
        rw [hz']
        refine unseen_mem_extCodes a hn hBmem ?_ ?_ ?_
        · intro i hi hiB
          exact hBfr (Generic.mem_sample_iff.mpr ⟨i, by omega, hiB⟩)
        · intro hBe
          exact hBfr (Generic.mem_sample_iff.mpr ⟨2 * n, by omega, hprev.trans hBe.symm⟩)
        · intro hBe
          exact hbad ⟨hAok, hBe⟩
      · have hz' : z = A := if_neg hAok
        rw [hz']
        push_neg at hAok
        refine unseen_mem_extCodes a hn hAmem ?_ hAok.1 hAok.2
        intro i hi hiA
        exact hAfr (Generic.mem_sample_iff.mpr ⟨i, hi, hiA⟩)
    have hchoice : a n = decide (z ∈ extCodes (bitPrefix a n ++ [false])) := by
      rw [han]
      simp only [nwChoice, hA, hB, hp1, hp2]
      rfl
    rw [bitPrefix_succ] at hz
    cases hcase : a n
    · rw [hcase] at hz hchoice
      exact absurd hz (by simpa using hchoice.symm)
    · rw [hcase] at hz hchoice
      have hzf : z ∈ extCodes (bitPrefix a n ++ [false]) := by simpa using hchoice.symm
      exact Set.disjoint_left.mp (extCodes_disjoint _) hzf hz
  -- three consecutive outputs take two values
  let n := T + 2
  have h1 := (key (n - 1) (by omega) (by omega)).2
  have h2 := key n (by omega) (by omega)
  rw [show 2 * (n - 1) + 1 = 2 * n - 1 by omega] at h1
  have hnr1 := (hT (2 * n) (by omega)).2 (2 * n - 1) (by omega) (by omega)
  have hnr2 := (hT (2 * n + 1) (by omega)).2 (2 * n) (by omega) (by omega)
  rcases h2.1 with hA | hA
  · exact hnr1 (h1.trans hA.symm)
  · exact hnr2 (hA.trans h2.2.symm)

/-- NW8: Theorem 3.5's witness (statement of `Results.theorem_3_5_witness`). -/
theorem theorem_3_5_witness_proof :
    Generic.UUS hashClass ∧ NeutrallyKGeneratable .R natOrder 1 hashClass ∧
      ¬ NeutrallyGeneratable .NR natOrder hashClass := by
  refine ⟨?_, hashClass_neutrallyKGeneratable_R, hashClass_not_neutrallyGeneratable_NR⟩
  rintro _ ⟨a, rfl⟩
  rw [← range_hashEnum]
  exact Set.infinite_range_of_injective (hashEnum_strictMono a).injective

end GenLimit.BeyondAdversarialGeneration.Proofs
