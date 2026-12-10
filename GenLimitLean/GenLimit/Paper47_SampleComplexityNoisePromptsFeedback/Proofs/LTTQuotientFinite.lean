import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Proofs.LTTQuotient

/-!
# Paper 47 proofs: Appendix E.1's LTT quotient over a finite alphabet

Blueprint id QF (added after step 3). The frozen supporting statement
`Results.lttProfile_quotient` is stated for an arbitrary alphabet and is
refuted at `σ = ℕ` by `lttProfile_quotient_false`. The paper (p. 20,
"LTT languages") works over a finite alphabet `Σ`; this file proves that
form, `lttProfile_quotient_of_fintype`, following the paper's proof.

Write `λ` for the longest rule word (`1` if there is none), `Pr` for the
front, `Su` for the back, and `Pr'` for the part of `Pr` beyond `p`.

* Continuations `x` with `|x| ≥ max(λ - 1, |Su|)`: the back is unchanged,
  and the occurrences of a rule word `w` in `p · x` that do not lie in `x`
  depend only on `p` and the prefix `y` of `x` of length `λ - 1`.
* For each `y ∈ Σ^{λ-1}` compatible with `Pr'`, the profile `P_y` has front
  the longer of `Pr'` and `y`, back `Su`, and each rule `(w, θ t)` replaced
  by `(w, θ t')` with `t' = t - o_w(p) - c_w(y)`. When `t' < 0` the rule is
  dropped if `θ ∈ {≥, >}` and `P_y` is omitted if `θ ∈ {<, ≤, =}`; these are
  all five comparisons of `LTT.Comparison`. Thresholds are natural numbers,
  so `t' < 0` is tested as `t < o_w(p) + c_w(y)` before subtracting.
* The shorter continuations form the exceptional set `E`.

Then `|P_y| ≤ |P| + λ - 1 < 2|P|`, and there are finitely many `P_y`
because `Σ` is finite.
-/

namespace GenLimit.SampleComplexityNPF.Proofs

open GenLimit.ComplexityBarriers GenLimit.ComplexityBarriers.LTT
open GenLimit.SampleComplexityNPF
open scoped Classical

variable {σ : Type*}

/-! ## The width `λ` -/

/-- Appendix E.1: `λ`, the length of the longest rule word, or `1` when
there is no rule. (Taking the maximum with `1` changes `λ` only when every
rule word is empty; then `λ - 1 = 0` either way.) -/
def e1Width (P : Profile σ) : ℕ := (P.rules.map fun c => c.word.length).foldr max 1

theorem word_length_le_e1Width {P : Profile σ} {c : Constraint σ} (hc : c ∈ P.rules) :
    c.word.length ≤ e1Width P := by
  unfold e1Width
  suffices h : ∀ cs : List (Constraint σ), c ∈ cs →
      c.word.length ≤ (cs.map fun c => c.word.length).foldr max 1 from h _ hc
  intro cs hcs
  induction cs with
  | nil => cases hcs
  | cons d cs ih =>
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp hcs with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

/-- `λ ≤ |P|` in the strong form used for `|P_y| < 2|P|`. -/
theorem e1Width_le (P : Profile σ) :
    e1Width P ≤ 1 + (P.rules.map fun c => 5 + c.word.length + c.bound).sum := by
  unfold e1Width
  suffices h : ∀ cs : List (Constraint σ), (cs.map fun c => c.word.length).foldr max 1 ≤
      1 + (cs.map fun c => 5 + c.word.length + c.bound).sum from h _
  intro cs
  induction cs with
  | nil => simp
  | cons d cs ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    apply max_le <;> omega

/-! ## Occurrences gained from the prompt -/

/-- Appendix E.1: `o_w(p) + c_w(y)`, the occurrences of the rule word in
`p · y` that do not lie inside `y`. -/
noncomputable def e1Gain (p y : List σ) (c : Constraint σ) : ℕ :=
  occurrences c.word (p ++ y) - occurrences c.word y

/-- A straddling occurrence of a word of length at most `|y| + 1` ends
inside `y`. -/
theorem occurrences_shift_succ (u p y z : List σ) (hy : u.length ≤ y.length + 1) :
    occurrences u (p ++ (y ++ z)) + occurrences u y =
      occurrences u (y ++ z) + occurrences u (p ++ y) := by
  induction z using List.reverseRecOn with
  | nil => simp only [List.append_nil]; omega
  | append_singleton z a ih =>
    rw [← List.append_assoc y z [a], ← List.append_assoc p (y ++ z) [a], occurrences_snoc,
      occurrences_snoc]
    have key : (u <:+ p ++ (y ++ z) ++ [a]) ↔ (u <:+ y ++ z ++ [a]) := by
      rw [List.append_assoc p]
      exact suffix_append_left_iff p
        (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    by_cases h : u <:+ y ++ z ++ [a]
    · have h' := key.mpr h
      simp only [h, h', if_true]
      omega
    · have h' : ¬ (u <:+ p ++ (y ++ z) ++ [a]) := fun h'' => h (key.mp h'')
      simp only [h, h', if_false]
      omega

theorem occurrences_append_e1Gain {c : Constraint σ} {p y : List σ} (z : List σ)
    (hy : c.word.length ≤ y.length + 1) :
    occurrences c.word (p ++ (y ++ z)) = occurrences c.word (y ++ z) + e1Gain p y c := by
  have h1 := occurrences_shift_succ c.word p y z hy
  have h2 := occurrences_le_prefix c.word p y
  unfold e1Gain
  omega

/-! ## Comparisons under a threshold shift -/

/-- The comparisons `≥` and `>`, which every count satisfies once the
shifted threshold is negative. -/
def e1Upward : Comparison → Bool
  | .ge => true
  | .gt => true
  | .lt => false
  | .le => false
  | .eq => false

theorem test_add_of_le (θ : Comparison) {n g t : ℕ} (h : g ≤ t) :
    θ.test (n + g) t ↔ θ.test n (t - g) := by
  cases θ <;> simp only [Comparison.test] <;> omega

theorem test_add_of_lt (θ : Comparison) {n g t : ℕ} (h : t < g) :
    θ.test (n + g) t ↔ e1Upward θ = true := by
  cases θ <;>
    simp only [Comparison.test, e1Upward, Bool.false_eq_true, iff_false, iff_true, not_lt,
      not_le] <;> omega

/-! ## The profiles `P_y` -/

/-- One of two lists is a prefix of the other. -/
def PrefixCompatible (a b : List σ) : Prop := a <+: b ∨ b <+: a

/-- The longer of two lists (the second on ties). -/
def e1Longer (a b : List σ) : List σ := if a.length ≤ b.length then b else a

theorem e1Longer_prefix_iff {a b x : List σ} (h : PrefixCompatible a b) :
    e1Longer a b <+: x ↔ a <+: x ∧ b <+: x := by
  unfold e1Longer
  split_ifs with hl
  · have hab : a <+: b := by
      rcases h with h | h
      · exact h
      · exact List.prefix_of_prefix_length_le (List.prefix_refl a) h hl
    exact ⟨fun hb => ⟨hab.trans hb, hb⟩, fun hx => hx.2⟩
  · have hba : b <+: a := by
      rcases h with h | h
      · exact List.prefix_of_prefix_length_le (List.prefix_refl b) h (by omega)
      · exact h
    exact ⟨fun ha => ⟨ha, hba.trans ha⟩, fun hx => hx.1⟩

/-- Appendix E.1: the shifted rule `(w, θ t')` with `t' = t - o_w(p) - c_w(y)`,
or nothing when `t' < 0`. -/
noncomputable def e1ShiftedRule (p y : List σ) (c : Constraint σ) : Option (Constraint σ) :=
  if e1Gain p y c ≤ c.bound then some ⟨c.word, c.cmp, c.bound - e1Gain p y c⟩ else none

/-- Appendix E.1: the profile `P_y`, with front the longer of `Pr'` and `y`,
back `Su`, and the shifted rules. -/
noncomputable def e1Profile (P : Profile σ) (p y : List σ) : Profile σ :=
  ⟨e1Longer (P.front.drop p.length) y, P.back, P.rules.filterMap (e1ShiftedRule p y)⟩

/-- Appendix E.1: `P_y` is omitted when some rule with `θ ∈ {<, ≤, =}` gets
`t' < 0`. -/
def E1Omitted (P : Profile σ) (p y : List σ) : Prop :=
  ∃ c ∈ P.rules, c.bound < e1Gain p y c ∧ e1Upward c.cmp = false

/-- All words of length exactly `n` over a finite alphabet. -/
noncomputable def wordsOfLength [Fintype σ] (n : ℕ) : List (List σ) :=
  ((shortWords σ (n + 1)).filter fun w => w.length = n).toList

theorem mem_wordsOfLength [Fintype σ] {n : ℕ} {w : List σ} :
    w ∈ wordsOfLength n ↔ w.length = n := by
  rw [wordsOfLength, Finset.mem_toList, Finset.mem_filter, mem_shortWords]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨by omega, h⟩

/-- Appendix E.1: the list of profiles `P_y`, one for each `y ∈ Σ^{λ-1}`
compatible with `Pr'` and not omitted; empty when neither of `p` and `Pr`
is a prefix of the other. -/
noncomputable def e1Profiles [Fintype σ] (P : Profile σ) (p : List σ) : List (Profile σ) :=
  if PrefixCompatible p P.front then
    ((wordsOfLength (e1Width P - 1)).filter fun y =>
      decide (PrefixCompatible (P.front.drop p.length) y ∧ ¬ E1Omitted P p y)).map
        (e1Profile P p)
  else []

theorem e1ShiftedRule_sum (p y : List σ) (cs : List (Constraint σ)) :
    ((cs.filterMap (e1ShiftedRule p y)).map fun c => 5 + c.word.length + c.bound).sum ≤
      (cs.map fun c => 5 + c.word.length + c.bound).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    by_cases h : e1Gain p y c ≤ c.bound
    · rw [List.filterMap_cons_some (b := ⟨c.word, c.cmp, c.bound - e1Gain p y c⟩)
        (by simp only [e1ShiftedRule, if_pos h])]
      simp only [List.map_cons, List.sum_cons]
      omega
    · rw [List.filterMap_cons_none (by simp only [e1ShiftedRule, if_neg h])]
      simp only [List.map_cons, List.sum_cons]
      omega

/-- `|P_y| ≤ |P| + λ - 1 < 2|P|`. -/
theorem e1Profile_size_lt (P : Profile σ) (p : List σ) {y : List σ}
    (hy : y.length = e1Width P - 1) : (e1Profile P p y).size < 2 * P.size := by
  have hsz : P.size = 7 + P.front.length + P.back.length +
      (P.rules.map fun c => 5 + c.word.length + c.bound).sum := rfl
  have hQ : (e1Profile P p y).size = 7 + (e1Longer (P.front.drop p.length) y).length +
      P.back.length +
      ((P.rules.filterMap (e1ShiftedRule p y)).map fun c => 5 + c.word.length + c.bound).sum :=
    rfl
  have hrs := e1ShiftedRule_sum p y P.rules
  have hw := e1Width_le P
  have hl : (e1Longer (P.front.drop p.length) y).length ≤ P.front.length + y.length := by
    unfold e1Longer
    split_ifs <;> simp only [List.length_drop] at * <;> omega
  omega

/-! ## The two inclusions -/

/-- Every word of a listed `P_y` is a continuation of `p` in `P`. -/
theorem mem_of_mem_e1Profile {P : Profile σ} {p y x : List σ}
    (hp : PrefixCompatible p P.front) (hy : y.length = e1Width P - 1)
    (hc : PrefixCompatible (P.front.drop p.length) y) (hu : ¬ E1Omitted P p y)
    (hx : x ∈ (e1Profile P p y).language) : p ++ x ∈ P.language := by
  obtain ⟨hf, hb, hr⟩ := hx
  obtain ⟨hf1, hf2⟩ := (e1Longer_prefix_iff hc).mp hf
  obtain ⟨z, rfl⟩ := hf2
  refine ⟨?_, hb.trans (List.suffix_append p _), ?_⟩
  · rcases hp with hp | hp
    · have he : p ++ P.front.drop p.length = P.front := List.prefix_iff_eq_append.mp hp
      rw [← he]
      exact (List.prefix_append_right_inj p).mpr hf1
    · exact hp.trans (List.prefix_append p _)
  · intro c hcm
    have hw : c.word.length ≤ y.length + 1 := by
      have := word_length_le_e1Width hcm
      omega
    rw [occurrences_append_e1Gain z hw]
    by_cases hg : e1Gain p y c ≤ c.bound
    · have hm : (⟨c.word, c.cmp, c.bound - e1Gain p y c⟩ : Constraint σ) ∈
          P.rules.filterMap (e1ShiftedRule p y) :=
        List.mem_filterMap.mpr ⟨c, hcm, by simp only [e1ShiftedRule, if_pos hg]⟩
      exact (test_add_of_le c.cmp hg).mpr (hr _ hm)
    · push_neg at hg
      refine (test_add_of_lt c.cmp hg).mpr ?_
      by_contra hne
      exact hu ⟨c, hcm, hg, by simpa using hne⟩

/-- Every long continuation of `p` in `P` lies in the listed `P_y` with
`y` its prefix of length `λ - 1`. -/
theorem mem_e1Profile {P : Profile σ} {p x : List σ} (hx : p ++ x ∈ P.language)
    (hlen : e1Width P - 1 ≤ x.length) (hback : P.back.length ≤ x.length) :
    PrefixCompatible p P.front ∧
      PrefixCompatible (P.front.drop p.length) (x.take (e1Width P - 1)) ∧
      ¬ E1Omitted P p (x.take (e1Width P - 1)) ∧
      x ∈ (e1Profile P p (x.take (e1Width P - 1))).language := by
  obtain ⟨hf, hb, hr⟩ := hx
  have hyx : x.take (e1Width P - 1) <+: x := List.take_prefix _ _
  have hylen : (x.take (e1Width P - 1)).length = e1Width P - 1 := by
    rw [List.length_take]
    omega
  obtain ⟨z, hz⟩ := hyx
  have hp : PrefixCompatible p P.front :=
    List.prefix_or_prefix_of_prefix (List.prefix_append p x) hf
  have hrest : P.front.drop p.length <+: x := by
    have := hf.drop p.length
    rwa [List.drop_left] at this
  have hc : PrefixCompatible (P.front.drop p.length) (x.take (e1Width P - 1)) :=
    List.prefix_or_prefix_of_prefix hrest (List.take_prefix _ _)
  have hocc : ∀ c ∈ P.rules, occurrences c.word (p ++ x) =
      occurrences c.word x + e1Gain p (x.take (e1Width P - 1)) c := by
    intro c hcm
    have hw : c.word.length ≤ (x.take (e1Width P - 1)).length + 1 := by
      have := word_length_le_e1Width hcm
      omega
    have := occurrences_append_e1Gain (p := p) z hw
    rwa [hz] at this
  refine ⟨hp, hc, ?_, ?_⟩
  · rintro ⟨c, hcm, hg, hup⟩
    have := hr c hcm
    rw [hocc c hcm, test_add_of_lt c.cmp hg, hup] at this
    exact Bool.false_ne_true this
  · refine ⟨(e1Longer_prefix_iff hc).mpr ⟨hrest, List.take_prefix _ _⟩,
      (suffix_append_left_iff p hback).mp hb, ?_⟩
    intro c' hc'
    obtain ⟨c, hcm, hs⟩ := List.mem_filterMap.mp hc'
    unfold e1ShiftedRule at hs
    split_ifs at hs with hg
    cases hs
    have := hr c hcm
    rw [hocc c hcm] at this
    exact (test_add_of_le c.cmp hg).mp this

/-! ## The finite-alphabet quotient theorem -/

/-- Appendix E.1 (p. 20), LTT languages, over a finite alphabet (as in the
paper): the quotient of a profile language by `p` is a finite union of
profile languages of size less than twice the original, together with
strings shorter than the original size. This is the frozen
`Results.lttProfile_quotient` with `[Fintype σ]` added; over an arbitrary
alphabet that statement is refuted by `lttProfile_quotient_false`
(`σ = ℕ`). -/
theorem lttProfile_quotient_of_fintype {σ : Type*} [Fintype σ] (P : LTT.Profile σ)
    (p : List σ) :
    ∃ Qs : List (LTT.Profile σ), (∀ Q ∈ Qs, Q.size < 2 * P.size) ∧
      ∃ E : Set (List σ), (∀ w ∈ E, w.length < P.size) ∧
        quotient P.language p = {w | ∃ Q ∈ Qs, w ∈ Q.language} ∪ E := by
  have hsz : P.size = 7 + P.front.length + P.back.length +
      (P.rules.map fun c => 5 + c.word.length + c.bound).sum := rfl
  have hw := e1Width_le P
  refine ⟨e1Profiles P p, ?_,
    {x | x.length < max (e1Width P - 1) P.back.length ∧ p ++ x ∈ P.language}, ?_, ?_⟩
  · intro Q hQ
    unfold e1Profiles at hQ
    split_ifs at hQ with hp
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hQ
      exact e1Profile_size_lt P p (mem_wordsOfLength.mp (List.mem_filter.mp hy).1)
    · simp at hQ
  · rintro x ⟨hx, -⟩
    rcases max_choice (e1Width P - 1) P.back.length with h | h <;> rw [h] at hx <;> omega
  · ext x
    constructor
    · intro hx
      by_cases hshort : x.length < max (e1Width P - 1) P.back.length
      · exact Or.inr ⟨hshort, hx⟩
      · left
        rw [not_lt, max_le_iff] at hshort
        obtain ⟨hp, hc, hu, hmem⟩ := mem_e1Profile hx hshort.1 hshort.2
        refine ⟨e1Profile P p (x.take (e1Width P - 1)), ?_, hmem⟩
        unfold e1Profiles
        rw [if_pos hp]
        apply List.mem_map_of_mem
        rw [List.mem_filter]
        refine ⟨mem_wordsOfLength.mpr ?_, by simp only [hc, hu, not_false_eq_true, and_self,
          decide_true]⟩
        rw [List.length_take]
        omega
    · rintro (⟨Q, hQ, hxQ⟩ | ⟨-, hx⟩)
      · unfold e1Profiles at hQ
        split_ifs at hQ with hp
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hQ
          obtain ⟨hy1, hy2⟩ := List.mem_filter.mp hy
          rw [decide_eq_true_eq] at hy2
          exact mem_of_mem_e1Profile hp (mem_wordsOfLength.mp hy1) hy2.1 hy2.2 hxQ
        · simp at hQ
      · exact hx

end GenLimit.SampleComplexityNPF.Proofs
