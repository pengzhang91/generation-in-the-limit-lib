import GenLimit.Paper35_SpaceEfficientGeneration.Bridges

/-!
# Space-efficient generation: non-vacuity probes

Small facts, proved outright, checking that the definitions are neither
vacuous nor trivially satisfied:
* the one-state learner that outputs `Σ*` uses `0` bits and identifies
  `C_{1,k}` (`Results.constLearner_univ_identifies`), while the one that
  outputs `∅` is hallucination-free but has an infinite gap, so the gap
  condition has content (the remark on p. 4 about index-based generation);
* `≺₁ ⊆ ≺₂`, and `≺₂` is strictly larger;
* the trivial `INDEX_n` protocol shows that Lemma 11 is tight;
* the encoding `enc_k`, the length-threshold automaton, `path` and the
  frame count of Algorithm 1 on small inputs;
* the hypotheses of `Results.lemma_12` can be met with `ℓ ≥ 1`.
-/

namespace GenLimit.SpaceEfficientGeneration.Probes

open GenLimit.SpaceEfficientGeneration GenLimit.SpaceEfficientGeneration.Results

universe u

/-! ## Learners and the gap condition -/

theorem constLearner_usesZeroBits {σ : Type u} (H : FinDFA σ) :
    (constLearner H).UsesAtMostBits 0 := by
  simp [StreamingLearner.UsesAtMostBits]

theorem oneStateDFA_true_lang (σ : Type u) : (oneStateDFA σ true).lang = Set.univ := by
  ext x
  simp [FinDFA.lang, oneStateDFA]

theorem oneStateDFA_false_lang (σ : Type u) : (oneStateDFA σ false).lang = ∅ := by
  ext x
  simp [FinDFA.lang, oneStateDFA]

/-- The learner that always outputs `∅` never hallucinates. -/
theorem emptyLearner_hallucinationFree {σ : Type u} (K : Set (List σ)) (stream : ℕ → List σ)
    (t : ℕ) : (constLearner (oneStateDFA σ false)).hypLang stream t ⊆ K := by
  intro x hx
  simp [StreamingLearner.hypLang, StreamingLearner.hypothesisAt, constLearner,
    oneStateDFA_false_lang] at hx

/-- ... but it does not generate `C_{1,2}` with gap `0` (its gap on `Σ*` is
infinite). -/
theorem emptyLearner_not_generatesWithGap :
    ¬ (constLearner (oneStateDFA Bool false)).GeneratesWithGap (dfaClass Bool 1) 0 := by
  intro h
  obtain ⟨f, hf⟩ := exists_surjective_nat (List Bool)
  have hP : Generic.Presents f Set.univ := Set.range_eq_univ.mpr hf
  have hK : (Set.univ : Set (List Bool)) ∈ dfaClass Bool 1 := by
    rw [dfaClass_one]
    exact Or.inr rfl
  obtain ⟨T, hT⟩ := h _ hK _ hP
  have hgap := (hT T le_rfl).2
  have hempty : (constLearner (oneStateDFA Bool false)).hypLang
      f T = ∅ := by
    simp [StreamingLearner.hypLang, StreamingLearner.hypothesisAt, constLearner,
      oneStateDFA_false_lang]
  rw [hempty, Set.diff_empty, Set.encard_eq_top_iff.mpr Set.infinite_univ] at hgap
  simp at hgap

/-! ## The orders -/

/-- `≺₁ ⊆ ≺₂`: strict inclusion gives `0 = |A \ B| < |B \ A|`. -/
theorem prec2_of_prec1 {α : Type u} {A B : Set α} (h : Prec1 A B) : Prec2 A B := by
  have h0 : A \ B = ∅ := Set.diff_eq_empty.mpr h.1
  obtain ⟨x, hxB, hxA⟩ := Set.exists_of_ssubset h
  refine ⟨by rw [h0]; exact Set.finite_empty, ?_⟩
  rw [h0, Set.encard_empty, pos_iff_ne_zero, Ne, Set.encard_eq_zero]
  exact Set.nonempty_iff_ne_empty.mp ⟨x, hxB, hxA⟩

/-- `≺₂` is strictly larger than `≺₁`: `{0} ≺₂ {1, 2}` although the two sets
are incomparable for inclusion. -/
theorem prec2_not_prec1 : Prec2 ({0} : Set ℕ) {1, 2} ∧ ¬ Prec1 ({0} : Set ℕ) {1, 2} := by
  have h1 : ({0} : Set ℕ) \ {1, 2} = {0} := by
    ext x
    simp only [Set.mem_diff, Set.mem_singleton_iff, Set.mem_insert_iff]
    omega
  have h2 : ({1, 2} : Set ℕ) \ {0} = {1, 2} := by
    ext x
    simp only [Set.mem_diff, Set.mem_singleton_iff, Set.mem_insert_iff]
    omega
  refine ⟨⟨by rw [h1]; exact Set.finite_singleton 0, ?_⟩, ?_⟩
  · rw [h1, h2, Set.encard_singleton, Set.encard_pair (by norm_num)]
    norm_num
  · intro h
    have := h.1 (Set.mem_singleton 0)
    simp at this

/-! ## Lemma 11 is tight -/

/-- Alice sends her whole input: `kⁿ` messages suffice. -/
def trivialIndexProtocol (n k : ℕ) : IndexProtocol n k (Fin n → Fin k) where
  alice x := x
  bob i x := x i

theorem trivialIndexProtocol_correct (n k : ℕ) : (trivialIndexProtocol n k).Correct :=
  fun _ _ => rfl

theorem trivialIndexProtocol_card (n k : ℕ) :
    Fintype.card (Fin n → Fin k) = k ^ n := by
  simp

/-! ## Small computations -/

/-- `enc₂(5)` with three digits is `101`. -/
theorem enc_two_three_five : enc 2 3 5 = [1, 0, 1] := by
  decide

/-- `map(i, q) = i·k + q`: with `k = 3`, `map(1, 2) = 5`. -/
theorem indexMap_example : indexMap 3 1 2 = 5 := rfl

/-- The length-threshold automaton with threshold `2` accepts `[true, false]`
and rejects `[true]`. -/
theorem lengthAtLeastDFA_example :
    [true, false] ∈ (lengthAtLeastDFA Bool 2).lang ∧
      [true] ∉ (lengthAtLeastDFA Bool 2).lang := by
  refine ⟨rfl, ?_⟩
  intro h
  have h' : ((lengthAtLeastDFA Bool 2).dfa.eval [true]).val = 2 := h
  exact absurd h' (by decide)

/-- `path` finds the chain `0 < 1 < 2` with two steps. -/
theorem pathCheck_example : pathCheck (· < ·) [0, 1, 2] 0 2 2 = true := by
  simp [pathCheck]

/-- Four steps keep three frames alive, matching `⌈log₂ 4⌉ + 1`. -/
theorem pathFrames_four : pathFrames 4 = 3 := by
  simp [pathFrames]

/-- The hypotheses of `Results.lemma_12` can be met with `ℓ = 1`: `k = 2`,
`n = p = 1`, `s = 8`, `m = 0`. -/
theorem lemma_12_hypotheses_satisfiable :
    1 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ 2 ^ (1 - 1) ∧ 2 * 1 + 1 + 5 ≤ (8 : ℕ) ∧ 2 ^ 0 < 2 ^ 1 := by
  decide

/-! ## Probes adopted from the step-5 audit

New declarations. Probes 1 and 2: the literal "any `ε > 0`" form of Theorem 4,
and the form without a threshold `s₀`, are false (so the reading `ε ∈ (0, 1]`,
`s ≥ s₀(ε)` is forced). Probe 3: the hypotheses of Theorem 4 can be met.
Probes 4 and 5: the lower bounds are not vacuous, since in the Lean memory model
identification of `C_{s,k}` still needs exponentially many bits, and generation
with any finite gap needs `2^s - 1` states. -/

section AuditProbes

open scoped symmDiff

/-! ## Probe 1: Theorem 4 needs `ε ≤ 1` -/

/-- Theorem 4, first part, with `ε` ranging over all positive reals. -/
def Theorem4AnyEps : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ s₀ : ℕ,
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], 2 ≤ Fintype.card σ →
      ∀ s : ℕ, s₀ ≤ s → ∀ (Mem : Type) [Fintype Mem] (A : StreamingLearner σ Mem)
        (m Δ : ℕ), A.UsesAtMostBits m → A.GeneratesWithGap (dfaClass σ s) Δ →
          (Δ : ℝ) ≤ (Fintype.card σ : ℝ) ^ ((1 - ε) * s) →
            (Fintype.card σ : ℝ) ^ (c * ε * s) ≤ m

theorem three_pow_lt (a s : ℕ) (hs : 1 ≤ s) : 3 ^ a < 2 ^ (2 * a + s) := by
  have h1 : 3 ^ a ≤ 4 ^ a := Nat.pow_le_pow_left (by norm_num) a
  have h2 : 2 ^ (2 * a + s) = 4 ^ a * 2 ^ s := by
    rw [pow_add, pow_mul]; norm_num
  have h3 : 2 ≤ 2 ^ s := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
  have h4 : 0 < 4 ^ a := by positivity
  rw [h2]
  nlinarith

/-- **Probe 1.** For `ε > 1` the hypothesis `Δ ≤ k^{(1-ε)s}` only says
`Δ = 0`, and exponential-space identification meets it with `(k+1)^{c' s}`
bits; so no absolute `c` works for all `ε > 0`. -/
theorem theorem_4_any_eps_false : ¬ Theorem4AnyEps := by
  rintro ⟨c, hc, h⟩
  obtain ⟨c', hc'⟩ := exponential_space_identification.{0}
  have hεpos : (0 : ℝ) < (2 * c' + 1 : ℝ) / c := by positivity
  obtain ⟨s₀, hs₀⟩ := h ((2 * c' + 1 : ℝ) / c) hεpos
  obtain ⟨Mem, inst, A, hbits, hid⟩ := hc' Bool (s₀ + 1) (by omega)
  have hgen := generatesWithGap_zero_of_identifies A hid
  have key := hs₀ Bool (by simp) (s₀ + 1) (by omega) Mem A _ 0 hbits hgen
    (by simp only [Nat.cast_zero]; exact Real.rpow_nonneg (by positivity) _)
  have hcε : c * ((2 * c' + 1 : ℝ) / c) = 2 * c' + 1 := by field_simp
  rw [hcε, Fintype.card_bool] at key
  have hexp : ((2 * (c' : ℝ) + 1) * ((s₀ + 1 : ℕ) : ℝ)) =
      (((2 * (c' * (s₀ + 1)) + (s₀ + 1) : ℕ)) : ℝ) := by
    push_cast; ring
  rw [hexp, Real.rpow_natCast] at key
  have hlt := three_pow_lt (c' * (s₀ + 1)) (s₀ + 1) (by omega)
  have key' : ((2 ^ (2 * (c' * (s₀ + 1)) + (s₀ + 1)) : ℕ) : ℝ) ≤
      (((2 + 1) ^ (c' * (s₀ + 1)) : ℕ) : ℝ) := by
    push_cast; push_cast at key; exact key
  have key'' := Nat.cast_le.mp key'
  norm_num at key''
  omega

/-! ## Probe 2: Theorem 4 needs a threshold `s₀` -/

/-- **Probe 2.** At `s = 1` the one-state learner outputting `Σ*` identifies
`C_{1,k} = {∅, Σ*}` with `0` bits, so the bound cannot hold for all `s ≥ 1`. -/
theorem theorem_4_needs_large_s : ¬ ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], 2 ≤ Fintype.card σ →
      ∀ s : ℕ, 1 ≤ s → ∀ (Mem : Type) [Fintype Mem] (A : StreamingLearner σ Mem)
        (m Δ : ℕ), A.UsesAtMostBits m → A.GeneratesWithGap (dfaClass σ s) Δ →
          (Δ : ℝ) ≤ (Fintype.card σ : ℝ) ^ ((1 - ε) * s) →
            (Fintype.card σ : ℝ) ^ (c * ε * s) ≤ m := by
  rintro ⟨c, _, h⟩
  have := h 1 one_pos le_rfl Bool (by simp) 1 le_rfl Unit
    (constLearner (oneStateDFA Bool true)) 0 0
    (by simp [StreamingLearner.UsesAtMostBits])
    (generatesWithGap_zero_of_identifies _ (constLearner_univ_identifies Bool))
    (by simp only [Nat.cast_zero]; exact Real.rpow_nonneg (by positivity) _)
  rw [Nat.cast_zero] at this
  exact absurd this (not_le.mpr (Real.rpow_pos_of_pos (by simp) _))

/-! ## Probe 3: Theorem 4 is not vacuous -/

/-- **Probe 3a.** For every `ε` and every `s ≥ 1` some learner over `Bool`
satisfies all hypotheses of `Results.theorem_4` (the exponential-space
identifier, with `Δ = 0`). -/
theorem theorem_4_hypotheses_satisfiable (ε : ℝ) (s : ℕ) (hs : 1 ≤ s) :
    ∃ (Mem : Type) (_ : Fintype Mem) (A : StreamingLearner Bool Mem) (m Δ : ℕ),
      A.UsesAtMostBits m ∧ A.GeneratesWithGap (dfaClass Bool s) Δ ∧
        (Δ : ℝ) ≤ (Fintype.card Bool : ℝ) ^ ((1 - ε) * s) := by
  obtain ⟨c', hc'⟩ := exponential_space_identification.{0}
  obtain ⟨Mem, inst, A, hbits, hid⟩ := hc' Bool s hs
  exact ⟨Mem, inst, A, _, 0, hbits, generatesWithGap_zero_of_identifies A hid,
    by simp only [Nat.cast_zero]; exact Real.rpow_nonneg (by positivity) _⟩

/-- **Probe 3b.** The same for `Results.theorem_4_symmDiff`. -/
theorem theorem_4_symmDiff_hypotheses_satisfiable (ε : ℝ) (s : ℕ) (hs : 1 ≤ s) :
    ∃ (Mem : Type) (_ : Fintype Mem) (A : StreamingLearner Bool Mem) (m Δ : ℕ),
      A.UsesAtMostBits m ∧ A.GeneratesWithSymmDiff (dfaClass Bool s) Δ ∧
        (Δ : ℝ) ≤ (Fintype.card Bool : ℝ) ^ ((1 - ε) * s) := by
  obtain ⟨Mem, inst, A, m, Δ, hbits, hgen, hΔ⟩ := theorem_4_hypotheses_satisfiable ε s hs
  exact ⟨Mem, inst, A, m, Δ, hbits, generatesWithSymmDiff_of_generatesWithGap A hgen, hΔ⟩

/-! ## Probe 4: identification needs exponentially many bits, transitions free -/

/-- **Probe 4.** In the Lean model (any transition function, only the number of
persistent states counted), a learner that identifies `C_{s,k}` with `m` bits
has `k^{k^{p-1}} ≤ 2^m` whenever `2p + 5 ≤ s`; i.e. `m ≥ k^{p-1} log₂ k`, about
`k^{(s-7)/2}`. So exponential space is necessary for identification, and the
free transition function does not trivialize the lower bounds. -/
theorem identification_needs_exponential_bits (σ : Type) [Fintype σ] [DecidableEq σ]
    (hk : 2 ≤ Fintype.card σ) {p s m : ℕ} (hp : 1 ≤ p) (hs : 2 * p + 5 ≤ s)
    {Mem : Type} [Fintype Mem] (A : StreamingLearner σ Mem) (hA : A.UsesAtMostBits m)
    (hid : A.IdentifiesInLimit (dfaClass σ s)) :
    Fintype.card σ ^ (Fintype.card σ ^ (p - 1)) ≤ 2 ^ m := by
  by_contra hlt
  push_neg at hlt
  have h := lemma_12 σ hk (n := Fintype.card σ ^ (p - 1)) (ℓ := 0) hp le_rfl (by omega) hlt
    A hA (generatesWithGap_zero_of_identifies A hid)
  simp at h

/-! ## Probe 5: generation with any finite gap needs `2^s - 1` states -/

/-- **Probe 5a.** A learner that generates `C` with a finite gap needs at least
as many memory states as there are languages in `C` with pairwise infinite
symmetric differences (whatever its transition function). -/
theorem card_le_of_pairwise_infinite_symmDiff {σ : Type} [Countable σ] {Mem : Type}
    [Fintype Mem] (A : StreamingLearner σ Mem) {C : Set (Set (List σ))} {Δ : ℕ}
    (hgen : A.GeneratesWithGap C Δ) {ι : Type} [Fintype ι] (F : ι → Set (List σ))
    (hF : ∀ i, F i ∈ C) (hne : ∀ i, (F i).Nonempty)
    (hinf : ∀ i j, i ≠ j → (F i ∆ F j).Infinite) : Fintype.card ι ≤ Fintype.card Mem := by
  classical
  have hstream : ∀ i, ∃ st : ℕ → List σ, GenLimit.Generic.Presents st (F i) := by
    intro i
    obtain ⟨f, hf⟩ := (Set.to_countable (F i)).exists_eq_range (hne i)
    exact ⟨f, hf.symm⟩
  choose st hst using hstream
  have hT : ∀ i, ∃ T, ∀ t, T ≤ t →
      A.hypLang (st i) t ⊆ F i ∧ (F i \ A.hypLang (st i) t).encard ≤ (Δ : ℕ∞) :=
    fun i => hgen (F i) (hF i) (st i) (hst i)
  choose T hT using hT
  refine Fintype.card_le_of_injective (fun i => A.memoryAt (st i) (T i)) ?_
  intro i j hij
  by_contra hne'
  apply hinf i j hne'
  obtain ⟨hi1, hi2⟩ := hT i (T i) le_rfl
  obtain ⟨hj1, hj2⟩ := hT j (T j) le_rfl
  have hL : A.hypLang (st j) (T j) = A.hypLang (st i) (T i) := by
    simp only [StreamingLearner.hypLang, StreamingLearner.hypothesisAt]
    rw [show A.memoryAt (st j) (T j) = A.memoryAt (st i) (T i) from hij.symm]
  rw [hL] at hj1 hj2
  have hfi : (F i \ A.hypLang (st i) (T i)).Finite := Set.finite_of_encard_le_coe hi2
  have hfj : (F j \ A.hypLang (st i) (T i)).Finite := Set.finite_of_encard_le_coe hj2
  refine (hfi.union hfj).subset ?_
  intro x hx
  rcases Set.mem_symmDiff.mp hx with ⟨hxi, hxj⟩ | ⟨hxj, hxi⟩
  · exact Or.inl ⟨hxi, fun h => hxj (hj1 h)⟩
  · exact Or.inr ⟨hxj, fun h => hxi (hi1 h)⟩

/-- The DFA on `Fin s` that counts the length mod `s` and accepts the
residues `r` with `R r = true`. -/
def modDFA (σ : Type) {s : ℕ} (hs : 0 < s) (R : Fin s → Bool) : DFA σ (Fin s) where
  step q _ := ⟨(q.val + 1) % s, Nat.mod_lt _ hs⟩
  start := ⟨0, hs⟩
  accept := {q | R q = true}

theorem modDFA_evalFrom (σ : Type) {s : ℕ} (hs : 0 < s) (R : Fin s → Bool) (w : List σ) :
    ∀ q : Fin s, (modDFA σ hs R).evalFrom q w = ⟨(q.val + w.length) % s, Nat.mod_lt _ hs⟩ := by
  induction w with
  | nil =>
    intro q
    ext
    simp [Nat.mod_eq_of_lt q.isLt]
  | cons a w ih =>
    intro q
    change (modDFA σ hs R).evalFrom ((modDFA σ hs R).step q a) w = _
    rw [ih]
    ext
    simp only [modDFA, List.length_cons, Nat.mod_add_mod]
    congr 1
    omega

theorem mem_langOf_modDFA (σ : Type) {s : ℕ} (hs : 0 < s) (R : Fin s → Bool) (w : List σ) :
    w ∈ langOf (modDFA σ hs R) ↔ R ⟨w.length % s, Nat.mod_lt _ hs⟩ = true := by
  rw [mem_langOf, DFA.eval, modDFA_evalFrom]
  simp [modDFA]

/-- **Probe 5b.** Over a nonempty alphabet, every learner that generates
`C_{s,k}` with any finite gap has at least `2^s - 1` memory states: the
`2^s - 1` nonempty languages `{w : |w| mod s ∈ R}` are in `C_{s,k}` and differ
pairwise on infinitely many strings. -/
theorem generation_needs_states (σ : Type) [Fintype σ] [Nonempty σ] {s : ℕ} (hs : 1 ≤ s)
    {Mem : Type} [Fintype Mem] (A : StreamingLearner σ Mem) {Δ : ℕ}
    (hgen : A.GeneratesWithGap (dfaClass σ s) Δ) : 2 ^ s - 1 ≤ Fintype.card Mem := by
  classical
  have hs0 : 0 < s := hs
  obtain ⟨a⟩ := (inferInstance : Nonempty σ)
  let ι := {R : Fin s → Bool // R ≠ fun _ => false}
  let F : ι → Set (List σ) := fun R => langOf (modDFA σ hs0 R.1)
  have hcard : Fintype.card ι = 2 ^ s - 1 := by
    have h := Fintype.card_subtype_compl (fun R : Fin s → Bool => R = fun _ => false)
    simp only [ι]
    rw [h]
    simp
  rw [← hcard]
  refine card_le_of_pairwise_infinite_symmDiff A hgen F (fun R => ⟨s, le_rfl, _, rfl⟩) ?_ ?_
  · rintro ⟨R, hR⟩
    have : ∃ r, R r = true := by
      by_contra hno
      push_neg at hno
      exact hR (funext fun r => by simpa using hno r)
    obtain ⟨r, hr⟩ := this
    refine ⟨List.replicate r.val a, ?_⟩
    show _ ∈ langOf (modDFA σ hs0 R)
    rw [mem_langOf_modDFA]
    simpa [Nat.mod_eq_of_lt r.isLt] using hr
  · rintro ⟨R, hR⟩ ⟨R', hR'⟩ hne
    have hRR : R ≠ R' := fun h => hne (Subtype.ext h)
    obtain ⟨r, hr⟩ := Function.ne_iff.mp hRR
    let g : ℕ → List σ := fun j => List.replicate (r.val + s * j) a
    have hg : Function.Injective g := by
      intro j j' h
      have := congrArg List.length h
      simp only [g, List.length_replicate] at this
      have : s * j = s * j' := by omega
      exact Nat.eq_of_mul_eq_mul_left hs0 this
    refine Set.infinite_of_injective_forall_mem hg (fun j => ?_)
    have hmod : (r.val + s * j) % s = r.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
    have hfin : (⟨(r.val + s * j) % s, Nat.mod_lt _ hs0⟩ : Fin s) = r := Fin.ext hmod
    rw [Set.mem_symmDiff]
    simp only [F, mem_langOf_modDFA, g, List.length_replicate, hfin]
    cases h1 : R r <;> cases h2 : R' r <;> simp_all

/-- **Probe 5c.** In bits: generation with any finite gap needs `m ≥ s - 1`. -/
theorem generation_needs_bits (σ : Type) [Fintype σ] [Nonempty σ] {s m : ℕ} (hs : 1 ≤ s)
    {Mem : Type} [Fintype Mem] (A : StreamingLearner σ Mem) (hA : A.UsesAtMostBits m) {Δ : ℕ}
    (hgen : A.GeneratesWithGap (dfaClass σ s) Δ) : s ≤ m + 1 := by
  have h1 := (generation_needs_states σ hs A hgen).trans hA
  have h2 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have h3 : 2 ^ s ≤ 2 ^ (m + 1) := by rw [pow_succ]; omega
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h3

end AuditProbes

end GenLimit.SpaceEfficientGeneration.Probes
