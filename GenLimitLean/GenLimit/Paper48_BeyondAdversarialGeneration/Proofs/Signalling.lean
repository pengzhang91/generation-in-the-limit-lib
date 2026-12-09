import GenLimit.Paper48_BeyondAdversarialGeneration.Proofs.Transport
import GenLimit.Support.EnumerationProgress
import GenLimit.Core.NaturalDensity

/-!
# Beyond adversarial generation: signalling by descents (Theorems 3.1, D.2, D.3, Lemma B.4) and Appendix C

The generator of Theorem 3.1 and Lemma B.4 reads only the times at which the
example sequence decreases. Started at time `k`, it outputs `g` of the first
`k` examples until the first descent; afterwards, if the last two descents
are at paper times `d' < d`, it outputs `d - d' - 2` (with `d' = k` before
the second descent). The paper outputs `d - d' - 1`; the extra `1` makes every
stage contain at least one rising example, so that a signal `0` can also be
sent.

The adversary of the active model sends a target string `s` by a stage of
`s + 1` increasing padding strings followed by the previous signal, which is
smaller than all of them. Taking the padding from a sparse part of the target
(positions `2^j` of its increasing enumeration) makes the signals a set of
lower density `1` (Appendix D).

Appendix C: an injective choice of one signal string per language identifies
the language from the first example (Theorem C.2), and then the generator can
list the rest of the language without repetition.
-/

namespace GenLimit.BeyondAdversarialGeneration.Proofs

open GenLimit.BeyondAdversarialGeneration GenLimit.Support

universe u

variable {α : Type u}

/-- Paper time `j ≥ 2` of the history `xs` is a descent: `x_j < x_{j-1}`
(zero-based `xs (j - 1) < xs (j - 2)`). -/
def IsDescentAt {t : ℕ} (xs : Fin t → ℕ) (j : ℕ) : Prop :=
  ∃ h : j - 1 < t, 2 ≤ j ∧ xs ⟨j - 1, h⟩ < xs ⟨j - 2, by omega⟩

/-- The largest descent time `j` with `k < j ≤ n`, or `0` if there is none. -/
noncomputable def lastDescent (k : ℕ) {t : ℕ} (xs : Fin t → ℕ) (n : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (fun j => k < j ∧ IsDescentAt xs j) n

/-- The descent-signalling generator started at time `k` with initial guess `g`. -/
noncomputable def descentGenerator (k : ℕ) (g : (Fin k → ℕ) → ℕ) : Generic.Generator ℕ :=
  fun t xs =>
    if hkt : k ≤ t then
      if lastDescent k xs t = 0 then g fun i => xs ⟨i, lt_of_lt_of_le i.2 hkt⟩
      else
        lastDescent k xs t -
          (if lastDescent k xs (lastDescent k xs t - 1) = 0 then k
            else lastDescent k xs (lastDescent k xs t - 1)) - 2
    else 0

/-- A staged stream for `descentGenerator k`: stage `i + 1` ends at paper time
`d (i + 1) = d i + s (i + 1) + 2`, and the descents after time `k` are exactly
the stage ends. -/
structure IsStaged (k : ℕ) (x : Generic.Stream ℕ) (d s : ℕ → ℕ) : Prop where
  d_zero : d 0 = k
  d_succ : ∀ i, d (i + 1) = d i + s (i + 1) + 2
  descent_iff : ∀ j, k < j → (x (j - 1) < x (j - 2) ↔ ∃ i, j = d (i + 1))

/-- SG1: the outputs of the descent generator on a staged stream. -/
theorem descentGenerator_output_staged {k : ℕ} (hk : 1 ≤ k) (g : (Fin k → ℕ) → ℕ)
    {x : Generic.Stream ℕ} {d s : ℕ → ℕ} (hx : IsStaged k x d s) :
    (∀ t, k ≤ t → t < d 1 → Generic.output (descentGenerator k g) x t = g fun i => x i) ∧
      ∀ i t, d (i + 1) ≤ t → t < d (i + 2) →
        Generic.output (descentGenerator k g) x t = s (i + 1) := by
  sorry

/-- SG2: every infinite `K ⊆ ℕ` has a staged enumeration extending a given
injective prefix `p` from `K`, with first signal any `s₀ ∈ K` outside the
prefix, every signal presented exactly at the end of the next stage, and the
later signals of lower density `1` in `K`. -/
theorem exists_staged_enumeration (k : ℕ) (hk : 1 ≤ k) {K : Set ℕ} (hK : K.Infinite)
    (p : Fin k → ℕ) (hp : Function.Injective p) (hpK : ∀ i, p i ∈ K) (s₀ : ℕ) (hs₀ : s₀ ∈ K)
    (hs₀p : s₀ ∉ Set.range p) :
    ∃ x d s, HallucinationRates.Enumeration x K ∧ (∀ i : Fin k, x i = p i) ∧
      IsStaged k x d s ∧ s 0 = s₀ ∧ (∀ i, s i ∈ K) ∧ (∀ i, x (d (i + 1) - 1) = s i) ∧
      1 ≤ (KleinbergWei.OrderedLanguage.increasing K hK).lowerDensity
        (Set.range fun i => s (i + 1)) := by
  sorry

/-- SG3: Theorem D.2 on `ℕ` for one explicit generator. -/
theorem descentGenerator_activelyGeneratesWithLowerDensity (C : Generic.LanguageClass ℕ)
    (hU : Generic.UUS C) :
    ActivelyGeneratesWithLowerDensity (descentGenerator 1 fun _ => 0) C 1 := by
  sorry

/-- SG4: Theorem D.3 (and Lemma B.4) on `ℕ` for one explicit generator. -/
theorem descentGenerator_activelyKGeneratesWithLowerDensity (k : ℕ) (hk : 1 ≤ k)
    {C : Generic.LanguageClass ℕ} (hU : Generic.UUS C) (g : (Fin k → ℕ) → ℕ)
    (hg : ∀ L ∈ C, ∃ y : Fin k → ℕ, Function.Injective y ∧ (∀ i, y i ∈ L) ∧
      g y ∈ L ∧ g y ∉ Set.range y) :
    ActivelyKGeneratesWithLowerDensity k (descentGenerator k g) C 1 := by
  sorry

/-- SG5: Theorem 3.1. -/
theorem theorem_3_1_proof [Countable α] [Infinite α] (C : Generic.LanguageClass α)
    (hU : Generic.UUS C) : ActivelyGeneratable .R C := by
  sorry

/-- SG6: Lemma B.4. -/
theorem lemma_B_4_proof [Countable α] [Infinite α] (k : ℕ) (hk : 1 ≤ k)
    {C : Generic.LanguageClass α} (hU : Generic.UUS C) (g : (Fin k → α) → α)
    (hg : ∀ L ∈ C, ∃ y : Fin k → α, Function.Injective y ∧ (∀ i, y i ∈ L) ∧
      g y ∈ L ∧ g y ∉ Set.range y) :
    ActivelyKGeneratable .R k C := by
  sorry

/-- SG7: Theorem D.2. -/
theorem theorem_D_2_proof (C : Generic.LanguageClass ℕ) (hU : Generic.UUS C) :
    ∃ G : Generic.Generator ℕ, ActivelyGeneratesWithLowerDensity G C 1 := by
  sorry

/-- SG8: Theorem D.3. -/
theorem theorem_D_3_proof (k : ℕ) (hk : 1 ≤ k) (C : Generic.LanguageClass ℕ)
    (hU : Generic.UUS C) (h : ActivelyKGeneratable .R k C) :
    ∃ G : Generic.Generator ℕ, ActivelyKGeneratesWithLowerDensity k G C 1 := by
  sorry

/-- An infinite countable language has an enumeration starting with any
given injective prefix from it. -/
theorem exists_enumeration_extending [Countable α] {L : Set α} (hL : L.Infinite) (k : ℕ)
    (p : Fin k → α) (hp : Function.Injective p) (hpL : ∀ i, p i ∈ L) :
    ∃ x : Generic.Stream α, HallucinationRates.Enumeration x L ∧ ∀ i : Fin k, x i = p i := by
  classical
  have hR : (L \ Set.range p).Infinite := hL.diff (Set.finite_range p)
  let e := infiniteEnumeration (L \ Set.range p) hR
  have he := infiniteEnumeration_injective (L \ Set.range p) hR
  have hem := infiniteEnumeration_mem (L \ Set.range p) hR
  let x : Generic.Stream α := fun n => if h : n < k then p ⟨n, h⟩ else e (n - k)
  refine ⟨x, ⟨?_, ?_⟩, fun i => by simp [x, i.2]⟩
  · intro a b hab
    simp only [x] at hab
    split_ifs at hab with ha hb hb
    · exact congrArg Fin.val (hp hab)
    · exact absurd ⟨_, hab⟩ (hem (b - k)).2
    · exact absurd ⟨_, hab.symm⟩ (hem (a - k)).2
    · have := he hab
      omega
  · apply Set.Subset.antisymm
    · rintro _ ⟨n, rfl⟩
      simp only [x]
      split_ifs
      · exact hpL _
      · exact (hem _).1
    · intro y hy
      by_cases hyp : y ∈ Set.range p
      · obtain ⟨i, rfl⟩ := hyp
        exact ⟨i, by simp [x, i.2]⟩
      · obtain ⟨m, hm⟩ := infiniteEnumeration_surjective (L \ Set.range p) hR ⟨hy, hyp⟩
        exact ⟨m + k, by simpa [x] using hm⟩

/-- SG9: signal strings of Theorem C.2: one string of each language, all distinct. -/
theorem exists_injective_signals (F : Generic.LanguageFamily α) (hF : ∀ i, (F i).Infinite) :
    ∃ s : ℕ → α, Function.Injective s ∧ ∀ i, s i ∈ F i := by
  classical
  let pick : ℕ → Finset α → α := fun n S => ((hF n).diff S.finite_toSet).nonempty.some
  have hpick : ∀ n S, pick n S ∈ F n ∧ pick n S ∉ S := fun n S =>
    ((hF n).diff S.finite_toSet).nonempty.some_mem
  let S : ℕ → Finset α := fun n =>
    Nat.rec (motive := fun _ => Finset α) ∅ (fun n S => insert (pick n S) S) n
  have hS : ∀ m n, m < n → pick m (S m) ∈ S n := by
    intro m n hmn
    induction n with
    | zero => omega
    | succ n ih =>
      show pick m (S m) ∈ insert (pick n (S n)) (S n)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hmn with h | rfl
      · exact Finset.mem_insert_of_mem (ih h)
      · exact Finset.mem_insert_self _ _
  refine ⟨fun n => pick n (S n), fun a b hab => ?_, fun n => (hpick n (S n)).1⟩
  have hab' : pick a (S a) = pick b (S b) := hab
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact (hpick b (S b)).2 (hab' ▸ hS a b h)
  · exact (hpick a (S a)).2 (hab'.symm ▸ hS b a h)

/-- SG10: Theorem C.2. -/
theorem theorem_C_2_proof [Countable α] (F : Generic.LanguageFamily α)
    (hF : ∀ i, (F i).Infinite) : ActivelyKIdentifiable F 1 := by
  obtain ⟨s, hs, hsF⟩ := exists_injective_signals F hF
  refine ⟨fun t xs => if h : 0 < t then Function.invFun s (xs ⟨0, h⟩) else 0, fun i => ?_⟩
  obtain ⟨x, hx, hx0⟩ := exists_enumeration_extending (hF i) 1 (fun _ => s i)
    (fun a b _ => Subsingleton.elim a b) (fun _ => hsF i)
  refine ⟨x, hx, fun t ht => ?_⟩
  have h0 : x 0 = s i := hx0 0
  simp only [Generic.historyOutput, dif_pos (show 0 < t by omega)]
  rw [show x ((⟨0, by omega⟩ : Fin t) : ℕ) = s i from h0, Function.leftInverse_invFun hs i]

/-- SG11: an indexed family of infinite languages is actively `1`-generatable
without repetition (the remark after Theorem C.2). -/
theorem activelyOneGeneratable_NR_of_family [Countable α] (F : Generic.LanguageFamily α)
    (hF : ∀ i, (F i).Infinite) : ActivelyKGeneratable .NR 1 (Set.range F) := by
  classical
  obtain ⟨s, hs, hsF⟩ := exists_injective_signals F hF
  have hex : ∀ i, ∃ x : Generic.Stream α, HallucinationRates.Enumeration x (F i) ∧
      ∀ j : Fin 1, x j = s i := fun i =>
    exists_enumeration_extending (hF i) 1 (fun _ => s i)
      (fun a b _ => Subsingleton.elim a b) (fun _ => hsF i)
  choose e he he0 using hex
  have : Nonempty α := ⟨s 0⟩
  refine ⟨fun t xs => if h : 0 < t then e (Function.invFun s (xs ⟨0, h⟩)) t
    else Classical.arbitrary α, ?_⟩
  rintro _ ⟨i, rfl⟩
  refine ⟨e i, he i, fun t ht => ?_⟩
  have hout : ∀ t, 1 ≤ t → Generic.output (fun t xs => if h : 0 < t then
      e (Function.invFun s (xs ⟨0, h⟩)) t else Classical.arbitrary α) (e i) t = e i t := by
    intro t ht
    simp only [Generic.output, dif_pos (show 0 < t by omega)]
    rw [show e i ((⟨0, by omega⟩ : Fin t) : ℕ) = s i from he0 i 0,
      Function.leftInverse_invFun hs i]
  refine ⟨⟨?_, ?_⟩, fun r hr hrt => ?_⟩
  · rw [hout t ht, ← (he i).2]
    exact Set.mem_range_self t
  · rw [hout t ht, Generic.mem_sample_iff]
    rintro ⟨r, hr, hre⟩
    exact absurd ((he i).1 hre) (by omega)
  · rw [hout t ht, hout r hr]
    exact fun h => absurd ((he i).1 h) (by omega)

/-- SG12: the remark after Theorem C.2. -/
theorem countable_activelyOneGeneratable_NR_proof [Countable α] [Infinite α]
    {C : Generic.LanguageClass α} (hC : C.Countable) (hU : Generic.UUS C) :
    ActivelyKGeneratable .NR 1 C := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ _ => Classical.arbitrary α, fun L hL => absurd hL (Set.notMem_empty L)⟩
  · obtain ⟨F, rfl⟩ := hC.exists_eq_range hne
    exact activelyOneGeneratable_NR_of_family F fun i => hU _ ⟨i, rfl⟩

end GenLimit.BeyondAdversarialGeneration.Proofs
