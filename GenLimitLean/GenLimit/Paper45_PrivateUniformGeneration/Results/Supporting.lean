import GenLimit.Paper45_PrivateUniformGeneration.RobustClosure
import GenLimit.Paper45_PrivateUniformGeneration.Proofs.InteriorPointOne
import GenLimit.Paper45_PrivateUniformGeneration.Proofs.Cores
import GenLimit.Paper45_PrivateUniformGeneration.Proofs.Exclusion
import GenLimit.Paper45_PrivateUniformGeneration.Proofs.HellyObstruction
import GenLimit.Paper45_PrivateUniformGeneration.Proofs.BinaryBranching
import GenLimit.Paper45_PrivateUniformGeneration.Examples
import GenLimit.Paper02_LearningTheory.Prediction

/-!
# Private uniform generation: supporting results

Wang and Ye, *Private Uniform Language Generation*, arXiv:2611.00797v1.
Cited results, structural lemmas of Sections 4–6, the example classes of
Appendices A, C and D, and unnumbered claims. The main results are in
`Results.Overview`.

Standing hypotheses follow the paper: `[Countable X]` where countability is
used, `C.Nonempty` and `Generic.UUS C` (languages are infinite). Section 5
also assumes `NBDim(C) < ∞`, and Sections 5.2–5.4 assume `0 ≤ CDim(C) < ∞`;
these are explicit hypotheses below.
-/

namespace GenLimit.PrivateUniformGeneration.Results

open MeasureTheory GenLimit.Generic GenLimit.PrivateUniformGeneration
open scoped ENNReal

universe u

variable {X : Type u}

/-! ## Section 3: non-private uniform generation -/

/-- Theorem 3.3 ([RLT25]), in this paper's randomized one-shot model
(Definition 3.1): uniform generatability is equivalent to finite closure
dimension. -/
theorem theorem_3_3 [Countable X] {C : LanguageClass X} (hne : C.Nonempty) (hU : UUS C) :
    UniformlyGeneratableRand C ↔ HasFiniteClosureDimension C := by
  rw [hasFiniteClosureDimension_iff_exists_cdimLT']
  constructor
  · rintro ⟨n, A, hA⟩
    exact ⟨n, cdimLT_of_uniformGenerator hA⟩
  · rintro ⟨n, h⟩
    exact ⟨n, uniformGenerator_of_cdimLT h⟩

/-- Claim after Theorem 1.3 (p. 3): `CDim(C) + 1` is the exact sample size of
non-private uniform generation. A uniform generator with sample size `n`
exists if and only if `CDim(C) < n`. -/
theorem uniform_generator_exists_iff [Countable X] {C : LanguageClass X}
    (hne : C.Nonempty) (hU : UUS C) (n : ℕ) :
    (∃ A : SetMechanism X n, IsUniformGenerator C n A) ↔ CDimLT C n :=
  ⟨fun ⟨_, hA⟩ => cdimLT_of_uniformGenerator hA, uniformGenerator_of_cdimLT⟩

/-- Under pure privacy, a null event for one dataset is null for every
dataset (change one entry at a time). -/
theorem pure_null_transfer {n : ℕ} {ε : ℝ} {A : SetMechanism X n} (hp : IsPrivate ε 0 A)
    {E : Set (Set X)} (hE : MeasurableSet E) (u v : Fin n → X) (hu : A.law u E = 0) :
    A.law v E = 0 := by
  let w : ℕ → Fin n → X := fun k i => if i.val < k then v i else u i
  have hw : ∀ k, A.law (w k) E = 0 := by
    intro k
    induction k with
    | zero => simpa [w] using hu
    | succ k ih =>
      by_cases hk : k < n
      · have hnb : Privacy.Neighbors (w (k + 1)) (w k) := by
          refine ⟨⟨k, hk⟩, fun i hi => ?_⟩
          have hik : i.val ≠ k := fun h => hi (Fin.ext h)
          simp only [w]
          by_cases h1 : i.val < k
          · rw [if_pos h1, if_pos (by omega)]
          · rw [if_neg h1, if_neg (by omega)]
        have hle := hp (w (k + 1)) (w k) hnb E hE
        rw [ih, mul_zero, ENNReal.ofReal_zero, add_zero] at hle
        exact le_antisymm hle (zero_le _)
      · have heq : w (k + 1) = w k := funext fun i => by
          simp only [w]
          rw [if_pos (by omega), if_pos (by omega)]
        rw [heq]
        exact ih
  have hv : w n = v := funext fun i => by
    simp only [w]
    rw [if_pos i.2]
  rw [← hv]
  exact hw n

/-- Claim in Section 1.1 (p. 3): under pure differential privacy no algorithm
with sample size `n ≥ 1` succeeds almost surely, so pure privacy is
incompatible with Definition 3.1. -/
theorem pure_private_impossible [Countable X] {C : LanguageClass X}
    (hne : C.Nonempty) (hU : UUS C) {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) :
    ¬ ∃ A : SetMechanism X n, IsPrivate ε 0 A ∧ IsUniformGenerator C n A := by
  classical
  rintro ⟨A, hp, hA⟩
  obtain ⟨L, hL⟩ := hne
  have hLinf := hU L hL
  have hseq : ∀ x ∈ L, ∃ S : Fin n → X, Function.Injective S ∧ Set.range S ⊆ L ∧
      S ⟨0, hn⟩ = x := by
    intro x hx
    let g := (hLinf.diff (Set.finite_singleton x)).natEmbedding
    refine ⟨fun i => if i.val = 0 then x else (g i.val).1, ?_, ?_, by simp⟩
    · intro i j hij
      simp only at hij
      by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
      · exact Fin.ext (hi.trans hj.symm)
      · rw [if_pos hi, if_neg hj] at hij
        exact absurd hij.symm (g j.val).2.2
      · rw [if_neg hi, if_pos hj] at hij
        exact absurd hij (g i.val).2.2
      · rw [if_neg hi, if_neg hj] at hij
        exact Fin.ext (g.injective (Subtype.val_injective hij))
    · rintro _ ⟨i, rfl⟩
      simp only
      split_ifs
      · exact hx
      · exact (g i.val).2.1
  have hnull : ∀ x ∈ L, ∀ S : Fin n → X, A.law S {Z | x ∈ Z} = 0 := by
    intro x hx S
    obtain ⟨Sx, hinj, hSL, hS0⟩ := hseq x hx
    apply pure_null_transfer hp (measurableSet_mem x) Sx S
    haveI := A.prob Sx
    have h1 := hA L hL Sx hinj hSL
    have hc : A.law Sx {Z | Z.Infinite ∧ Z ⊆ L \ Set.range Sx}ᶜ = 0 :=
      (prob_compl_eq_zero_iff (measurableSet_infinite_subset _)).2 h1
    refine measure_mono_null (t := {Z | Z.Infinite ∧ Z ⊆ L \ Set.range Sx}ᶜ) ?_ hc
    intro Z hZ hZ'
    exact (hZ'.2 hZ).2 ⟨⟨0, hn⟩, hS0⟩
  obtain ⟨x0, hx0⟩ := hLinf.nonempty
  obtain ⟨S0, hinj0, hSL0, -⟩ := hseq x0 hx0
  haveI := A.prob S0
  have h1 := hA L hL S0 hinj0 hSL0
  have hU0 : A.law S0 (⋃ x ∈ L, {Z : Set X | x ∈ Z}) = 0 :=
    (measure_biUnion_null_iff (Set.to_countable L)).2 fun x hx => hnull x hx S0
  have hmono : A.law S0 {Z | Z.Infinite ∧ Z ⊆ L \ Set.range S0} ≤
      A.law S0 (⋃ x ∈ L, {Z : Set X | x ∈ Z}) := by
    refine measure_mono fun Z hZ => ?_
    obtain ⟨y, hy⟩ := hZ.1.nonempty
    exact Set.mem_biUnion (hZ.2 hy).1 hy
  rw [h1, hU0] at hmono
  exact absurd hmono (by norm_num)

/-! ## Section 4 and the intersection closure -/

/-- Every language is in `C∞∩` (Section 4, used in Lemma 4.8). -/
theorem subset_infClosure {C : LanguageClass X} (hU : UUS C) : C ⊆ infClosure C :=
  subset_infClosure' hU

/-- Section 2 (p. 4): `C∞∩` contains every infinite closure `⟨T⟩_C`. -/
theorem commonCore_mem_infClosure {C : LanguageClass X} {T : Finset X}
    (hT : (versionSpace C T).Nonempty) (hinf : (commonCore C T).Infinite) :
    commonCore C T ∈ infClosure C :=
  commonCore_mem_infClosure' hT hinf

/-- Section 6 (p. 21), first consequence: if `K ∈ C∞∩` contains `T`, then
`⟨T⟩_C ⊆ K`. -/
theorem commonCore_subset_of_mem_infClosure {C : LanguageClass X} {K : Set X}
    (hK : K ∈ infClosure C) {T : Finset X} (hTK : (↑T : Set X) ⊆ K) :
    commonCore C T ⊆ K :=
  commonCore_subset_of_mem_infClosure' hK hTK

/-- Section 6 (p. 21), second consequence: a nonempty subfamily of `C∞∩` with
infinite intersection has its intersection in `C∞∩`. -/
theorem sInter_mem_infClosure {C : LanguageClass X} {F : Set (Set X)}
    (hF : F ⊆ infClosure C) (hne : F.Nonempty) (hinf : (⋂₀ F).Infinite) :
    ⋂₀ F ∈ infClosure C :=
  sInter_mem_infClosure' hF hne hinf

/-- Fact 4.3: ranks and `k`-ranks are monotone on `C∞∩`. -/
theorem fact_4_3 {C : LanguageClass X} {H K : Set X}
    (hH : H ∈ infClosure C) (hK : K ∈ infClosure C) (hHK : H ⊆ K) :
    rank C H ≤ rank C K ∧ ∀ k : ℕ, 2 ≤ k → krank C k H ≤ krank C k K :=
  ⟨krank_mono_label hK hHK, fun _ _ => krank_mono_label hK hHK⟩

/-- Lemma 4.7: `h_fin(C∞∩) ≤ NBDim(C) + 1`. -/
theorem lemma_4_7 (C : LanguageClass X) : hfin (infClosure C) ≤ NBDim C + 1 :=
  hfin_infClosure_le C

/-- Lemma 4.8: `h_fin(C) = h_fin(C∞∩)`. -/
theorem lemma_4_8 {C : LanguageClass X} (hU : UUS C) : hfin C = hfin (infClosure C) :=
  hfin_eq_hfin_infClosure hU

/-! ## Section 5.1: cores and profiles (standing assumption `NBDim(C) < ∞`) -/

/-- Lemma 5.2: the core of a member of `C∞∩` is in `C∞∩`. The standing
assumption `NBDim(C) < ∞` is needed: in the class of open rational intervals
every subinterval of `(0,1)` has infinite rank and their intersection is empty. -/
theorem lemma_5_2 {C : LanguageClass X} (hD : NBDim C ≠ ⊤) {K : Set X}
    (hK : K ∈ infClosure C) : core C K ∈ infClosure C :=
  core_mem_infClosure hD hK

/-- Lemma 5.3: for nested `H ⊆ K` of equal rank, `core(K) ⊆ core(H)`; if also
`ρ(core(K)) = ρ(H)`, the cores are equal. -/
theorem lemma_5_3 {C : LanguageClass X} (hD : NBDim C ≠ ⊤) {H K : Set X}
    (hH : H ∈ infClosure C) (hK : K ∈ infClosure C) (hHK : H ⊆ K)
    (hrank : rank C H = rank C K) :
    core C K ⊆ core C H ∧ (rank C (core C K) = rank C H → core C H = core C K) := by
  have h1 : core C K ⊆ core C H := Set.sInter_subset_sInter fun T ⟨hT1, hT2, hT3⟩ =>
    ⟨hT1, hT2.trans hHK, hT3.trans hrank⟩
  refine ⟨h1, fun hr => le_antisymm ?_ h1⟩
  exact Set.sInter_subset_of_mem
    ⟨lemma_5_2 hD hK, Set.sInter_subset_of_mem ⟨hH, hHK, hrank⟩, hr⟩

/-- Definitions 5.4 and 5.5: the fuelled `profile` and `iteratedCore` satisfy
the paper's recursive equations on `C∞∩` when `NBDim(C) < ∞`. -/
theorem profile_spec {C : LanguageClass X} (hD : NBDim C ≠ ⊤) {K : Set X}
    (hK : K ∈ infClosure C) :
    profile C K = (if rank C (core C K) = rank C K then [(rank C K).toNat]
      else (rank C K).toNat :: profile C (core C K)) ∧
    iteratedCore C K = (if rank C (core C K) = rank C K then core C K
      else iteratedCore C (core C K)) := by
  obtain ⟨r', hr'⟩ : ∃ r', (rank C K).toNat = r' + 1 :=
    ⟨_, (Nat.sub_add_cancel (one_le_toNat_rank hD hK)).symm⟩
  have e1 : profile C K = profileAux C (r' + 1) K := by rw [profile, hr']
  have e2 : iteratedCore C K = iterCoreAux C (r' + 1) K := by rw [iteratedCore, hr']
  rw [e1, e2]
  simp only [profileAux, iterCoreAux]
  split_ifs with heq
  · exact ⟨rfl, rfl⟩
  · have hcK := lemma_5_2 hD hK
    have hle : (rank C (core C K)).toNat ≤ r' := by
      have := toNat_rank_core_lt hD hK heq
      omega
    exact ⟨by rw [profileAux_eq_profile hD hcK hle],
      iterCoreAux_eq_iteratedCore hD hcK hle⟩

/-- After Definition 5.5 (p. 12): `core*(K) ∈ C∞∩` and `core*(K) ⊆ K`. -/
theorem iteratedCore_mem {C : LanguageClass X} (hD : NBDim C ≠ ⊤) {K : Set X}
    (hK : K ∈ infClosure C) :
    iteratedCore C K ∈ infClosure C ∧ iteratedCore C K ⊆ K := by
  suffices ∀ (r : ℕ) (K : Set X), K ∈ infClosure C → (rank C K).toNat = r →
      iteratedCore C K ∈ infClosure C ∧ iteratedCore C K ⊆ K from this _ K hK rfl
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro K hK hr
    rw [(profile_spec hD hK).2]
    have hcK := lemma_5_2 hD hK
    split_ifs with heq
    · exact ⟨hcK, core_subset hK⟩
    · have hlt := toNat_rank_core_lt hD hK heq
      rw [hr] at hlt
      obtain ⟨h1, h2⟩ := ih _ hlt (core C K) hcK rfl
      exact ⟨h1, h2.trans (core_subset hK)⟩

theorem Xi_zero : Xi 0 = {[]} := by
  ext σ
  simp only [Xi, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨-, h⟩
    rcases σ with _ | ⟨a, σ⟩
    · rfl
    · have := h a (by simp)
      omega
  · rintro rfl
    simp

theorem Xi_succ (d : ℕ) : Xi (d + 1) = Xi d ∪ (List.cons (d + 1)) '' Xi d := by
  ext σ
  simp only [Xi, Set.mem_setOf_eq, Set.mem_union, Set.mem_image]
  constructor
  · rintro ⟨hp, hb⟩
    by_cases hmem : d + 1 ∈ σ
    · right
      rcases σ with _ | ⟨a, τ⟩
      · simp at hmem
      · rw [List.pairwise_cons] at hp
        have ha : a = d + 1 := by
          rcases List.mem_cons.1 hmem with h | h
          · exact h.symm
          · have h1 := hp.1 _ h
            have h2 := (hb a (by simp)).2
            omega
        subst ha
        refine ⟨τ, ⟨hp.2, fun x hx => ⟨(hb x (by simp [hx])).1, ?_⟩⟩, rfl⟩
        have := hp.1 x hx
        omega
    · left
      refine ⟨hp, fun x hx => ⟨(hb x hx).1, ?_⟩⟩
      have := (hb x hx).2
      have : x ≠ d + 1 := fun h => hmem (h ▸ hx)
      omega
  · rintro (⟨hp, hb⟩ | ⟨τ, ⟨hp, hb⟩, rfl⟩)
    · exact ⟨hp, fun x hx => ⟨(hb x hx).1, by have := (hb x hx).2; omega⟩⟩
    · refine ⟨List.pairwise_cons.2 ⟨fun x hx => ?_, hp⟩, fun x hx => ?_⟩
      · have := (hb x hx).2
        omega
      · rcases List.mem_cons.1 hx with rfl | hx
        · refine ⟨?_, ?_⟩ <;> omega
        · have := hb x hx
          refine ⟨?_, ?_⟩ <;> omega

/-- Section 5.1 (p. 12): `|Ξ_d| = 2^d`. -/
theorem Xi_ncard (d : ℕ) : (Xi d).Finite ∧ (Xi d).ncard = 2 ^ d := by
  induction d with
  | zero => rw [Xi_zero]; simp
  | succ d ih =>
    obtain ⟨hf, hc⟩ := ih
    have hdisj : Disjoint (Xi d) ((List.cons (d + 1)) '' Xi d) := by
      rw [Set.disjoint_left]
      rintro σ ⟨_, hb⟩ ⟨τ, _, rfl⟩
      have := (hb (d + 1) (by simp)).2
      omega
    have hinj : Set.InjOn (List.cons (d + 1)) (Xi d) :=
      fun _ _ _ _ h => List.cons_injective h
    rw [Xi_succ]
    refine ⟨hf.union (hf.image _), ?_⟩
    rw [Set.ncard_union_eq hdisj hf (hf.image _), Set.ncard_image_of_injOn hinj, hc, pow_succ]
    ring

/-- Members of `Ξ_d` do not start with `d + 1`. -/
theorem head_ne_of_mem_Xi {d : ℕ} {σ : List ℕ} (h : σ ∈ Xi d) : σ.head? ≠ some (d + 1) := by
  intro hh
  rcases σ with _ | ⟨a, σ⟩
  · simp at hh
  · simp only [List.head?_cons, Option.some.injEq] at hh
    have := (h.2 a (by simp)).2
    omega

/-- `⪯_{d+1}` restricted to `Ξ_d` is `⪯_d` (one step). -/
theorem profLEb_succ_of_mem {d : ℕ} {σ τ : List ℕ} (hσ : σ ∈ Xi d) (hτ : τ ∈ Xi d) :
    profLEb (d + 1) σ τ = profLEb d σ τ := by
  simp [profLEb, head_ne_of_mem_Xi hσ, head_ne_of_mem_Xi hτ]

/-- A sequence starting with `d + 1` precedes every member of `Ξ_d`. -/
theorem profLEb_succ_cons_left {d : ℕ} {a τ : List ℕ} (hτ : τ ∈ Xi d) :
    profLEb (d + 1) ((d + 1) :: a) τ = true := by
  simp [profLEb, head_ne_of_mem_Xi hτ]

/-- No member of `Ξ_d` precedes a sequence starting with `d + 1`. -/
theorem profLEb_succ_cons_right {d : ℕ} {σ b : List ℕ} (hσ : σ ∈ Xi d) :
    profLEb (d + 1) σ ((d + 1) :: b) = false := by
  simp [profLEb, head_ne_of_mem_Xi hσ]

/-- Two sequences starting with `d + 1`: the third case of the order. -/
theorem profLEb_succ_cons_cons {d : ℕ} {a b : List ℕ} :
    profLEb (d + 1) ((d + 1) :: a) ((d + 1) :: b) =
      (b.isEmpty || (!a.isEmpty && profLEb d b a)) := by
  simp [profLEb]

/-- `Ξ_d ⊆ Ξ_{d'}` for `d ≤ d'`. -/
theorem Xi_mono {d d' : ℕ} (h : d ≤ d') : Xi d ⊆ Xi d' :=
  fun _ hσ => ⟨hσ.1, fun a ha => ⟨(hσ.2 a ha).1, (hσ.2 a ha).2.trans h⟩⟩

/-- Section 5.1 (p. 12): `⪯_d` is a total order on `Ξ_d`, with the empty
sequence as greatest element. -/
theorem profLE_total_order (d : ℕ) :
    (∀ σ ∈ Xi d, ProfLE d σ σ) ∧
    (∀ σ ∈ Xi d, ∀ τ ∈ Xi d, ProfLE d σ τ → ProfLE d τ σ → σ = τ) ∧
    (∀ σ ∈ Xi d, ∀ τ ∈ Xi d, ∀ ρ ∈ Xi d, ProfLE d σ τ → ProfLE d τ ρ → ProfLE d σ ρ) ∧
    (∀ σ ∈ Xi d, ∀ τ ∈ Xi d, ProfLE d σ τ ∨ ProfLE d τ σ) ∧
    (∀ σ ∈ Xi d, ProfLE d σ []) := by
  induction d with
  | zero =>
    rw [Xi_zero]
    simp only [Set.mem_singleton_iff, ProfLE, profLEb]
    refine ⟨fun _ _ => trivial, ?_, fun _ _ _ _ _ _ _ _ => trivial, fun _ _ _ _ => Or.inl trivial,
      fun _ _ => trivial⟩
    rintro σ rfl τ rfl - -
    rfl
  | succ d ih =>
    obtain ⟨hr, ha, ht, hto, htop⟩ := ih
    have hmem : ∀ σ ∈ Xi (d + 1), σ ∈ Xi d ∨ ∃ a ∈ Xi d, σ = (d + 1) :: a := by
      intro σ hσ
      rw [Xi_succ] at hσ
      rcases hσ with h | ⟨a, ha, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨a, ha, rfl⟩
    simp only [ProfLE] at *
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro σ hσ
      rcases hmem σ hσ with h | ⟨a, ha', rfl⟩
      · rw [profLEb_succ_of_mem h h]; exact hr σ h
      · rw [profLEb_succ_cons_cons]
        cases a with
        | nil => rfl
        | cons x a => simp [hr _ ha']
    · intro σ hσ τ hτ h1 h2
      rcases hmem σ hσ with hs | ⟨a, ha', rfl⟩ <;> rcases hmem τ hτ with hτ' | ⟨b, hb', rfl⟩
      · rw [profLEb_succ_of_mem hs hτ'] at h1
        rw [profLEb_succ_of_mem hτ' hs] at h2
        exact ha σ hs τ hτ' h1 h2
      · rw [profLEb_succ_cons_right hs] at h1; exact absurd h1 (by simp)
      · rw [profLEb_succ_cons_right hτ'] at h2; exact absurd h2 (by simp)
      · rw [profLEb_succ_cons_cons] at h1 h2
        congr 1
        cases a with
        | nil =>
          cases b with
          | nil => rfl
          | cons y b => simp at h1
        | cons x a =>
          cases b with
          | nil => simp at h2
          | cons y b =>
            simp only [List.isEmpty_cons, Bool.false_or, Bool.not_false, Bool.true_and] at h1 h2
            exact (ha _ ha' _ hb' h2 h1)
    · intro σ hσ τ hτ ρ hρ h1 h2
      rcases hmem σ hσ with hs | ⟨a, ha', rfl⟩ <;> rcases hmem τ hτ with hτ' | ⟨b, hb', rfl⟩ <;>
        rcases hmem ρ hρ with hρ' | ⟨c, hc', rfl⟩
      · rw [profLEb_succ_of_mem hs hτ'] at h1
        rw [profLEb_succ_of_mem hτ' hρ'] at h2
        rw [profLEb_succ_of_mem hs hρ']
        exact ht _ hs _ hτ' _ hρ' h1 h2
      · rw [profLEb_succ_cons_right hτ'] at h2; exact absurd h2 (by simp)
      · rw [profLEb_succ_cons_right hs] at h1; exact absurd h1 (by simp)
      · rw [profLEb_succ_cons_right hs] at h1; exact absurd h1 (by simp)
      · exact profLEb_succ_cons_left hρ'
      · rw [profLEb_succ_cons_right hτ'] at h2; exact absurd h2 (by simp)
      · exact profLEb_succ_cons_left hρ'
      · rw [profLEb_succ_cons_cons] at h1 h2 ⊢
        cases c with
        | nil => rfl
        | cons z c =>
          cases b with
          | nil => simp at h2
          | cons y b =>
            cases a with
            | nil => simp at h1
            | cons x a =>
              simp only [List.isEmpty_cons, Bool.false_or, Bool.not_false, Bool.true_and] at h1 h2 ⊢
              exact ht _ hc' _ hb' _ ha' h2 h1
    · intro σ hσ τ hτ
      rcases hmem σ hσ with hs | ⟨a, ha', rfl⟩ <;> rcases hmem τ hτ with hτ' | ⟨b, hb', rfl⟩
      · rw [profLEb_succ_of_mem hs hτ', profLEb_succ_of_mem hτ' hs]
        exact hto σ hs τ hτ'
      · exact Or.inr (profLEb_succ_cons_left hs)
      · exact Or.inl (profLEb_succ_cons_left hτ')
      · rw [profLEb_succ_cons_cons, profLEb_succ_cons_cons]
        cases a with
        | nil => right; rfl
        | cons x a =>
          cases b with
          | nil => left; rfl
          | cons y b =>
            simp only [List.isEmpty_cons, Bool.false_or, Bool.not_false, Bool.true_and]
            exact (hto _ hb' _ ha').imp id id
    · intro σ hσ
      rcases hmem σ hσ with hs | ⟨a, ha', rfl⟩
      · rw [profLEb_succ_of_mem hs ⟨List.Pairwise.nil, by simp⟩]
        exact htop σ hs
      · exact profLEb_succ_cons_left ⟨List.Pairwise.nil, by simp⟩

/-- Fact 5.6 without the hypothesis `1 ≤ d`. -/
theorem profLE_restrict {d d' : ℕ} (hdd : d ≤ d') {σ τ : List ℕ}
    (hσ : σ ∈ Xi d) (hτ : τ ∈ Xi d) : ProfLE d' σ τ ↔ ProfLE d σ τ := by
  induction d', hdd using Nat.le_induction with
  | base => rfl
  | succ d' hd ih =>
    simp only [ProfLE] at *
    rw [profLEb_succ_of_mem (Xi_mono hd hσ) (Xi_mono hd hτ)]
    exact ih

/-- Fact 5.6: for `d' ≥ d ≥ 1`, the restriction of `⪯_{d'}` to `Ξ_d` is `⪯_d`. -/
theorem fact_5_6 {d d' : ℕ} (hd : 1 ≤ d) (hdd : d ≤ d') {σ τ : List ℕ}
    (hσ : σ ∈ Xi d) (hτ : τ ∈ Xi d) : ProfLE d' σ τ ↔ ProfLE d σ τ :=
  profLE_restrict hdd hσ hτ

/-- Profiles are strictly decreasing, nonempty, with entries in `[1, ρ(K)]`. -/
theorem profile_props {C : LanguageClass X} (hD : NBDim C ≠ ⊤) :
    ∀ (r : ℕ) (K : Set X), K ∈ infClosure C → (rank C K).toNat = r →
      (profile C K).Pairwise (· > ·) ∧ (∀ a ∈ profile C K, 1 ≤ a ∧ a ≤ r) ∧
        profile C K ≠ [] := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro K hK hr
    have h1 := one_le_toNat_rank hD hK
    rw [(profile_spec hD hK).1]
    split_ifs with heq
    · refine ⟨List.pairwise_singleton _ _, fun a ha => ?_, List.cons_ne_nil _ _⟩
      rw [List.mem_singleton] at ha
      constructor <;> omega
    · have hcK := lemma_5_2 hD hK
      have hlt := toNat_rank_core_lt hD hK heq
      rw [hr] at hlt
      obtain ⟨hp, hb, -⟩ := ih _ hlt (core C K) hcK rfl
      refine ⟨List.pairwise_cons.2 ⟨fun a ha => ?_, hp⟩, fun a ha => ?_, List.cons_ne_nil _ _⟩
      · have := (hb a ha).2
        omega
      · rcases List.mem_cons.1 ha with rfl | ha
        · constructor <;> omega
        · have := hb a ha
          constructor <;> omega

/-- Before Lemma 5.7 (p. 13): every profile lies in `Ξ_{NBDim(C)} ∖ {()}`. -/
theorem profile_mem_Xi {C : LanguageClass X} {D : ℕ} (hD : NBDim C = D) {K : Set X}
    (hK : K ∈ infClosure C) : profile C K ∈ Xi D ∧ profile C K ≠ [] := by
  have hD' : NBDim C ≠ ⊤ := by
    rw [hD]
    exact ENat.coe_ne_top D
  obtain ⟨hp, hb, hne⟩ := profile_props hD' _ K hK rfl
  have hle : (rank C K).toNat ≤ D := by
    have h1 : rank C K ≤ NBDim C := krank_le_NBDimK hK
    rw [hD, ← ENat.coe_toNat (rank_ne_top hD' hK)] at h1
    exact_mod_cast h1
  exact ⟨⟨hp, fun a ha => ⟨(hb a ha).1, (hb a ha).2.trans hle⟩⟩, hne⟩

/-- Profiles lie in `Ξ_{ρ(K)}`. -/
theorem profile_mem_Xi_rank {C : LanguageClass X} (hD : NBDim C ≠ ⊤) {K : Set X}
    (hK : K ∈ infClosure C) : profile C K ∈ Xi (rank C K).toNat := by
  obtain ⟨hp, hb, -⟩ := profile_props hD _ K hK rfl
  exact ⟨hp, hb⟩

/-- Ranks on `C∞∩` are monotone, as natural numbers. -/
theorem toNat_rank_mono {C : LanguageClass X} (hD : NBDim C ≠ ⊤) {H K : Set X}
    (hK : K ∈ infClosure C) (hHK : H ⊆ K) :
    (rank C H).toNat ≤ (rank C K).toNat :=
  ENat.toNat_le_toNat (krank_mono_label hK hHK) (rank_ne_top hD hK)

/-- The paper's induction for Lemma 5.7 at level `ρ(K)`. -/
theorem profLE_rank_of_subset {C : LanguageClass X} (hD : NBDim C ≠ ⊤) :
    ∀ (r : ℕ) (H K : Set X), H ∈ infClosure C → K ∈ infClosure C → H ⊆ K →
      (rank C K).toNat = r → ProfLE r (profile C K) (profile C H) := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro H K hH hK hHK hr
    have hK1 := one_le_toNat_rank hD hK
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    have hle := toNat_rank_mono hD hK hHK
    have hsK := (profile_spec hD hK).1
    have hsH := (profile_spec hD hH).1
    have hpH := profile_mem_Xi_rank hD hH
    rcases Nat.lt_or_ge (rank C H).toNat (r' + 1) with hlt | hge
    · have hpH' : profile C H ∈ Xi r' := Xi_mono (by omega) hpH
      rw [ProfLE, hsK, hr]
      split_ifs <;> exact profLEb_succ_cons_left hpH'
    · have hrk : rank C H = rank C K := by
        rw [← ENat.coe_toNat (rank_ne_top hD hH), ← ENat.coe_toNat (rank_ne_top hD hK)]
        congr 1
        omega
      have hrH : (rank C H).toNat = r' + 1 := by omega
      obtain ⟨h53a, -⟩ := lemma_5_3 hD hH hK hHK hrk
      have hcK := lemma_5_2 hD hK
      have hcH := lemma_5_2 hD hH
      by_cases hcHe : rank C (core C H) = rank C H
      · rw [ProfLE, hsH, if_pos hcHe, hsK, hrH, hr]
        split_ifs <;> simp [profLEb_succ_cons_cons]
      · have hcKe : rank C (core C K) ≠ rank C K := by
          intro h
          apply hcHe
          apply le_antisymm (krank_mono_label hH (core_subset hH))
          show rank C H ≤ rank C (core C H)
          rw [hrk, ← h]
          exact krank_mono_label hcH h53a
        rw [ProfLE, hsH, if_neg hcHe, hsK, if_neg hcKe, hrH, hr, profLEb_succ_cons_cons]
        have hltc := toNat_rank_core_lt hD hH hcHe
        have hih := ih _ (by omega) (core C K) (core C H) hcK hcH h53a rfl
        have hpcK := profile_mem_Xi_rank hD hcK
        have hpcH := profile_mem_Xi_rank hD hcH
        have hle2 := toNat_rank_mono hD hcH h53a
        have hih' := (profLE_restrict (d' := r') (by omega) hpcH (Xi_mono hle2 hpcK)).2 hih
        obtain ⟨x, l, hxl⟩ := List.exists_cons_of_ne_nil
          (profile_props hD _ (core C K) hcK rfl).2.2
        rw [ProfLE, hxl] at hih'
        rw [hxl]
        simp [hih']

/-- Lemma 5.7: profiles are monotone, `H ⊆ K ⇒ profile(K) ⪯ profile(H)`. -/
theorem lemma_5_7 {C : LanguageClass X} {D : ℕ} (hD : NBDim C = D) {H K : Set X}
    (hH : H ∈ infClosure C) (hK : K ∈ infClosure C) (hHK : H ⊆ K) :
    ProfLE D (profile C K) (profile C H) := by
  have hD' : NBDim C ≠ ⊤ := by
    rw [hD]
    exact ENat.coe_ne_top D
  have h := profLE_rank_of_subset hD' _ H K hH hK hHK rfl
  have hpK := profile_mem_Xi_rank hD' hK
  have hpH := Xi_mono (toNat_rank_mono hD' hK hHK) (profile_mem_Xi_rank hD' hH)
  have hle : (rank C K).toNat ≤ D := by
    have h1 : rank C K ≤ NBDim C := krank_le_NBDimK hK
    rw [hD, ← ENat.coe_toNat (rank_ne_top hD' hK)] at h1
    exact_mod_cast h1
  exact (profLE_restrict hle hpK hpH).2 h

/-- Lemma 5.8: nested sets with equal profiles have equal iterated cores. -/
theorem lemma_5_8 {C : LanguageClass X} (hD : NBDim C ≠ ⊤) {H K : Set X}
    (hH : H ∈ infClosure C) (hK : K ∈ infClosure C) (hHK : H ⊆ K)
    (hprof : profile C H = profile C K) : iteratedCore C H = iteratedCore C K := by
  suffices ∀ (r : ℕ) (H K : Set X), H ∈ infClosure C → K ∈ infClosure C → H ⊆ K →
      (rank C K).toNat = r → profile C H = profile C K →
        iteratedCore C H = iteratedCore C K from
    this _ H K hH hK hHK rfl hprof
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro H K hH hK hHK hr hprof
    have hsH := profile_spec hD hH
    have hsK := profile_spec hD hK
    have hrk : rank C H = rank C K := by
      have h1 : (profile C H).head? = some (rank C H).toNat := by
        rw [hsH.1]
        split_ifs <;> rfl
      have h2 : (profile C K).head? = some (rank C K).toNat := by
        rw [hsK.1]
        split_ifs <;> rfl
      rw [hprof, h2] at h1
      have h3 := Option.some.inj h1
      rw [← ENat.coe_toNat (rank_ne_top hD hH), ← ENat.coe_toNat (rank_ne_top hD hK), h3]
    obtain ⟨h53a, h53b⟩ := lemma_5_3 hD hH hK hHK hrk
    rw [hsH.2, hsK.2]
    by_cases hcK : rank C (core C K) = rank C K
    · have hcH : rank C (core C H) = rank C H := by
        by_contra hne
        have h4 := hprof
        rw [hsH.1, hsK.1, if_neg hne, if_pos hcK] at h4
        exact (profile_props hD _ (core C H) (lemma_5_2 hD hH) rfl).2.2 (List.cons.inj h4).2
      rw [if_pos hcH, if_pos hcK]
      exact h53b (hcK.trans hrk.symm)
    · have hcH : rank C (core C H) ≠ rank C H := by
        intro heq
        have h4 := hprof
        rw [hsH.1, hsK.1, if_pos heq, if_neg hcK] at h4
        exact (profile_props hD _ (core C K) (lemma_5_2 hD hK) rfl).2.2 (List.cons.inj h4).2.symm
      rw [if_neg hcH, if_neg hcK]
      have hp' : profile C (core C K) = profile C (core C H) := by
        have h4 := hprof
        rw [hsH.1, hsK.1, if_neg hcH, if_neg hcK] at h4
        exact (List.cons.inj h4).2.symm
      have hlt : (rank C (core C H)).toNat < r := by
        have h5 := toNat_rank_core_lt hD hH hcH
        rw [hrk, hr] at h5
        exact h5
      exact (ih _ hlt (core C K) (core C H) (lemma_5_2 hD hK) (lemma_5_2 hD hH) h53a rfl
        hp').symm

/-! ## Sections 5.2–5.3: robust closures and profile blocks

Standing data: `c = CDim(C) ≥ 0` (`HasClosureDimension C c` with
`(⋂₀ C).Finite`), `h = h_fin(C)`, `D = NBDim(C)`. -/

/-- Section 5.2 (p. 14): if `CDim(C) ≥ 0` then `h_fin(C) ≥ 2`. -/
theorem two_le_hfin {C : LanguageClass X} (hne : C.Nonempty) (hU : UUS C)
    (hfin0 : (⋂₀ C).Finite) : 2 ≤ hfin C := by
  by_contra hlt
  push_neg at hlt
  have hge : (1 : ℕ∞) ≤ hfin C := le_iInf₂ fun h hP => by exact_mod_cast hP.1
  have hnt : hfin C ≠ ⊤ := ne_top_of_lt hlt
  have h1 : hfin C = ((1 : ℕ) : ℕ∞) := by
    rw [← ENat.coe_toNat hnt] at hlt hge ⊢
    have a : (hfin C).toNat < 2 := by exact_mod_cast hlt
    have b : 1 ≤ (hfin C).toNat := by exact_mod_cast hge
    congr 1
    omega
  obtain ⟨-, hH⟩ := hellyAtMost_of_hfin_eq h1
  obtain ⟨G, hGC, ⟨L, hLG⟩, hGc, hGfin⟩ := hH C le_rfl hne hfin0
  have hsub : L ⊆ ⋂₀ G := by
    refine Set.subset_sInter fun L' hL' => ?_
    have : L = L' := Set.encard_le_one_iff.1 (by exact_mod_cast hGc) L L' hLG hL'
    rw [this]
  exact hU L (hGC hLG) (hGfin.subset hsub)

/-- `⟨T⟩_C` is monotone in `T`. -/
theorem commonCore_anti {C : LanguageClass X} {T T' : Finset X} (h : T' ⊆ T) :
    commonCore C T' ⊆ commonCore C T :=
  fun _ hx L hL => hx L ⟨hL.1, (Finset.coe_subset.2 h).trans hL.2⟩

/-- Lemma 5.10: in the second case of Definition 5.9 the robust closure is in
`C∞∩`. -/
theorem lemma_5_10 {C : LanguageClass X} (hne : C.Nonempty) (hU : UUS C) {c h : ℕ}
    (hc : HasClosureDimension C c) (hfin0 : (⋂₀ C).Finite) (hh : hfin C = h)
    {Shat : Finset X} {t : ℕ} (hsize : c + h * t < Shat.card)
    (hR : (robustFamily C Shat t).Nonempty) :
    robustClosure C c h Shat t ∈ infClosure C := by
  classical
  have h1 : 1 ≤ h := by
    have : (1 : ℕ∞) ≤ hfin C := le_iInf₂ fun h' hP => by exact_mod_cast hP.1
    rw [hh] at this
    exact_mod_cast this
  have hnot : ¬ Shat.card ≤ c + h * t := not_le.2 hsize
  have hcardT : ∀ T ∈ robustFamily C Shat t, c < T.card := by
    intro T hT
    have := hT.2.1
    have : t ≤ h * t := Nat.le_mul_of_pos_left t h1
    omega
  have hcoreinf : ∀ T ∈ robustFamily C Shat t, (commonCore C T).Infinite := by
    intro T hT
    obtain ⟨L, hL, hTL⟩ := hT.2.2
    exact hc.1 T (hcardT T hT) ⟨L, hL, hTL⟩
  set F : Set (Set X) := (fun T => commonCore C T) '' robustFamily C Shat t with hFdef
  have hF : F ⊆ infClosure C := by
    rintro _ ⟨T, hT, rfl⟩
    obtain ⟨L, hL, hTL⟩ := hT.2.2
    exact commonCore_mem_infClosure' ⟨L, hL, hTL⟩ (hcoreinf T hT)
  have hFne : F.Nonempty := hR.image _
  have hinf : (⋂₀ F).Infinite := by
    intro hfinF
    obtain ⟨-, hH⟩ := hellyAtMost_of_hfin_eq hh
    obtain ⟨G, hGF, hGne, hGc, hGfin⟩ := hellyAtMost_infClosure hH F hF hFne hfinF
    have hGfinite : G.Finite := Set.finite_of_encard_le_coe hGc
    have hpick : ∀ K ∈ G, ∃ T ∈ robustFamily C Shat t, commonCore C T = K :=
      fun K hK => hGF hK
    choose τ hτR hτK using hpick
    set Tstar : Finset X := Shat.filter (fun x => ∀ K (hK : K ∈ G), x ∈ τ K hK) with hTs
    have hsd : Shat \ Tstar ⊆ hGfinite.toFinset.biUnion
        (fun K => if hK : K ∈ G then Shat \ τ K hK else ∅) := by
      intro x hx
      rw [Finset.mem_sdiff, hTs, Finset.mem_filter] at hx
      push_neg at hx
      obtain ⟨K, hK, hxK⟩ := hx.2 hx.1
      rw [Finset.mem_biUnion]
      refine ⟨K, hGfinite.mem_toFinset.2 hK, ?_⟩
      rw [dif_pos hK, Finset.mem_sdiff]
      exact ⟨hx.1, hxK⟩
    have hcard1 : (Shat \ Tstar).card ≤ h * t := by
      refine (Finset.card_le_card hsd).trans (Finset.card_biUnion_le.trans ?_)
      have hle : ∀ K ∈ hGfinite.toFinset,
          (if hK : K ∈ G then Shat \ τ K hK else ∅).card ≤ t := by
        intro K hK
        rw [dif_pos (hGfinite.mem_toFinset.1 hK)]
        have hR' := hτR K (hGfinite.mem_toFinset.1 hK)
        rw [Finset.card_sdiff_of_subset hR'.1]
        have := hR'.2.1
        omega
      calc ∑ K ∈ hGfinite.toFinset, (if hK : K ∈ G then Shat \ τ K hK else ∅).card
          ≤ ∑ K ∈ hGfinite.toFinset, t := Finset.sum_le_sum hle
        _ = hGfinite.toFinset.card * t := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ h * t := by
          apply Nat.mul_le_mul_right
          have : (hGfinite.toFinset.card : ℕ∞) ≤ h := by
            rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
            exact hGc
          exact_mod_cast this
    have hTsub : Tstar ⊆ Shat := Finset.filter_subset _ _
    have hcardTs : c < Tstar.card := by
      have := Finset.card_sdiff_of_subset hTsub
      have := Finset.card_le_card hTsub
      omega
    obtain ⟨K0, hK0⟩ := hGne
    have hTsK0 : Tstar ⊆ τ K0 hK0 := fun x hx => (Finset.mem_filter.1 hx).2 K0 hK0
    obtain ⟨L, hL, hTL⟩ := (hτR K0 hK0).2.2
    have hcons : (versionSpace C Tstar).Nonempty :=
      ⟨L, hL, (Finset.coe_subset.2 hTsK0).trans hTL⟩
    apply hc.1 Tstar hcardTs hcons
    refine hGfin.subset (Set.subset_sInter fun K hK => ?_)
    rw [← hτK K hK]
    exact commonCore_anti (fun x hx => (Finset.mem_filter.1 hx).2 K hK)
  unfold robustClosure
  rw [if_neg hnot, if_pos hR]
  have : (⋂ T ∈ robustFamily C Shat t, commonCore C T) = ⋂₀ F := by
    rw [hFdef, Set.sInter_image]
  rw [this]
  exact sInter_mem_infClosure' hF hFne hinf

/-- `h = h_fin(C)` is at least one. -/
theorem one_le_of_hfin_eq {C : LanguageClass X} {h : ℕ} (hh : hfin C = h) : 1 ≤ h := by
  have : (1 : ℕ∞) ≤ hfin C := le_iInf₂ fun h' hP => by exact_mod_cast hP.1
  rw [hh] at this
  exact_mod_cast this

/-- Every robust closure is in `C∞∩`, empty, or the whole space. -/
theorem robustClosure_mem {C : LanguageClass X} (hne : C.Nonempty) (hU : UUS C) {c h : ℕ}
    (hc : HasClosureDimension C c) (hfin0 : (⋂₀ C).Finite) (hh : hfin C = h)
    (Sh : Finset X) (t : ℕ) :
    robustClosure C c h Sh t ∈ infClosure C ∪ {∅, Set.univ} := by
  classical
  by_cases hA : Sh.card ≤ c + h * t
  · refine Or.inr (Or.inl ?_)
    unfold robustClosure
    rw [if_pos hA]
  · by_cases hR : (robustFamily C Sh t).Nonempty
    · exact Or.inl (lemma_5_10 hne hU hc hfin0 hh (not_le.1 hA) hR)
    · refine Or.inr (Or.inr ?_)
      unfold robustClosure
      rw [if_neg hA, if_neg hR]
      rfl

/-- The proof of Lemma 5.11 for supports `Ŝ, Ŝ'` with `|Ŝ ∖ Ŝ'| ≤ 1`. -/
theorem robustClosure_succ_subset [DecidableEq X] {C : LanguageClass X} {c h : ℕ} (h1 : 1 ≤ h)
    {Sh Sh' : Finset X} (hd : (Sh \ Sh').card ≤ 1) (t : ℕ) :
    robustClosure C c h Sh (t + 1) ⊆ robustClosure C c h Sh' t := by
  have hcard : Sh.card ≤ Sh'.card + 1 := by
    have := Finset.card_le_card_sdiff_add_card (s := Sh) (t := Sh')
    omega
  unfold robustClosure
  by_cases hA : Sh.card ≤ c + h * (t + 1)
  · rw [if_pos hA]
    exact Set.empty_subset _
  rw [if_neg hA]
  have hB : ¬ Sh'.card ≤ c + h * t := by
    intro hB
    apply hA
    rw [Nat.mul_succ]
    omega
  rw [if_neg hB]
  by_cases hR' : (robustFamily C Sh' t).Nonempty
  swap
  · rw [if_neg hR']
    exact Set.subset_univ _
  rw [if_pos hR']
  have hht : t + 1 ≤ h * (t + 1) := Nat.le_mul_of_pos_left _ h1
  have hpick : ∀ T' ∈ robustFamily C Sh' t, ∃ T ∈ robustFamily C Sh (t + 1), T ⊆ T' := by
    rintro T' ⟨hT'S, hT'c, L, hL, hT'L⟩
    have hsd : Sh \ T' ⊆ (Sh \ Sh') ∪ (Sh' \ T') := by
      intro x hx
      rw [Finset.mem_sdiff] at hx
      rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff]
      by_cases hxS' : x ∈ Sh'
      · exact Or.inr ⟨hxS', hx.2⟩
      · exact Or.inl ⟨hx.1, hxS'⟩
    have h2 : (Sh' \ T').card = t := by
      rw [Finset.card_sdiff_of_subset hT'S]
      omega
    have h3 : (Sh \ T').card ≤ t + 1 :=
      (Finset.card_le_card hsd).trans ((Finset.card_union_le _ _).trans (by omega))
    have h4 := Finset.card_sdiff_add_card_inter Sh T'
    obtain ⟨T, hTI, hTc⟩ := Finset.exists_subset_card_eq
      (show Sh.card - (t + 1) ≤ (Sh ∩ T').card by omega)
    refine ⟨T, ⟨hTI.trans Finset.inter_subset_left, by omega, L, hL, ?_⟩,
      hTI.trans Finset.inter_subset_right⟩
    exact (Finset.coe_subset.2 (hTI.trans Finset.inter_subset_right)).trans hT'L
  obtain ⟨T0', hT0'⟩ := hR'
  obtain ⟨T0, hT0, -⟩ := hpick T0' hT0'
  rw [if_pos ⟨T0, hT0⟩]
  refine Set.subset_iInter₂ fun T' hT' => ?_
  obtain ⟨T, hT, hTT'⟩ := hpick T' hT'
  exact (Set.biInter_subset_of_mem hT).trans (commonCore_anti hTT')

/-- Robust closures are nested in `t` (Lemma 5.11 with `S' = S`). -/
theorem robustClosure_anti {C : LanguageClass X} {c h : ℕ} (h1 : 1 ≤ h) (Sh : Finset X)
    {t t' : ℕ} (htt : t ≤ t') :
    robustClosure C c h Sh t' ⊆ robustClosure C c h Sh t := by
  classical
  induction t', htt using Nat.le_induction with
  | base => exact le_rfl
  | succ t' _ ih => exact (robustClosure_succ_subset h1 (by simp) t').trans ih

/-- Neighbouring datasets have `|Ŝ ∖ Ŝ'| ≤ 1`. -/
theorem neighbors_sdiff_card [DecidableEq X] {n : ℕ} {S S' : Fin n → X}
    (hSS : Privacy.Neighbors S S') : (sequenceSample S \ sequenceSample S').card ≤ 1 := by
  obtain ⟨j, hj⟩ := hSS
  refine (Finset.card_le_card (t := {S j}) ?_).trans (by simp)
  intro x hx
  rw [Finset.mem_sdiff, mem_sequenceSample_iff, mem_sequenceSample_iff] at hx
  obtain ⟨⟨i, rfl⟩, hn⟩ := hx
  by_cases hij : i = j
  · subst hij
    simp
  · exact absurd ⟨i, (hj i hij).symm⟩ hn

/-- Lemma 5.11: for datasets differing in at most one entry,
`Q_{t+1}(S) ⊆ Q_t(S')` whenever `t + 1 < N(C, m)`. With `S' = S` this is
nestedness; exchanging `S, S'` gives the second interlacing inclusion. -/
theorem lemma_5_11 {C : LanguageClass X} (hne : C.Nonempty) (hU : UUS C) {c h : ℕ}
    (hc : HasClosureDimension C c) (hfin0 : (⋂₀ C).Finite) (hh : hfin C = h)
    (m : ℕ) {n : ℕ} {S S' : Fin n → X} (hSS : Privacy.Neighbors S S') {t : ℕ}
    (ht : t + 1 < robustLength c h m) :
    robustClosure C c h (sequenceSample S) (t + 1) ⊆
      robustClosure C c h (sequenceSample S') t := by
  classical
  exact robustClosure_succ_subset (one_le_of_hfin_eq hh) (neighbors_sdiff_card hSS) t

/-- Section 5.3 (p. 16): `|Ξ| = 2^{NBDim(C)} + 1`. -/
theorem XiAug_ncard (D : ℕ) : (XiAug D).Finite ∧ (XiAug D).ncard = 2 ^ D + 1 := by
  obtain ⟨hf, hc⟩ := Xi_ncard D
  have hnot : [D + 1] ∉ Xi D := fun h => by
    have := (h.2 (D + 1) (by simp)).2
    omega
  refine ⟨hf.union (Set.finite_singleton _), ?_⟩
  rw [XiAug, Set.union_singleton, Set.ncard_insert_of_notMem hnot hf, hc]

/-- Barred profiles lie in `Ξ = Ξ_D ∪ {(D + 1)}`. -/
theorem augProfile_mem {C : LanguageClass X} {D : ℕ} (hD : NBDim C = D) (K : Set X) :
    augProfile C D K ∈ XiAug D := by
  unfold augProfile
  split_ifs with h1 h2
  · exact Or.inl (profile_mem_Xi hD h1).1
  · exact Or.inr rfl
  · exact Or.inl ⟨List.Pairwise.nil, by simp⟩

/-- `Ξ ⊆ Ξ_{D+1}`. -/
theorem XiAug_subset (D : ℕ) : XiAug D ⊆ Xi (D + 1) := by
  rintro σ (h | h)
  · exact Xi_mono (Nat.le_succ D) h
  · rw [Set.mem_singleton_iff] at h
    subst h
    exact ⟨List.pairwise_singleton _ _, by simp⟩

/-- Lemma 5.12: the barred profile is monotone on `C∞∩ ∪ {∅, X}` for the order
`⪯_{NBDim(C)+1}`, and equal barred profiles of nested sets give equal barred
iterated cores. -/
theorem lemma_5_12 {C : LanguageClass X} (hne : C.Nonempty) (hU : UUS C) {D : ℕ}
    (hD : NBDim C = D) {H K : Set X}
    (hH : H ∈ infClosure C ∪ {∅, Set.univ}) (hK : K ∈ infClosure C ∪ {∅, Set.univ})
    (hHK : H ⊆ K) :
    ProfLE (D + 1) (augProfile C D K) (augProfile C D H) ∧
      (augProfile C D H = augProfile C D K → augCore C H = augCore C K) := by
  classical
  have hD' : NBDim C ≠ ⊤ := by
    rw [hD]
    exact ENat.coe_ne_top D
  obtain ⟨L, hL⟩ := hne
  have huniv : (Set.univ : Set X).Infinite := (hU L hL).mono (Set.subset_univ _)
  have hne0 : (∅ : Set X) ≠ Set.univ := fun h => huniv (h ▸ Set.finite_empty)
  have hnot0 : (∅ : Set X) ∉ infClosure C := fun h => infinite_of_mem_infClosure h Set.finite_empty
  have hord := profLE_total_order (D + 1)
  have hmemA : ∀ K, augProfile C D K ∈ Xi (D + 1) := fun K => XiAug_subset D (augProfile_mem hD K)
  have haug0 : augProfile C D ∅ = [] := by
    unfold augProfile
    rw [if_neg hnot0, if_neg hne0]
  have hcore : ∀ K, K ∉ infClosure C → augCore C K = Set.univ := fun K hK => by
    unfold augCore
    rw [if_neg hK]
  by_cases hHi : H ∈ infClosure C <;> by_cases hKi : K ∈ infClosure C
  · have e1 : augProfile C D H = profile C H := by unfold augProfile; rw [if_pos hHi]
    have e2 : augProfile C D K = profile C K := by unfold augProfile; rw [if_pos hKi]
    rw [e1, e2]
    refine ⟨(profLE_restrict (Nat.le_succ D) (profile_mem_Xi hD hKi).1 (profile_mem_Xi hD hHi).1).2
      (lemma_5_7 hD hHi hKi hHK), fun heq => ?_⟩
    unfold augCore
    rw [if_pos hHi, if_pos hKi]
    exact lemma_5_8 hD' hHi hKi hHK heq
  · have hKu : K = Set.univ := by
      rcases hK with h | h | h
      · exact absurd h hKi
      · subst h
        exact absurd (Set.subset_empty_iff.1 hHK ▸ hHi) hnot0
      · exact h
    have e1 : augProfile C D H = profile C H := by unfold augProfile; rw [if_pos hHi]
    have e2 : augProfile C D K = [D + 1] := by unfold augProfile; rw [if_neg hKi, if_pos hKu]
    rw [e1, e2]
    refine ⟨profLEb_succ_cons_left (profile_mem_Xi hD hHi).1, fun heq => ?_⟩
    exact absurd (heq ▸ (profile_mem_Xi hD hHi).1) (head_ne_of_mem_Xi · rfl)
  · have hH0 : H = ∅ := by
      rcases hH with h | h | h
      · exact absurd h hHi
      · exact h
      · subst h
        exact absurd (Set.univ_subset_iff.1 hHK ▸ hKi) hHi
    subst hH0
    rw [haug0]
    refine ⟨hord.2.2.2.2 _ (hmemA K), fun heq => ?_⟩
    have e2 : augProfile C D K = profile C K := by unfold augProfile; rw [if_pos hKi]
    exact absurd (heq.trans e2).symm (profile_mem_Xi hD hKi).2
  · refine ⟨?_, fun _ => by rw [hcore H hHi, hcore K hKi]⟩
    rcases hH with h | h | h
    · exact absurd h hHi
    · rw [h, haug0]
      exact hord.2.2.2.2 _ (hmemA K)
    · rw [Set.mem_singleton_iff] at h
      subst h
      rw [Set.univ_subset_iff.1 hHK]
      exact hord.1 _ (hmemA _)

/-- Fact 5.14: `γ_S(σ)` is the barred iterated core of every robust closure in
the `σ`-block. -/
theorem fact_5_14 {C : LanguageClass X} (hne : C.Nonempty) (hU : UUS C) {c h D : ℕ}
    (hc : HasClosureDimension C c) (hfin0 : (⋂₀ C).Finite) (hh : hfin C = h)
    (hD : NBDim C = D) (m : ℕ) {n : ℕ} (S : Fin n → X) (σ : List ℕ) {t : ℕ}
    (ht : t < robustLength c h m)
    (hσ : augProfile C D (robustClosure C c h (sequenceSample S) t) = σ) :
    blockCore C c h D m S σ = augCore C (robustClosure C c h (sequenceSample S) t) := by
  have hex : ∃ t, t < robustLength c h m ∧
      augProfile C D (robustClosure C c h (sequenceSample S) t) = σ := ⟨t, ht, hσ⟩
  unfold blockCore
  rw [dif_pos hex]
  have hmin := Nat.find_min' hex ⟨ht, hσ⟩
  have hspec := Nat.find_spec hex
  have hsub := robustClosure_anti (C := C) (c := c) (one_le_of_hfin_eq hh)
    (sequenceSample S) hmin
  exact ((lemma_5_12 hne hU hD (robustClosure_mem hne hU hc hfin0 hh _ _)
    (robustClosure_mem hne hU hc hfin0 hh _ _) hsub).2 (hσ.trans hspec.2.symm)).symm

/-- Lemma 5.15: block lengths have sensitivity at most two, and a block of
length more than two survives a replacement with the same core. -/
theorem lemma_5_15 {C : LanguageClass X} (hne : C.Nonempty) (hU : UUS C) {c h D : ℕ}
    (hc : HasClosureDimension C c) (hfin0 : (⋂₀ C).Finite) (hh : hfin C = h)
    (hD : NBDim C = D) (m : ℕ) {n : ℕ} {S S' : Fin n → X} (hSS : Privacy.Neighbors S S')
    {σ : List ℕ} (hσ : σ ∈ XiAug D) :
    |(blockLength C c h D m S σ : ℤ) - blockLength C c h D m S' σ| ≤ 2 ∧
      (2 < blockLength C c h D m S σ →
        0 < blockLength C c h D m S' σ ∧ blockCore C c h D m S σ = blockCore C c h D m S' σ) := by
  classical
  have h1 := one_le_of_hfin_eq hh
  have hmem := robustClosure_mem hne hU hc hfin0 hh
  have hσ' : σ ∈ Xi (D + 1) := XiAug_subset D hσ
  have hanti := (profLE_total_order (D + 1)).2.1
  have hmemA : ∀ K, augProfile C D K ∈ Xi (D + 1) := fun K => XiAug_subset D (augProfile_mem hD K)
  -- the key interlacing fact
  have key : ∀ S S' : Fin n → X, Privacy.Neighbors S S' → ∀ a s b, a < s → s < b →
      augProfile C D (robustClosure C c h (sequenceSample S) a) = σ →
      augProfile C D (robustClosure C c h (sequenceSample S) b) = σ →
      augProfile C D (robustClosure C c h (sequenceSample S') s) = σ ∧
        augCore C (robustClosure C c h (sequenceSample S) b) =
          augCore C (robustClosure C c h (sequenceSample S') s) := by
    intro S S' hSS a s b has hsb ha hb
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    have hS'S : Privacy.Neighbors S' S := by
      obtain ⟨j, hj⟩ := hSS
      exact ⟨j, fun i hi => (hj i hi).symm⟩
    have hK : robustClosure C c h (sequenceSample S') (s' + 1) ⊆
        robustClosure C c h (sequenceSample S) a :=
      (robustClosure_succ_subset h1 (neighbors_sdiff_card hS'S) s').trans
        (robustClosure_anti h1 _ (by omega))
    have hH : robustClosure C c h (sequenceSample S) b ⊆
        robustClosure C c h (sequenceSample S') (s' + 1) :=
      (robustClosure_anti h1 _ (show s' + 1 + 1 ≤ b by omega)).trans
        (robustClosure_succ_subset h1 (neighbors_sdiff_card hSS) (s' + 1))
    have e1 := (lemma_5_12 hne hU hD (hmem _ _) (hmem _ _) hK).1
    have e2 := lemma_5_12 hne hU hD (hmem _ _) (hmem _ _) hH
    rw [ha] at e1
    have e21 := e2.1
    rw [hb] at e21
    have heq := hanti _ (hmemA _) σ hσ' e21 e1
    exact ⟨heq, e2.2 (hb.trans heq.symm)⟩
  -- counting
  have hcount : ∀ S S' : Fin n → X, Privacy.Neighbors S S' →
      blockLength C c h D m S σ ≤ blockLength C c h D m S' σ + 2 ∧
      (2 < blockLength C c h D m S σ → ∃ a s b, a < s ∧ s < b ∧ b < robustLength c h m ∧
        augProfile C D (robustClosure C c h (sequenceSample S) a) = σ ∧
        augProfile C D (robustClosure C c h (sequenceSample S) b) = σ) := by
    intro S S' hSS
    unfold blockLength
    set B := (Finset.range (robustLength c h m)).filter fun t =>
      augProfile C D (robustClosure C c h (sequenceSample S) t) = σ with hB
    set B' := (Finset.range (robustLength c h m)).filter fun t =>
      augProfile C D (robustClosure C c h (sequenceSample S') t) = σ with hB'
    set I := B.filter fun s => ∃ a ∈ B, a < s ∧ ∃ b ∈ B, s < b with hI
    have hIB' : I ⊆ B' := by
      intro s hs
      rw [hI, Finset.mem_filter] at hs
      obtain ⟨hsB, a, haB, has, b, hbB, hsb⟩ := hs
      rw [hB, Finset.mem_filter, Finset.mem_range] at haB hbB hsB
      rw [hB', Finset.mem_filter, Finset.mem_range]
      exact ⟨hsB.1, (key S S' hSS a s b has hsb haB.2 hbB.2).1⟩
    have hsplit : B ⊆ I ∪ (B.filter fun s => ∀ a ∈ B, s ≤ a) ∪
        (B.filter fun s => ∀ b ∈ B, b ≤ s) := by
      intro s hs
      by_cases h1 : ∀ a ∈ B, s ≤ a
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hs, h1⟩))
      by_cases h2 : ∀ b ∈ B, b ≤ s
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hs, h2⟩)
      push_neg at h1 h2
      obtain ⟨a, haB, has⟩ := h1
      obtain ⟨b, hbB, hsb⟩ := h2
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.2 ⟨hs, a, haB, has, b, hbB, hsb⟩))
    have hc1 : (B.filter fun s => ∀ a ∈ B, s ≤ a).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      rw [Finset.mem_filter] at hx hy
      exact le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)
    have hc2 : (B.filter fun s => ∀ b ∈ B, b ≤ s).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      rw [Finset.mem_filter] at hx hy
      exact le_antisymm (hy.2 x hx.1) (hx.2 y hy.1)
    have hcB : B.card ≤ I.card + 2 :=
      (Finset.card_le_card hsplit).trans ((Finset.card_union_le _ _).trans
        (by have := Finset.card_union_le I (B.filter fun s => ∀ a ∈ B, s ≤ a); omega))
    refine ⟨hcB.trans (by have := Finset.card_le_card hIB'; omega), fun h2 => ?_⟩
    obtain ⟨s, hs⟩ : I.Nonempty := Finset.card_pos.1 (by omega)
    rw [hI, Finset.mem_filter] at hs
    obtain ⟨-, a, haB, has, b, hbB, hsb⟩ := hs
    rw [hB, Finset.mem_filter, Finset.mem_range] at haB hbB
    exact ⟨a, s, b, has, hsb, hbB.1, haB.2, hbB.2⟩
  have hS'S : Privacy.Neighbors S' S := by
    obtain ⟨j, hj⟩ := hSS
    exact ⟨j, fun i hi => (hj i hi).symm⟩
  have c1 := hcount S S' hSS
  have c2 := hcount S' S hS'S
  refine ⟨abs_le.2 ⟨by omega, by omega⟩, fun h2 => ?_⟩
  obtain ⟨a, s, b, has, hsb, hbN, ha, hb⟩ := c1.2 h2
  obtain ⟨hs', hcore⟩ := key S S' hSS a s b has hsb ha hb
  refine ⟨?_, ?_⟩
  · unfold blockLength
    exact Finset.card_pos.2 ⟨s, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hs'⟩⟩
  · rw [fact_5_14 hne hU hc hfin0 hh hD m S σ hbN hb,
      fact_5_14 hne hU hc hfin0 hh hD m S' σ (by omega) hs', hcore]

/-- Section 5 (p. 11), the case `CDim(C) = -1`: the constant algorithm
followed by Theorem 5.17's input exclusion is a `(0, δ)`-private uniform
generator for every sample size. -/
theorem private_generator_of_infinite_intersection [Countable X] {C : LanguageClass X}
    (hne : C.Nonempty) (hU : UUS C) (hinf : (⋂₀ C).Infinite) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : SetMechanism X n, IsPrivate 0 δ A ∧ IsUniformGenerator C n A := by
  let A₀ : SetMechanism X n := ⟨fun _ => Measure.dirac (⋂₀ C), fun _ => inferInstance⟩
  have hp₀ : IsPrivate 0 0 A₀ := by
    intro u v _ E _
    simp [A₀]
  have hinf₀ : ∀ S, A₀.law S {Z | Z.Infinite} = 1 := fun S =>
    Measure.dirac_apply_of_mem hinf
  obtain ⟨κ, B, hκ, hBlaw, hgood, hpB⟩ := exclusion_exists A₀ le_rfl hp₀ hinf₀ hδ
  refine ⟨B, by simpa using hpB, ?_⟩
  intro L hL S hinj hSL
  rw [hBlaw S, Measure.bind_apply (measurableSet_infinite_subset _)
    (κ S).measurable.aemeasurable]
  show ∫⁻ K, κ S K {Z | Z.Infinite ∧ Z ⊆ L \ Set.range S} ∂(Measure.dirac (⋂₀ C)) = 1
  rw [lintegral_dirac' _ ((κ S).measurable_coe (measurableSet_infinite_subset _))]
  haveI := hκ S
  apply le_antisymm prob_le_one
  calc (1 : ℝ≥0∞) = κ S (⋂₀ C) {Z | Z.Infinite ∧ Z ⊆ ⋂₀ C \ Set.range S} :=
        (hgood S _ hinf).symm
    _ ≤ κ S (⋂₀ C) {Z | Z.Infinite ∧ Z ⊆ L \ Set.range S} := by
      refine measure_mono fun Z hZ => ?_
      exact ⟨hZ.1, hZ.2.trans (Set.diff_subset_diff_left (Set.sInter_subset_of_mem hL))⟩

/-! ## Section 6: lower bounds -/

/-- Lemma 6.2: a uniform generator's output on `n` distinct examples of a
language is almost surely an infinite subset of the closure `⟨Ŝ⟩_C`. -/
theorem lemma_6_2 [Countable X] {C : LanguageClass X} {n : ℕ} {A : SetMechanism X n}
    (hA : IsUniformGenerator C n A) {L : Set X} (hL : L ∈ C) {S : Fin n → X}
    (hinj : Function.Injective S) (hSL : Set.range S ⊆ L) :
    A.law S {Z | Z.Infinite ∧ Z ⊆ commonCore C (sequenceSample S)} = 1 :=
  uniformGenerator_ae_commonCore hA hL hinj hSL

/-- Lemma 6.3 ([RLT25]): a uniform generator with sample size `n` forces
`n > CDim(C)`. -/
theorem lemma_6_3 [Countable X] {C : LanguageClass X} {n : ℕ} {A : SetMechanism X n}
    (hA : IsUniformGenerator C n A) : CDimLT C n :=
  cdimLT_of_uniformGenerator hA

/-- Lemma 6.4 ([BNSV15], proved in Appendix B via interior-point
fingerprinting codes): for `n ≥ 1`, `ε ≥ 0` and `0 ≤ δ < 1/n` some finite
domain defeats every `(ε, δ)`-private interior-point mechanism by a margin.

The case `n ≥ 2` is a **cited result taken as a hypothesis**:
`Lemma64InteriorPoint` (a paper lemma from BNSV15 Lemma B.4, assumed). The
case `n = 1` is proved (`lemma_6_4_one`, the paper's three-line argument with
`N = 2`). -/
theorem lemma_6_4 (h64 : Lemma64InteriorPoint) {n : ℕ} (hn : 1 ≤ n) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ) (hδ : δ < 1 / n) :
    ∃ N : ℕ, 2 ≤ N ∧ ∃ η : ℝ, 0 < η ∧ ∀ M : FinMechanism n N, M.IsPrivate ε δ →
      ∃ y : Fin n → Fin N, interiorProb M y < 1 - η := by
  rcases Nat.lt_or_ge n 2 with h1 | h2
  · obtain rfl : n = 1 := by omega
    exact lemma_6_4_one hδ0 (by simpa using hδ)
  · exact h64 n h2 ε δ hε hδ0 hδ

/-- Lemma 6.5: an `(ε, δ)`-private uniform generator with `δ < 1/n` forces
`h_fin(C) ≤ n`. The proof applies Lemma 6.4, so the cited
`Lemma64InteriorPoint` is an explicit hypothesis. -/
theorem lemma_6_5 (h64 : Lemma64InteriorPoint) [Countable X] {C : LanguageClass X} (hne : C.Nonempty) (hU : UUS C)
    {n : ℕ} (hn : 1 ≤ n) {ε δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1 / n)
    {A : SetMechanism X n} (hp : IsPrivate ε δ A) (hA : IsUniformGenerator C n A) :
    hfin C ≤ n := by
  classical
  rw [lemma_4_8 hU]
  by_cases hH : HellyAtMost (infClosure C) n
  · exact hfin_le_of_hellyAtMost hn hH
  exfalso
  obtain ⟨F, hF, hFne, hFfin, hsmall⟩ := exists_family_of_not_hellyAtMost hH
  by_cases hcase : ∃ G : Finset (Set X), (↑G : Set (Set X)) ⊆ F ∧ G.Nonempty ∧
      (⋂₀ (↑G : Set (Set X))).Finite
  · obtain ⟨G, hGF, hG2, hGfin, hmin⟩ := exists_minimal_finite_subfamily hF hcase
    have hcard : n + 1 ≤ G.card := by
      by_contra hlt
      push_neg at hlt
      have hGne : (↑G : Set (Set X)).Nonempty := by
        rw [Finset.coe_nonempty]
        exact Finset.card_pos.1 (by omega)
      exact hsmall _ hGF hGne
        (by rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast (by omega : G.card ≤ n)) hGfin
    exact helly_case_finite hn hδ hp hA (hGF.trans hF) hcard hGfin hmin
  · push_neg at hcase
    obtain ⟨N, hN, η, hη, hM⟩ := lemma_6_4 h64 hn (le_max_right ε 0) hδ0 hδ
    obtain ⟨M, hMp, hMacc⟩ := helly_case_infinite hn (hp.mono (le_max_left ε 0) le_rfl) hA hF
      hFne hFfin (fun G hGF hGne => hcase G hGF hGne) hN hη
    obtain ⟨y, hy⟩ := hM M hMp
    linarith [hMacc y]

/-- Lemma 6.6: if `H ⊆ K` in `C∞∩` and `ρ_k(H) ≤ s`, every `k`-ary tree with
root label `K` of depth at least `s + 1` has a node at most `s` edges below
the root whose label meets `H` in a finite set. -/
theorem lemma_6_6 {C : LanguageClass X} {k s : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s) {H K : Set X}
    (hH : H ∈ infClosure C) (hK : K ∈ infClosure C) (hHK : H ⊆ K)
    (hrank : krank C k H ≤ s) {d : ℕ} (hd : s + 1 ≤ d) {T : LTree X}
    (hT : IsNBTree C k d T) (hroot : T.label = K) :
    NodeWithin (fun L => (L ∩ H).Finite) s T :=
  nodeWithin_of_krank_le hk hs hH hK hHK hrank hd hT hroot

/-- Lemma 6.7: `ρ_k(K) ≤ 2^{ρ₂(K)} - 1` when `ρ₂(K) < ∞`. -/
theorem lemma_6_7 {C : LanguageClass X} {k : ℕ} (hk : 2 ≤ k) {K : Set X}
    (hK : K ∈ infClosure C) (h2 : krank C 2 K ≠ ⊤) :
    krank C k K ≤ ((2 ^ (krank C 2 K).toNat - 1 : ℕ) : ℕ∞) := by
  have h1 : 1 ≤ (krank C 2 K).toNat := by
    have := one_le_krank (k := 2) hK
    rw [← ENat.coe_toNat h2] at this
    exact_mod_cast this
  exact krank_le_two_pow hk h1 hK (ENat.coe_toNat h2).ge

/-- Proof of Corollary 6.8 (p. 24): with `h = h_fin(C)` finite, pruning
children gives `ρ(K) = ρ_h(K)`. -/
theorem rank_eq_krank_hfin {C : LanguageClass X} (hU : UUS C) {h : ℕ} (hh : hfin C = h)
    {K : Set X} (hK : K ∈ infClosure C) : rank C K = krank C h K := by
  obtain ⟨h1, hH⟩ := hellyAtMost_of_hfin_eq ((lemma_4_8 hU).symm.trans hh)
  refine le_antisymm ?_ (krank_mono_arity le_top K)
  rw [rank, krank_le_iff]
  intro d T hT hTd
  obtain ⟨T', hT'l, hT'⟩ := hTd.prune h1 hH
  rw [← hT, ← hT'l]
  exact le_krank_of_isNBTree hT'

/- Lemma 6.9 ([BNSV15], proved in Appendix B) is the cited result
`BNSV15Lemma69` (in `InteriorPoint.lean`), stated exactly as printed and taken
as an explicit hypothesis of Lemma 6.10, Theorem 6.1, Theorem 1.3 and the
direction (⇒) of Theorem 1.1. -/

/-- Lemma 6.10: a private uniform generator with `n ≥ 2`, `ε ≤ 1` and
`δ ≤ 1/(12n)` bounds the depth of binary nested branching trees,
`n = Ω(log* d)`. The proof applies Lemma 6.9, so the cited `BNSV15Lemma69` is
an explicit hypothesis. -/
theorem lemma_6_10 (h69 : BNSV15Lemma69) : ∃ c : ℝ, 0 < c ∧
    ∀ {X : Type u} [Countable X] (C : LanguageClass X), C.Nonempty → UUS C →
    ∀ (n : ℕ) (ε δ : ℝ), 2 ≤ n → 0 ≤ ε → ε ≤ 1 → 0 ≤ δ → δ ≤ 1 / (12 * (n : ℝ)) →
    ∀ A : SetMechanism X n, IsPrivate ε δ A → IsUniformGenerator C n A →
    ∀ (d : ℕ) (T : LTree X), IsNBTree C 2 d T → c * logStar d ≤ n := by
  obtain ⟨c₀, hc₀, h⟩ := h69
  refine ⟨min (c₀ / 2) (1 / 2), lt_min (by positivity) (by norm_num), ?_⟩
  intro X _ C hne hU n ε δ hn hε hε1 hδ hδn A hp hA d T hT
  have hm0 : min (c₀ / 2) (1 / 2) ≤ c₀ / 2 := min_le_left _ _
  have hm1 : min (c₀ / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have hmpos : 0 < min (c₀ / 2) (1 / 2) := lt_min (by positivity) (by norm_num)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rcases Nat.lt_or_ge d 9 with hd | hd
  · have h3 : (logStar d : ℝ) ≤ 3 := by exact_mod_cast logStar_le_three (by omega)
    calc min (c₀ / 2) (1 / 2) * (logStar d : ℝ) ≤ 1 / 2 * 3 :=
          mul_le_mul hm1 h3 (Nat.cast_nonneg _) (by norm_num)
      _ ≤ n := by linarith
  · set s := (d - 1) / 4 with hs
    have hs2 : 2 ≤ s := by omega
    obtain ⟨T', -, hT'⟩ := hT.truncate (e := 4 * s + 1) (by omega) (by omega)
    obtain ⟨M, hMp, hMi⟩ :=
      interior_mechanism_of_binary_tree hn hε hε1 hδ hδn hp hA hs2 hT'
    have hcast : ((n - 1 : ℕ) : ℝ) + 1 = n := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      ring
    have hb := h (n - 1) s (by omega) hs2 ε δ hε hε1 hδ (by rw [hcast]; exact hδn) M hMp hMi
    have hL : (logStar d : ℝ) ≤ logStar s + 2 := by exact_mod_cast logStar_le_quarter hd
    have hn1 : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hn1] at hb
    have hLs : (0 : ℝ) ≤ logStar s := Nat.cast_nonneg _
    calc min (c₀ / 2) (1 / 2) * (logStar d : ℝ) ≤ min (c₀ / 2) (1 / 2) * (logStar s + 2) :=
          mul_le_mul_of_nonneg_left hL hmpos.le
      _ = min (c₀ / 2) (1 / 2) * logStar s + 2 * min (c₀ / 2) (1 / 2) := by ring
      _ ≤ c₀ / 2 * logStar s + 2 * (1 / 2) :=
          add_le_add (mul_le_mul_of_nonneg_right hm0 hLs) (by linarith)
      _ ≤ n := by linarith

/-! ## Strict chains in nested branching trees (Appendices C and D) -/

/-- Following at each internal node a child with a strictly smaller label
gives a strict chain of `d` members of `C∞∩` (proofs of Lemmas C.3, D.1, D.2). -/
theorem exists_strictChain_of_isNBTree {C : Set (Set X)} {k : ℕ∞} :
    ∀ (d : ℕ) (T : LTree X), IsNBTree C k d T →
      ∃ c : ℕ → Set X, c 0 = T.label ∧ (∀ i, i < d → c i ∈ infClosure C) ∧
        ∀ i, i + 1 < d → c (i + 1) ⊂ c i := by
  intro d
  induction d with
  | zero => intro T hT; exact hT.elim
  | succ d ih =>
    intro T hT
    rcases d with _ | d
    · exact ⟨fun _ => T.label, rfl, fun i hi => by
        obtain rfl : i = 0 := by omega
        exact hT.label_mem, fun i hi => by omega⟩
    · have hT' := hT
      obtain ⟨hl, ⟨i0⟩, -, hsub, hfin, hch⟩ := hT
      have hex : ∃ i, (T.child i).label ≠ T.label := by
        by_contra hno
        push_neg at hno
        haveI : Nonempty T.Idx := ⟨i0⟩
        have : (⋂ i, (T.child i).label) = T.label := by
          simp only [hno, Set.iInter_const]
        exact infinite_of_mem_infClosure hl (by rw [← this]; exact hfin)
      obtain ⟨i, hi⟩ := hex
      obtain ⟨c, hc0, hcm, hcs⟩ := ih (T.child i) (hch i)
      refine ⟨fun j => Nat.casesOn j T.label c, rfl, fun j hj => ?_, fun j hj => ?_⟩
      · rcases j with _ | j
        · exact hl
        · exact hcm j (by omega)
      · rcases j with _ | j
        · show c 0 ⊂ T.label
          rw [hc0]
          exact (hsub i).ssubset_of_ne hi
        · exact hcs j (by omega)

/-- A strict chain is antitone on its range. -/
theorem strictChain_anti {c : ℕ → Set X} {d : ℕ} (hcs : ∀ i, i + 1 < d → c (i + 1) ⊂ c i)
    {i j : ℕ} (hij : i ≤ j) (hj : j < d) : c j ⊆ c i := by
  induction j, hij using Nat.le_induction with
  | base => exact subset_rfl
  | succ j hij ih => exact (hcs j hj).subset.trans (ih (by omega))

/-- Shattering is monotone in the class. -/
theorem littlestoneShattered_mono {H H' : LanguageClass X} (hHH : H ⊆ H') :
    ∀ {d : ℕ} (T : LiRamanTewari.LittlestoneTree X d),
      LiRamanTewari.LittlestoneShattered T H → LiRamanTewari.LittlestoneShattered T H' := by
  intro d T
  induction T generalizing H H' with
  | leaf => exact fun h => h.mono hHH
  | node x l r ihl ihr =>
    rintro ⟨hl, hr⟩
    exact ⟨ihl (fun L hL => ⟨hHH hL.1, hL.2⟩) hl, ihr (fun L hL => ⟨hHH hL.1, hL.2⟩) hr⟩

/-- A strict chain of `2^m` members of `H` gives a shattered Littlestone tree
of depth `m` (proof of Lemma C.3): query a point separating the two middle
members, then recurse into each half. -/
theorem littlestone_of_strictChain {c : ℕ → Set X} {d : ℕ}
    (hcs : ∀ i, i + 1 < d → c (i + 1) ⊂ c i) :
    ∀ (m a : ℕ) (H : LanguageClass X), a + 2 ^ m ≤ d →
      (∀ j, a ≤ j → j < a + 2 ^ m → c j ∈ H) →
      LiRamanTewari.HasShatteredLittlestoneTree H m := by
  intro m
  induction m with
  | zero =>
    intro a H _ hH
    exact ⟨.leaf, c a, hH a le_rfl (by simp)⟩
  | succ m ih =>
    intro a H had hH
    have hp : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; ring
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    obtain ⟨x, hx1, hx2⟩ := Set.exists_of_ssubset (hcs (a + 2 ^ m - 1) (by omega))
    rw [show a + 2 ^ m - 1 + 1 = a + 2 ^ m by omega] at hx2
    obtain ⟨Tl, hTl⟩ := ih (a + 2 ^ m) (LiRamanTewari.labelClass H x false) (by omega)
      fun j hj1 hj2 => ⟨hH j (by omega) (by omega), by
        simp only [Bool.false_eq_true, iff_false]
        exact fun hxj => hx2 (strictChain_anti hcs hj1 (by omega) hxj)⟩
    obtain ⟨Tr, hTr⟩ := ih a (LiRamanTewari.labelClass H x true) (by omega)
      fun j hj1 hj2 => ⟨hH j hj1 (by omega), by
        simp only [iff_true]
        exact strictChain_anti hcs (by omega) (by omega) hx1⟩
    exact ⟨.node x Tl Tr, hTl, hTr⟩

/-- A strictly decreasing natural measure along a chain of length `d`. -/
theorem chain_measure_le {c : ℕ → Set X} {d : ℕ} (f : Set X → ℕ)
    (hf : ∀ i, i + 1 < d → f (c (i + 1)) < f (c i)) :
    ∀ j, j < d → f (c j) + j ≤ f (c 0) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have := hf j hj
    have := ih (by omega)
    omega

/-- An upper bound on `NBDim` from a strictly monotone measure on `C∞∩` with
values in `[lo, hi]`. -/
theorem nbdim_le_of_measure {C : Set (Set X)} (f : Set X → ℕ) {lo hi : ℕ}
    (hlo : ∀ K ∈ infClosure C, lo ≤ f K) (hhi : ∀ K ∈ infClosure C, f K ≤ hi)
    (hmono : ∀ K ∈ infClosure C, ∀ K' ∈ infClosure C, K ⊂ K' → f K < f K') :
    NBDim C ≤ ((hi - lo + 1 : ℕ) : ℕ∞) := by
  rw [NBDim, NBDimK_le_iff]
  intro d T hT
  obtain ⟨c, -, hcm, hcs⟩ := exists_strictChain_of_isNBTree d T hT
  have h1 := hT.one_le
  have h2 := chain_measure_le f (fun i hi => hmono _ (hcm _ hi) _ (hcm _ (by omega)) (hcs i hi))
    (d - 1) (by omega)
  have h3 := hlo _ (hcm (d - 1) (by omega))
  have h4 := hhi _ (hcm 0 (by omega))
  exact_mod_cast (show d ≤ hi - lo + 1 by omega)

/-- Trees of every depth give `NBDim = ⊤`. -/
theorem nbdim_eq_top_of_forall {C : Set (Set X)}
    (h : ∀ d : ℕ, ∃ T : LTree X, IsNBTree C ⊤ (d + 1) T) : NBDim C = ⊤ := by
  by_contra hne
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hne
  obtain ⟨T, hT⟩ := h n
  have h1 := (le_krank_of_isNBTree hT).trans (krank_le_NBDimK hT.label_mem)
  change ((n + 1 : ℕ) : ℕ∞) ≤ NBDim C at h1
  rw [← hn] at h1
  have : n + 1 ≤ n := by exact_mod_cast h1
  omega

/-! ## Appendix A: the two separating classes of Lemma 4.5 -/

/-- Halve the interval at each level (proof of Lemma A.1). -/
def intervalTree : ℕ → ℚ → ℚ → LTree ℚ
  | 0, a, b => LTree.leaf (Set.Ioo a b)
  | r + 1, a, b => LTree.mk (Set.Ioo a b) Bool fun t =>
      if t then intervalTree r a ((a + b) / 2) else intervalTree r ((a + b) / 2) b

/-- The root label of `intervalTree`. -/
theorem intervalTree_label (r : ℕ) (a b : ℚ) : (intervalTree r a b).label = Set.Ioo a b := by
  cases r <;> rfl

/-- `intervalTree r a b` is a binary nested branching tree of depth `r + 1`. -/
theorem isNBTree_intervalTree :
    ∀ (r : ℕ) (a b : ℚ), a < b → IsNBTree Examples.intervalClass ⊤ (r + 1) (intervalTree r a b) := by
  have hmem : ∀ a b : ℚ, a < b → Set.Ioo a b ∈ infClosure Examples.intervalClass :=
    fun a b hab => ⟨{Set.Ioo a b}, Set.singleton_subset_iff.2 ⟨a, b, hab, rfl⟩,
      Set.singleton_nonempty _, Set.sInter_singleton _, Set.Ioo_infinite hab⟩
  intro r
  induction r with
  | zero =>
    intro a b hab
    exact ⟨hmem a b hab, show IsEmpty PEmpty from inferInstance⟩
  | succ r ih =>
    intro a b hab
    have h1 : a < (a + b) / 2 := left_lt_add_div_two.2 hab
    have h2 : (a + b) / 2 < b := add_div_two_lt_right.2 hab
    refine ⟨hmem a b hab, ⟨true⟩, le_top, fun (t : Bool) => ?_, ?_, fun (t : Bool) => ?_⟩
    · cases t
      · change (intervalTree r ((a + b) / 2) b).label ⊆ Set.Ioo a b
        rw [intervalTree_label]
        exact Set.Ioo_subset_Ioo h1.le le_rfl
      · change (intervalTree r a ((a + b) / 2)).label ⊆ Set.Ioo a b
        rw [intervalTree_label]
        exact Set.Ioo_subset_Ioo le_rfl h2.le
    · refine Set.finite_empty.subset fun z hz => ?_
      rw [Set.mem_iInter] at hz
      have hf := hz false
      have ht := hz true
      change z ∈ (intervalTree r ((a + b) / 2) b).label at hf
      change z ∈ (intervalTree r a ((a + b) / 2)).label at ht
      rw [intervalTree_label] at hf ht
      exact absurd (ht.2.trans hf.1) (lt_irrefl _)
    · cases t
      · exact ih _ _ h2
      · exact ih _ _ h1

/-- Lemma A.1: open rational intervals form a countable class with
`CDim = 1` and `NBDim = ∞`. -/
theorem lemma_A_1 :
    Examples.intervalClass.Countable ∧ UUS Examples.intervalClass ∧
      HasClosureDimension Examples.intervalClass 1 ∧ NBDim Examples.intervalClass = ⊤ := by
  classical
  refine ⟨(Set.countable_range fun p : ℚ × ℚ => Set.Ioo p.1 p.2).mono
      (by rintro L ⟨a, b, -, rfl⟩; exact ⟨(a, b), rfl⟩), ?_, ⟨fun S hS ⟨L, hL, hSL⟩ => ?_, ?_⟩,
    nbdim_eq_top_of_forall fun d => ⟨_, isNBTree_intervalTree d 0 1 one_pos⟩⟩
  · rintro _ ⟨a, b, hab, rfl⟩
    exact Set.Ioo_infinite hab
  · obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 hS
    refine (Set.Ioo_infinite (min_lt_max.2 hxy)).mono fun z hz M hM => ?_
    obtain ⟨⟨c, d, -, rfl⟩, hSM⟩ := hM
    have hcx := hSM (Finset.mem_coe.2 hx)
    have hcy := hSM (Finset.mem_coe.2 hy)
    exact ⟨(lt_min hcx.1 hcy.1).trans hz.1, hz.2.trans (max_lt hcx.2 hcy.2)⟩
  · refine Or.inr ⟨{0}, Finset.card_singleton _, ⟨Set.Ioo (-1) 1, ⟨-1, 1, by norm_num, rfl⟩,
      by simp⟩, (Set.finite_singleton (0 : ℚ)).subset fun z hz => ?_⟩
    by_contra hz0
    have hpos : 0 < |z| := abs_pos.2 hz0
    have := hz (Set.Ioo (-|z|) |z|) ⟨⟨-|z|, |z|, by linarith, rfl⟩, by simp [hpos]⟩
    exact lt_irrefl _ (abs_lt.2 this)

/-- Two distinct spine languages meet only in the spine `{0} × [n]`. -/
theorem spineLanguage_inter_subset {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≠ m) :
    Examples.spineLanguage n ∩ Examples.spineLanguage m ⊆ {p | p.1 = 0 ∧ p.2 ≤ n} := by
  rintro p ⟨h1, h2⟩
  simp only [Examples.spineLanguage, Set.mem_setOf_eq] at h1 h2 ⊢
  omega

/-- The spine segment `{0} × [0, n]` is finite. -/
theorem finite_spine (n : ℕ) : {p : ℕ × ℕ | p.1 = 0 ∧ p.2 ≤ n}.Finite :=
  ((Set.finite_singleton 0).prod (Set.finite_Iic n)).subset fun p hp => ⟨hp.1, hp.2⟩

/-- Every spine language is infinite. -/
theorem spineLanguage_infinite (n : ℕ) : (Examples.spineLanguage n).Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun k : ℕ => (n, k))
    (fun a b h => by simpa using h) fun _ => Or.inr rfl

/-- Nested spine languages are equal. -/
theorem spineLanguage_subset_iff {n m : ℕ} (hm : 1 ≤ m)
    (h : Examples.spineLanguage m ⊆ Examples.spineLanguage n) : m = n := by
  have := h (show ((m, 0) : ℕ × ℕ) ∈ Examples.spineLanguage m from Or.inr rfl)
  simp only [Examples.spineLanguage, Set.mem_setOf_eq] at this
  omega

/-- `(C₂)∞∩ = C₂` for the spine class. -/
theorem infClosure_spineClass_subset :
    infClosure Examples.spineClass ⊆ Examples.spineClass := by
  rintro K ⟨F, hF, ⟨L0, hL0⟩, rfl, hinf⟩
  obtain ⟨n, hn, rfl⟩ := hF hL0
  have hall : ∀ L ∈ F, L = Examples.spineLanguage n := by
    intro L hL
    obtain ⟨m, hm, rfl⟩ := hF hL
    by_contra hne
    have hnm : n ≠ m := fun h => hne (h ▸ rfl)
    exact hinf ((finite_spine n).subset ((Set.subset_inter (Set.sInter_subset_of_mem hL0)
      (Set.sInter_subset_of_mem hL)).trans (spineLanguage_inter_subset hn hnm)))
  refine ⟨n, hn, Set.Subset.antisymm (Set.sInter_subset_of_mem hL0) fun x hx => ?_⟩
  exact Set.mem_sInter.2 fun L hL => (hall L hL) ▸ hx

/-- Lemma A.2: the spine class is countable with `CDim = ∞` and `NBDim = 1`. -/
theorem lemma_A_2 :
    Examples.spineClass.Countable ∧ UUS Examples.spineClass ∧
      HasInfiniteClosureDimension Examples.spineClass ∧ NBDim Examples.spineClass = 1 := by
  classical
  have hU : UUS Examples.spineClass := by
    rintro _ ⟨n, -, rfl⟩
    exact spineLanguage_infinite n
  refine ⟨(Set.countable_range Examples.spineLanguage).mono (by rintro L ⟨n, -, hL⟩; exact ⟨n, hL.symm⟩),
    hU, fun d => ?_, ?_⟩
  · let S : Finset (ℕ × ℕ) := (Finset.Icc 1 (d + 1)).image fun j => ((0, j) : ℕ × ℕ)
    have hSL : ∀ m, d + 1 ≤ m → (↑S : Set (ℕ × ℕ)) ⊆ Examples.spineLanguage m := by
      intro m hm p hp
      simp only [S, Finset.coe_image, Finset.coe_Icc, Set.mem_image, Set.mem_Icc] at hp
      obtain ⟨j, ⟨hj1, hj2⟩, rfl⟩ := hp
      exact Or.inl ⟨rfl, hj1, by omega⟩
    refine ⟨S, ?_, ⟨Examples.spineLanguage (d + 1), ⟨d + 1, by omega, rfl⟩, hSL _ le_rfl⟩, ?_⟩
    · rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h), Nat.card_Icc]
      omega
    · refine (finite_spine (d + 1)).subset fun p hp => ?_
      have h1 := hp _ ⟨⟨d + 1, by omega, rfl⟩, hSL _ le_rfl⟩
      have h2 := hp _ ⟨⟨d + 2, by omega, rfl⟩, hSL _ (by omega)⟩
      exact spineLanguage_inter_subset (by omega) (by omega) ⟨h1, h2⟩
  · refine le_antisymm ?_ (one_le_NBDimK (C := Examples.spineClass) ⟨Examples.spineLanguage 1, 1, le_rfl, rfl⟩ hU ⊤)
    have h := nbdim_le_of_measure (C := Examples.spineClass) (fun _ => 0) (lo := 0) (hi := 0)
      (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun K hK K' hK' hss => by
        exfalso
        obtain ⟨m, hm, rfl⟩ := infClosure_spineClass_subset hK
        obtain ⟨n, -, rfl⟩ := infClosure_spineClass_subset hK'
        obtain rfl := spineLanguage_subset_iff hm hss.subset
        exact hss.ne rfl)
    simpa using h

/-! ## Appendix C: Littlestone dimension (P02's `LittlestoneShattered`) -/

/-- The rows outside a finite set `A`. -/
def rowsOutside (A : Finset ℕ) : Set (ℕ × ℕ) := {p | p.1 ∉ A}

/-- Remove one more row at each level (proof of Lemma C.1). -/
def omitRowTree : ℕ → Finset ℕ → LTree (ℕ × ℕ)
  | 0, A => LTree.leaf (rowsOutside A)
  | r + 1, A => LTree.mk (rowsOutside A) {i // i ∉ A} fun i => omitRowTree r (insert i.1 A)

/-- The root label of `omitRowTree`. -/
theorem omitRowTree_label (r : ℕ) (A : Finset ℕ) : (omitRowTree r A).label = rowsOutside A := by
  cases r <;> rfl

/-- `omitRowTree r A` is a nested branching tree of depth `r + 1`. -/
theorem isNBTree_omitRowTree :
    ∀ (r : ℕ) (A : Finset ℕ), A.Nonempty →
      IsNBTree Examples.omitRowClass ⊤ (r + 1) (omitRowTree r A) := by
  have hmem : ∀ A : Finset ℕ, A.Nonempty →
      rowsOutside A ∈ infClosure Examples.omitRowClass := by
    intro A hA
    refine ⟨Examples.omitRowLanguage '' ↑A, by rintro _ ⟨i, -, rfl⟩; exact ⟨i, rfl⟩,
      ?_, ?_, ?_⟩
    · obtain ⟨i, hi⟩ := hA
      exact ⟨_, i, hi, rfl⟩
    · ext p
      simp [rowsOutside, Examples.omitRowLanguage]
    · obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset A
      exact Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (m, n))
        (fun a b h => by simpa using h) fun n => hm
  intro r
  induction r with
  | zero =>
    intro A hA
    exact ⟨hmem A hA, show IsEmpty PEmpty from inferInstance⟩
  | succ r ih =>
    intro A hA
    obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset A
    refine ⟨hmem A hA, ⟨⟨m, hm⟩⟩, le_top, fun i => ?_, ?_, fun i => ih _ (Finset.insert_nonempty _ _)⟩
    · change (omitRowTree r (insert i.1 A)).label ⊆ _
      rw [omitRowTree_label]
      exact fun p hp h => hp (Finset.mem_insert_of_mem h)
    · refine Set.finite_empty.subset fun p hp => ?_
      rw [Set.mem_iInter] at hp
      by_cases hpA : p.1 ∈ A
      · have h := hp ⟨m, hm⟩
        change p ∈ (omitRowTree r (insert m A)).label at h
        rw [omitRowTree_label] at h
        exact h (Finset.mem_insert_of_mem hpA)
      · have h := hp ⟨p.1, hpA⟩
        change p ∈ (omitRowTree r (insert p.1 A)).label at h
        rw [omitRowTree_label] at h
        exact h (Finset.mem_insert_self _ _)

/-- Lemma C.1: `CDim(C₁) = 0`, `Ldim(C₁) = 1` and `NBDim(C₁) = ∞`. -/
theorem lemma_C_1 :
    UUS Examples.omitRowClass ∧
      HasClosureDimension Examples.omitRowClass 0 ∧ (⋂₀ Examples.omitRowClass).Finite ∧
      LiRamanTewari.HasShatteredLittlestoneTree Examples.omitRowClass 1 ∧
      ¬ LiRamanTewari.HasShatteredLittlestoneTree Examples.omitRowClass 2 ∧
      NBDim Examples.omitRowClass = ⊤ := by
  refine ⟨?_, ⟨fun S hS ⟨L, hL, hSL⟩ => ?_, Or.inl rfl⟩, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (i + 1, n))
      (fun a b h => by simpa using h) fun n => by simp [Examples.omitRowLanguage]
  · obtain ⟨s, hs⟩ := Finset.card_pos.1 hS
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (s.1, n))
      (fun a b h => by simpa using h) fun n => ?_
    intro M ⟨hM, hSM⟩
    obtain ⟨i, rfl⟩ := hM
    have := hSM (Finset.mem_coe.2 hs)
    simpa [Examples.omitRowLanguage] using this
  · refine Set.finite_empty.subset fun p hp => ?_
    have := Set.mem_sInter.1 hp _ ⟨p.1, rfl⟩
    simp [Examples.omitRowLanguage] at this
  · refine ⟨.node (0, 0) .leaf .leaf, ⟨Examples.omitRowLanguage 0, ⟨0, rfl⟩, ?_⟩,
      ⟨Examples.omitRowLanguage 1, ⟨1, rfl⟩, ?_⟩⟩ <;>
      simp [Examples.omitRowLanguage]
  · rintro ⟨T, hT⟩
    match T with
    | .node x (.node y .leaf .leaf) _ =>
      simp only [LiRamanTewari.LittlestoneShattered] at hT
      obtain ⟨⟨⟨M1, ⟨hM1, hxM1⟩, hyM1⟩, ⟨M2, ⟨hM2, hxM2⟩, hyM2⟩⟩, -⟩ := hT
      obtain ⟨i, rfl⟩ := hM1
      obtain ⟨j, rfl⟩ := hM2
      simp only [Examples.omitRowLanguage, Set.mem_setOf_eq, Bool.false_eq_true, iff_false,
        not_not, iff_true] at hxM1 hxM2 hyM1 hyM2
      subst hxM1
      subst hxM2
      exact hyM2 hyM1
  · refine nbdim_eq_top_of_forall fun d => ⟨_, isNBTree_omitRowTree d {0} ⟨0, by simp⟩⟩

/-- The languages `B ∪ F` with `G ⊆ F ⊆ A` finite and `F` disjoint from `E`
shatter Littlestone trees of every depth (proof of Lemma C.2). -/
theorem finiteExtension_shatters {A B : Set X} (hA : A.Infinite) (hAB : Disjoint A B) :
    ∀ (m : ℕ) (G E : Set X), G.Finite → E.Finite → G ⊆ A → Disjoint G E →
      LiRamanTewari.HasShatteredLittlestoneTree
        {L | ∃ F ⊆ A, F.Finite ∧ G ⊆ F ∧ Disjoint F E ∧ L = B ∪ F} m := by
  intro m
  induction m with
  | zero =>
    intro G E hG _ hGA hGE
    exact ⟨.leaf, B ∪ G, G, hGA, hG, subset_rfl, hGE, rfl⟩
  | succ m ih =>
    intro G E hG hE hGA hGE
    obtain ⟨x, hxA, hx⟩ := (hA.diff (hG.union hE)).nonempty
    rw [Set.mem_union, not_or] at hx
    obtain ⟨Tl, hTl⟩ := ih G (insert x E) hG (hE.insert x) hGA
      (Set.disjoint_insert_right.2 ⟨hx.1, hGE⟩)
    obtain ⟨Tr, hTr⟩ := ih (insert x G) E (hG.insert x) hE (Set.insert_subset hxA hGA)
      (Set.disjoint_insert_left.2 ⟨hx.2, hGE⟩)
    refine ⟨.node x Tl Tr, littlestoneShattered_mono ?_ Tl hTl,
      littlestoneShattered_mono ?_ Tr hTr⟩
    · rintro _ ⟨F, hFA, hF, hGF, hFE, rfl⟩
      refine ⟨⟨F, hFA, hF, hGF, Set.disjoint_of_subset_right (Set.subset_insert _ _) hFE, rfl⟩, ?_⟩
      simp only [Bool.false_eq_true, iff_false, Set.mem_union, not_or]
      exact ⟨Set.disjoint_left.1 hAB hxA, fun hxF =>
        Set.disjoint_left.1 hFE hxF (Set.mem_insert _ _)⟩
    · rintro _ ⟨F, hFA, hF, hGF, hFE, rfl⟩
      refine ⟨⟨F, hFA, hF, (Set.subset_insert _ _).trans hGF, hFE, rfl⟩, ?_⟩
      simp only [iff_true]
      exact Or.inr (hGF (Set.mem_insert _ _))

/-- Lemma C.2: for disjoint countably infinite `A, B, D` covering `X`,
`C₂ = {B ∪ F : F ⊆ A finite} ∪ {D}` has `CDim = 0`, `NBDim = 1`, infinite
Littlestone dimension and `(C₂)∞∩ = C₂`. -/
theorem lemma_C_2 [Countable X] {A B D : Set X} (hA : A.Infinite) (hB : B.Infinite)
    (hDinf : D.Infinite) (hAB : Disjoint A B) (hAD : Disjoint A D) (hBD : Disjoint B D)
    (hcover : A ∪ B ∪ D = Set.univ) :
    HasClosureDimension (Examples.finiteExtensionClass A B D) 0 ∧
      (⋂₀ Examples.finiteExtensionClass A B D).Finite ∧
      NBDim (Examples.finiteExtensionClass A B D) = 1 ∧
      LiRamanTewari.HasInfiniteLittlestoneDimension (Examples.finiteExtensionClass A B D) ∧
      infClosure (Examples.finiteExtensionClass A B D) = Examples.finiteExtensionClass A B D := by
  set C := Examples.finiteExtensionClass A B D with hC
  have hmem : ∀ L, L ∈ C ↔ (∃ F ⊆ A, F.Finite ∧ L = B ∪ F) ∨ L = D := fun L => Iff.rfl
  have hBC : B ∈ C := (hmem B).2 (Or.inl ⟨∅, Set.empty_subset _, Set.finite_empty, by simp⟩)
  have hDC : D ∈ C := (hmem D).2 (Or.inr rfl)
  -- `D` meets no other member
  have hDdisj : ∀ F ⊆ A, Disjoint (B ∪ F) D := fun F hFA =>
    Disjoint.union_left hBD (Set.disjoint_of_subset_left hFA hAD)
  have hU : UUS C := by
    intro L hL
    rcases (hmem L).1 hL with ⟨F, -, -, rfl⟩ | rfl
    · exact hB.mono Set.subset_union_left
    · exact hDinf
  have hinter : ⋂₀ C ⊆ ∅ := fun x hx =>
    Set.disjoint_left.1 hBD (Set.mem_sInter.1 hx B hBC) (Set.mem_sInter.1 hx D hDC)
  -- nested members
  have hnest : ∀ L ∈ C, ∀ L' ∈ C, L ⊆ L' → (L' = D → L = D) ∧ (L' ≠ D → B ⊆ L) := by
    intro L hL L' hL' hLL'
    rcases (hmem L).1 hL with ⟨F, hFA, -, rfl⟩ | rfl
    · refine ⟨fun hL'D => ?_, fun _ => Set.subset_union_left⟩
      subst hL'D
      obtain ⟨b, hb⟩ := hB.nonempty
      exact absurd (hLL' (Or.inl hb)) (Set.disjoint_left.1 hBD hb)
    · refine ⟨fun _ => rfl, fun hL'D => ?_⟩
      rcases (hmem L').1 hL' with ⟨F', hF'A, -, rfl⟩ | rfl
      · obtain ⟨d, hd⟩ := hDinf.nonempty
        exact absurd (hLL' hd) (Set.disjoint_right.1 (hDdisj F' hF'A) hd)
      · exact absurd rfl hL'D
  have hclos : infClosure C = C := by
    refine Set.Subset.antisymm ?_ (subset_infClosure' hU)
    rintro K ⟨F, hF, ⟨L0, hL0⟩, rfl, hinf⟩
    by_cases hDF : D ∈ F
    · have hFD : F = {D} := by
        refine Set.eq_singleton_iff_unique_mem.2 ⟨hDF, fun L hL => ?_⟩
        rcases (hmem L).1 (hF hL) with ⟨F', hF'A, -, rfl⟩ | rfl
        · exfalso
          refine hinf (Set.finite_empty.subset fun x hx => ?_)
          exact Set.disjoint_left.1 (hDdisj F' hF'A) (Set.mem_sInter.1 hx _ hL)
            (Set.mem_sInter.1 hx _ hDF)
        · rfl
      rw [hFD, Set.sInter_singleton]
      exact hDC
    · have hFB : ∀ L ∈ F, ∃ F' ⊆ A, F'.Finite ∧ L = B ∪ F' := fun L hL =>
        ((hmem L).1 (hF hL)).resolve_right fun h => hDF (h ▸ hL)
      obtain ⟨F0, hF0A, hF0, rfl⟩ := hFB L0 hL0
      refine (hmem _).2 (Or.inl ⟨⋂₀ F ∩ A, Set.inter_subset_right,
        (hF0.subset fun x hx => ?_), ?_⟩)
      · rcases Set.mem_sInter.1 hx.1 _ hL0 with h | h
        · exact absurd h (Set.disjoint_left.1 hAB hx.2)
        · exact h
      · ext x
        constructor
        · intro hx
          rcases Set.mem_sInter.1 hx _ hL0 with h | h
          · exact Or.inl h
          · exact Or.inr ⟨hx, hF0A h⟩
        · rintro (h | h)
          · exact Set.mem_sInter.2 fun L hL => by
              obtain ⟨F', -, -, rfl⟩ := hFB L hL
              exact Or.inl h
          · exact h.1
  refine ⟨⟨fun S hS ⟨L, hL, hSL⟩ => ?_, Or.inl rfl⟩, Set.finite_empty.subset hinter, ?_, ?_,
    hclos⟩
  · -- closure dimension `0`
    obtain ⟨s, hs⟩ := Finset.card_pos.1 hS
    by_cases hSD : (↑S : Set X) ⊆ D
    · refine hDinf.mono fun x hx L' hL' => ?_
      rcases (hmem L').1 hL'.1 with ⟨F', hF'A, -, rfl⟩ | rfl
      · exact absurd (hL'.2 hs) (Set.disjoint_right.1 (hDdisj F' hF'A) (hSD hs))
      · exact hx
    · refine hB.mono fun x hx L' hL' => ?_
      rcases (hmem L').1 hL'.1 with ⟨F', -, -, rfl⟩ | rfl
      · exact Or.inl hx
      · exact absurd hL'.2 hSD
  · -- `NBDim = 1`
    refine le_antisymm ?_ (one_le_NBDimK ⟨B, hBC⟩ hU ⊤)
    rw [NBDim, NBDimK_le_iff]
    intro d T hT
    rcases d with _ | _ | d
    · exact hT.elim
    · rfl
    · exfalso
      obtain ⟨hl, ⟨i0⟩, -, hsub, hfin, hch⟩ := hT
      rw [hclos] at hl
      have hchC : ∀ i, (T.child i).label ∈ C := fun i => hclos ▸ (hch i).label_mem
      by_cases hTD : T.label = D
      · have : ∀ i, (T.child i).label = D := fun i =>
          (hnest _ (hchC i) _ hl (hsub i)).1 hTD
        refine hDinf (hfin.subset fun x hx => Set.mem_iInter.2 fun i => ?_)
        rw [this i]; exact hx
      · refine hB (hfin.subset fun x hx => Set.mem_iInter.2 fun i => ?_)
        exact (hnest _ (hchC i) _ hl (hsub i)).2 hTD hx
  · -- infinite Littlestone dimension
    intro m
    obtain ⟨T, hT⟩ := finiteExtension_shatters hA hAB m ∅ ∅ Set.finite_empty Set.finite_empty
      (Set.empty_subset _) (Set.disjoint_empty _)
    refine ⟨T, littlestoneShattered_mono ?_ T hT⟩
    rintro _ ⟨F, hFA, hF, -, -, rfl⟩
    exact (hmem _).2 (Or.inl ⟨F, hFA, hF, rfl⟩)

/-! ## Appendix D: Helly number versus nested branching dimension -/

/-- Pad a word of length at most `q` with `false` to a point of `{0,1}^q`. -/
def padWord (q : ℕ) (s : List Bool) : Fin q → Bool := fun i => s.getD i false

/-- A word is a prefix of its padding. -/
theorem prefix_padWord {q : ℕ} {s : List Bool} (hs : s.length ≤ q) :
    s <+: List.ofFn (padWord q s) := by
  rw [List.prefix_iff_eq_take]
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  simp [padWord, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]

/-- Every `L_s` is infinite. -/
theorem prefixLanguage_infinite {q : ℕ} {s : List Bool} (hs : s.length ≤ q) :
    (Examples.prefixLanguage q s).Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (padWord q s, n))
    (fun a b h => by simpa using h) fun _ => prefix_padWord hs

/-- Two prefix languages meeting in a point have comparable words. -/
theorem prefix_comparable {q : ℕ} {s t : List Bool} {p : (Fin q → Bool) × ℕ}
    (hs : p ∈ Examples.prefixLanguage q s) (ht : p ∈ Examples.prefixLanguage q t)
    (hst : t.length ≤ s.length) : t <+: s :=
  List.prefix_of_prefix_length_le ht hs hst

/-- Longer words give smaller languages. -/
theorem prefixLanguage_mono {q : ℕ} {s t : List Bool} (hts : t <+: s) :
    Examples.prefixLanguage q s ⊆ Examples.prefixLanguage q t :=
  fun _ hp => hts.trans hp

/-- A subfamily of `C_bin,q` with pairwise infinite intersections contains its
longest word's language in its intersection. -/
theorem prefixClass_sInter_of_pairwise {q : ℕ} {F : Set (Set ((Fin q → Bool) × ℕ))}
    (hF : F ⊆ Examples.prefixClass q) (hne : F.Nonempty)
    (hpair : ∀ L ∈ F, ∀ L' ∈ F, (L ∩ L').Nonempty) :
    ∃ s : List Bool, s.length ≤ q ∧ Examples.prefixLanguage q s ⊆ ⋂₀ F := by
  have hfin : {s : List Bool | s.length ≤ q ∧ Examples.prefixLanguage q s ∈ F}.Finite :=
    (List.finite_length_le Bool q).subset fun s hs => hs.1
  obtain ⟨L, hL⟩ := hne
  obtain ⟨s0, hs0, rfl⟩ := hF hL
  obtain ⟨s, ⟨hsq, hsF⟩, hmax⟩ := Set.exists_max_image _ List.length hfin ⟨s0, hs0, hL⟩
  refine ⟨s, hsq, fun p hp M hM => ?_⟩
  obtain ⟨t, htq, rfl⟩ := hF hM
  obtain ⟨p', hp1, hp2⟩ := hpair _ hsF _ hM
  exact prefixLanguage_mono (prefix_comparable hp1 hp2 (hmax t ⟨htq, hM⟩)) hp

/-- The complete binary prefix tree below `L_s`. -/
def prefixTree (q : ℕ) : ℕ → List Bool → LTree ((Fin q → Bool) × ℕ)
  | 0, s => LTree.leaf (Examples.prefixLanguage q s)
  | r + 1, s => LTree.mk (Examples.prefixLanguage q s) Bool fun b => prefixTree q r (s ++ [b])

/-- The root label of `prefixTree`. -/
theorem prefixTree_label (q r : ℕ) (s : List Bool) :
    (prefixTree q r s).label = Examples.prefixLanguage q s := by
  cases r <;> rfl

/-- The prefix tree below a word of length `|s| ≤ q - r` has depth `r + 1`. -/
theorem isNBTree_prefixTree {q : ℕ} :
    ∀ (r : ℕ) (s : List Bool), s.length + r ≤ q →
      IsNBTree (Examples.prefixClass q) ⊤ (r + 1) (prefixTree q r s) := by
  have hmem : ∀ s : List Bool, s.length ≤ q →
      Examples.prefixLanguage q s ∈ infClosure (Examples.prefixClass q) := fun s hs =>
    ⟨{Examples.prefixLanguage q s}, by simpa using ⟨s, hs, rfl⟩, by simp, by simp,
      prefixLanguage_infinite hs⟩
  intro r
  induction r with
  | zero =>
    intro s hs
    exact ⟨hmem s (by omega), show IsEmpty PEmpty from inferInstance⟩
  | succ r ih =>
    intro s hs
    refine ⟨hmem s (by omega), ⟨true⟩, le_top, fun (b : Bool) => ?_, ?_,
      fun (b : Bool) => ih (s ++ [b]) (by simp; omega)⟩
    · change (prefixTree q r (s ++ [b])).label ⊆ _
      rw [prefixTree_label]
      exact prefixLanguage_mono (List.prefix_append _ _)
    · refine Set.finite_empty.subset fun p hp => ?_
      rw [Set.mem_iInter] at hp
      have h1 := hp true
      have h0 := hp false
      change p ∈ (prefixTree q r (s ++ [true])).label at h1
      change p ∈ (prefixTree q r (s ++ [false])).label at h0
      rw [prefixTree_label] at h1 h0
      have := prefix_comparable h1 h0 (by simp)
      simp at this

/-- Lemma D.1: for `q ≥ 1`, `CDim(C_bin,q) = 0`, `h_fin(C_bin,q) = 2` and
`NBDim(C_bin,q) = q + 1`. -/
theorem lemma_D_1 {q : ℕ} (hq : 1 ≤ q) :
    HasClosureDimension (Examples.prefixClass q) 0 ∧ (⋂₀ Examples.prefixClass q).Finite ∧
      hfin (Examples.prefixClass q) = 2 ∧ NBDim (Examples.prefixClass q) = q + 1 := by
  classical
  set C := Examples.prefixClass q with hC
  have hinter : ⋂₀ C = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun p hp => ?_
    rw [Set.mem_sInter] at hp
    have h1 := hp _ ⟨[true], by simp; omega, rfl⟩
    have h0 := hp _ ⟨[false], by simp; omega, rfl⟩
    have := prefix_comparable h1 h0 (by simp)
    simp at this
  have hH2 : HellyAtMost C 2 := by
    intro F hF hne hfin
    by_contra hno
    have hpair : ∀ L ∈ F, ∀ L' ∈ F, (L ∩ L').Nonempty := by
      intro L hL L' hL'
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      refine hno ⟨{L, L'}, Set.insert_subset hL (Set.singleton_subset_iff.2 hL'), by simp, ?_, ?_⟩
      · exact (Set.encard_insert_le _ _).trans (by simp; norm_num)
      · rw [Set.sInter_pair, hempty]; exact Set.finite_empty
    obtain ⟨s, hs, hsub⟩ := prefixClass_sInter_of_pairwise hF hne hpair
    exact prefixLanguage_infinite hs (hfin.subset hsub)
  have hhfin : hfin C = 2 := by
    refine le_antisymm (hfin_le_of_hellyAtMost (by norm_num) hH2) (le_iInf₂ fun h hP => ?_)
    obtain ⟨h1, hH⟩ := hP
    by_contra hlt
    have hh : h = 1 := by
      have : h < 2 := by exact_mod_cast not_le.1 hlt
      omega
    subst hh
    obtain ⟨G, hGC, ⟨L, hL⟩, hGc, hGfin⟩ := hH C subset_rfl ⟨_, ⟨[], by simp, rfl⟩⟩
      (by rw [hinter]; exact Set.finite_empty)
    have hG : G = {L} := by
      ext M
      exact ⟨fun hM => Set.encard_le_one_iff.1 (by exact_mod_cast hGc) _ _ hM hL,
        fun hM => hM ▸ hL⟩
    rw [hG, Set.sInter_singleton] at hGfin
    obtain ⟨s, hs, rfl⟩ := hGC hL
    exact prefixLanguage_infinite hs hGfin
  refine ⟨⟨fun S hS ⟨L, hL, hSL⟩ => ?_, Or.inl rfl⟩, by rw [hinter]; exact Set.finite_empty,
    hhfin, ?_⟩
  · obtain ⟨x, hx⟩ := Finset.card_pos.1 hS
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (x.1, n))
      (fun a b h => by simpa using h) fun n => ?_
    intro M ⟨hM, hSM⟩
    obtain ⟨t, -, rfl⟩ := hM
    have hxM : x ∈ Examples.prefixLanguage q t := hSM (Finset.mem_coe.2 hx)
    exact hxM
  apply le_antisymm
  · -- upper bound: count the words of languages containing `K`
    let f : Set ((Fin q → Bool) × ℕ) → ℕ := fun K =>
      q + 1 - {t : List Bool | t.length ≤ q ∧ K ⊆ Examples.prefixLanguage q t}.ncard
    have hfinW : ∀ K, {t : List Bool | t.length ≤ q ∧ K ⊆ Examples.prefixLanguage q t}.Finite :=
      fun K => (List.finite_length_le Bool q).subset fun t ht => ht.1
    have hcard : ∀ K ∈ infClosure C,
        {t : List Bool | t.length ≤ q ∧ K ⊆ Examples.prefixLanguage q t}.ncard ≤ q + 1 := by
      intro K hK
      obtain ⟨p, hp⟩ := (infinite_of_mem_infClosure hK).nonempty
      calc _ ≤ (↑(Finset.range (q + 1)) : Set ℕ).ncard := by
            refine Set.ncard_le_ncard_of_injOn List.length (fun t ht => ?_) (fun t ht t' ht' h => ?_)
              (Finset.finite_toSet _)
            · simp only [Finset.coe_range, Set.mem_Iio]; exact Nat.lt_succ_of_le ht.1
            · rcases le_total t.length t'.length with h' | h'
              · exact (prefix_comparable (ht'.2 hp) (ht.2 hp) h').eq_of_length h
              · exact ((prefix_comparable (ht.2 hp) (ht'.2 hp) h').eq_of_length h.symm).symm
        _ = q + 1 := by rw [Set.ncard_coe_finset, Finset.card_range]
    have h := nbdim_le_of_measure (C := C) f (lo := 0) (hi := q) (fun _ _ => Nat.zero_le _)
      (fun K hK => by
        have : 1 ≤ {t : List Bool | t.length ≤ q ∧ K ⊆ Examples.prefixLanguage q t}.ncard :=
          Nat.one_le_iff_ne_zero.2 (Set.ncard_ne_zero_of_mem (a := [])
            ⟨Nat.zero_le _, fun p _ => List.nil_prefix⟩ (hfinW K))
        simp only [f]
        omega)
      (fun K hK K' hK' hss => by
        have hlt : {t : List Bool | t.length ≤ q ∧ K' ⊆ Examples.prefixLanguage q t}.ncard <
            {t : List Bool | t.length ≤ q ∧ K ⊆ Examples.prefixLanguage q t}.ncard := by
          refine Set.ncard_lt_ncard ⟨fun t ht => ⟨ht.1, hss.subset.trans ht.2⟩, fun hle => ?_⟩
            (hfinW K)
          obtain ⟨F, hF, -, rfl, -⟩ := hK
          obtain ⟨p, hp', hp⟩ := Set.exists_of_ssubset hss
          rw [Set.mem_sInter] at hp
          push_neg at hp
          obtain ⟨M, hM, hpM⟩ := hp
          obtain ⟨t, htq, rfl⟩ := hF hM
          exact hpM ((hle ⟨htq, Set.sInter_subset_of_mem hM⟩).2 hp')
        have := hcard K hK
        simp only [f]
        omega)
    simpa using h
  · have hT := isNBTree_prefixTree (q := q) q [] (by simp)
    have h := le_krank_of_isNBTree hT
    have hm := hT.label_mem
    rw [prefixTree_label] at h hm
    have h2 := h.trans (krank_le_NBDimK hm)
    show _ ≤ NBDimK C ⊤
    exact_mod_cast h2

/-- Distinct indices omit distinct rows. -/
theorem omitLanguage_injective (k : ℕ) : Function.Injective (Examples.omitLanguage k) := by
  intro i j h
  have : ((i, 0) : Fin k × ℕ) ∈ Examples.omitLanguage k j ↔ (i, 0) ∈ Examples.omitLanguage k i := by
    rw [h]
  simp only [Examples.omitLanguage, Set.mem_setOf_eq, ne_eq, not_true_eq_false, iff_false,
    not_not] at this
  exact this

/-- Members of `(C_omit,k)∞∩` are unions of rows, omit some row and contain some
row. -/
theorem omitClass_rows {k : ℕ} {K : Set (Fin k × ℕ)} (hK : K ∈ infClosure (Examples.omitClass k)) :
    (∀ p, p ∈ K ↔ (p.1, 0) ∈ K) ∧ (∃ i, (i, 0) ∉ K) ∧ ∃ i, (i, 0) ∈ K := by
  obtain ⟨F, hF, ⟨L, hL⟩, rfl, hinf⟩ := hK
  refine ⟨fun p => ?_, ?_, ?_⟩
  · simp only [Set.mem_sInter]
    refine forall₂_congr fun M hM => ?_
    obtain ⟨i, rfl⟩ := hF hM
    simp [Examples.omitLanguage]
  · obtain ⟨i, rfl⟩ := hF hL
    exact ⟨i, fun h => by simpa [Examples.omitLanguage] using h _ hL⟩
  · obtain ⟨p, hp⟩ := hinf.nonempty
    refine ⟨p.1, ?_⟩
    simp only [Set.mem_sInter] at hp ⊢
    intro M hM
    obtain ⟨i, rfl⟩ := hF hM
    simpa [Examples.omitLanguage] using hp _ hM

/-- Lemma D.2: for `k ≥ 2`, `CDim(C_omit,k) = 0`, `h_fin(C_omit,k) = k` and
`NBDim(C_omit,k) = k - 1`. -/
theorem lemma_D_2 {k : ℕ} (hk : 2 ≤ k) :
    HasClosureDimension (Examples.omitClass k) 0 ∧ (⋂₀ Examples.omitClass k).Finite ∧
      hfin (Examples.omitClass k) = k ∧ NBDim (Examples.omitClass k) = ((k - 1 : ℕ) : ℕ∞) := by
  classical
  set C := Examples.omitClass k with hC
  have hinter : ⋂₀ C = ∅ := by
    ext p
    simp only [Set.mem_sInter, Set.mem_empty_iff_false, iff_false, not_forall]
    exact ⟨_, ⟨p.1, rfl⟩, by simp [Examples.omitLanguage]⟩
  have hU : UUS C := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨j, hj⟩ : ∃ j : Fin k, j ≠ i := by
      by_cases h0 : i.val = 0
      · exact ⟨⟨1, by omega⟩, fun h => by simp [Fin.ext_iff] at h; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h => by simp [Fin.ext_iff] at h; omega⟩
    exact Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (j, n))
      (fun a b h => by simpa using h) fun n => by simpa [Examples.omitLanguage] using hj
  have hHk : HellyAtMost C k := by
    intro F hF hne hfin
    refine ⟨F, subset_rfl, hne, ?_, hfin⟩
    calc F.encard ≤ (Set.range (Examples.omitLanguage k)).encard := Set.encard_le_encard hF
      _ ≤ (Set.univ : Set (Fin k)).encard := by
          rw [← Set.image_univ]; exact Set.encard_image_le _ _
      _ = k := by simp [Set.encard_univ]
  have hhfin : hfin C = k := by
    refine le_antisymm (hfin_le_of_hellyAtMost (by omega) hHk) (le_iInf₂ fun h hP => ?_)
    obtain ⟨h1, hH⟩ := hP
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨G, hGF, hGne, hGc, hGfin⟩ := hH C subset_rfl ⟨_, ⟨⟨0, by omega⟩, rfl⟩⟩
      (by rw [hinter]; exact Set.finite_empty)
    have hJ := Set.encard_preimage_of_injective_subset_range (omitLanguage_injective k) hGF
    obtain ⟨i, hi⟩ : ∃ i, i ∉ Examples.omitLanguage k ⁻¹' G := by
      by_contra hall
      push_neg at hall
      have : Examples.omitLanguage k ⁻¹' G = Set.univ := Set.eq_univ_of_forall hall
      rw [this, Set.encard_univ] at hJ
      simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin] at hJ
      exact absurd (hJ ▸ hGc) (not_le.2 hlt)
    refine (Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (i, n))
      (fun a b h => by simpa using h) fun n => ?_) hGfin
    rw [Set.mem_sInter]
    intro M hM
    obtain ⟨j, rfl⟩ := hGF hM
    have hji : j ≠ i := fun h => hi (by rw [Set.mem_preimage, ← h]; exact hM)
    simpa [Examples.omitLanguage] using hji.symm
  refine ⟨⟨fun S hS ⟨L, hL, hSL⟩ => ?_, Or.inl rfl⟩, by rw [hinter]; exact Set.finite_empty,
    hhfin, ?_⟩
  · obtain ⟨s, hs⟩ := Finset.card_pos.1 hS
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (s.1, n))
      (fun a b h => by simpa using h) fun n => ?_
    intro M ⟨hM, hSM⟩
    obtain ⟨i, rfl⟩ := hM
    simpa [Examples.omitLanguage] using hSM hs
  -- NBDim
  have hup : NBDim C ≤ ((k - 1 : ℕ) : ℕ∞) := by
    have := nbdim_le_of_measure (C := C)
      (fun K => (Finset.univ.filter fun i : Fin k => ((i, 0) : Fin k × ℕ) ∈ K).card)
      (lo := 1) (hi := k - 1)
      (fun K hK => by
        obtain ⟨-, -, i, hi⟩ := omitClass_rows hK
        exact Finset.card_pos.2 ⟨i, by simpa using hi⟩)
      (fun K hK => by
        dsimp only
        obtain ⟨-, ⟨i, hi⟩, -⟩ := omitClass_rows hK
        have : (Finset.univ.filter fun i : Fin k => ((i, 0) : Fin k × ℕ) ∈ K) ⊂ Finset.univ :=
          Finset.ssubset_univ_iff.2 fun h => hi (by
            have := Finset.mem_univ i; rw [← h] at this; simpa using this)
        have := Finset.card_lt_card this
        simp only [Finset.card_univ, Fintype.card_fin] at this
        omega)
      (fun K hK K' hK' hss => by
        apply Finset.card_lt_card
        obtain ⟨hrow, -, -⟩ := omitClass_rows hK
        obtain ⟨p, hp', hp⟩ := Set.exists_of_ssubset hss
        refine ⟨fun i hi => by simp only [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, hss.subset hi.2⟩,
          fun hsub => hp ((hrow p).2 ?_)⟩
        have : p.1 ∈ Finset.univ.filter fun i : Fin k => ((i, 0) : Fin k × ℕ) ∈ K' := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          obtain ⟨hrow', -, -⟩ := omitClass_rows hK'
          exact (hrow' p).1 hp'
        have := hsub this
        simpa using this)
    rwa [show k - 1 - 1 + 1 = k - 1 by omega] at this
  have hlow := hfin_infClosure_le C
  rw [← hfin_eq_hfin_infClosure hU, hhfin] at hlow
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.coe_ne_top _) hup)
  rw [← hn] at hup hlow ⊢
  have h1 : n ≤ k - 1 := by exact_mod_cast hup
  have h2 : k ≤ n + 1 := by exact_mod_cast hlow
  congr 1
  omega

end GenLimit.PrivateUniformGeneration.Results
