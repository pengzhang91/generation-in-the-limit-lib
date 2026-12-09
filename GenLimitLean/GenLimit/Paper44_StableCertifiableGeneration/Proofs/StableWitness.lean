import GenLimit.Paper44_StableCertifiableGeneration.Proofs.Dimensions

/-!
# Theorem 3.4: stable generation and finite witnesses

* If direction: from an assignment satisfying conditions (1) and (2), the
  generator `witnessGenerator` outputs the common core of the languages
  sharing the witness of any consistent language whose witness has been
  observed. Every witness is then a stable generation teaching set
  (Definition 5.3), which also gives `SGTD ≤ SNC⁺` in Theorem 5.7.
* Only-if direction: the phase construction of the paper. For each target
  `L`, phases alternately add the least unseen element of `L` and the least
  repetition-free continuation over the unseen part of `L` that changes the
  output. Stability forces termination, and the canonical choices make the
  constructions of two mutually consistent languages coincide.
-/

namespace GenLimit.StableCertifiableGeneration

universe u

variable {X : Type u}

/-! ## If direction -/

/-- The generator of the if direction of Theorem 3.4: if some `L ∈ H` has
`T L ⊆ supp σ ⊆ L`, output the common core of all languages sharing the
witness `T L` (for an arbitrarily chosen such `L`); otherwise output `X`. -/
noncomputable def witnessGenerator [Infinite X] (H : Set (Set X))
    (T : Set X → Finset X) : Generator X :=
  Generator.ofFun fun σ => by
    classical
    exact if h : ∃ L, L ∈ H ∧ (↑(T L) : Set X) ⊆ supp σ ∧ supp σ ⊆ L then
      Generic.subclassCore {L' | L' ∈ H ∧ T L' = T (Classical.choose h)}
    else Set.univ

theorem witnessGenerator_apply [Infinite X] {H : Set (Set X)}
    {T : Set X → Finset X} (hT : IsStableWitnessAssignment H T) {K : Set X}
    (hK : K ∈ H) {τ : List X} (h1 : (↑(T K) : Set X) ⊆ supp τ) (h2 : supp τ ⊆ K) :
    witnessGenerator H T τ =
      Generic.subclassCore {L' | L' ∈ H ∧ T L' = T K} := by
  classical
  obtain ⟨hTsub, hinf, hmut⟩ := hT
  have h : ∃ L, L ∈ H ∧ (↑(T L) : Set X) ⊆ supp τ ∧ supp τ ⊆ L := ⟨K, hK, h1, h2⟩
  have hspec := Classical.choose_spec h
  have heq : T (Classical.choose h) = T K :=
    hmut _ hspec.1 K hK (hspec.2.1.trans h2) (h1.trans hspec.2.2)
  have hf : (by
      classical
      exact if h : ∃ L, L ∈ H ∧ (↑(T L) : Set X) ⊆ supp τ ∧ supp τ ⊆ L then
        Generic.subclassCore {L' | L' ∈ H ∧ T L' = T (Classical.choose h)}
      else Set.univ : Set X) = Generic.subclassCore {L' | L' ∈ H ∧ T L' = T K} := by
    rw [dif_pos h, heq]
  unfold witnessGenerator
  have hinfK := hinf K hK
  rw [Generator.ofFun_apply_of_infinite]
  · exact hf
  · rw [hf]; exact hinfK

/-- Under conditions (1) and (2), every witness `T K` is a stable generation
teaching set of `K` for `witnessGenerator H T`. -/
theorem witnessGenerator_teachingSet [Infinite X] {H : Set (Set X)}
    {T : Set X → Finset X} (hT : IsStableWitnessAssignment H T) {K : Set X}
    (hK : K ∈ H) : IsStableGenerationTeachingSet (witnessGenerator H T) K (T K) := by
  have hsub : ∀ τ : List X, supp τ ⊆ K → (↑(T K) : Set X) ⊆ supp τ →
      witnessGenerator H T τ ⊆ K := by
    intro τ h2 h1
    rw [witnessGenerator_apply hT hK h1 h2]
    intro x hx
    exact hx K ⟨hK, rfl⟩
  refine ⟨hT.1 K hK, fun σ σ' h2 h1 h3 => ?_⟩
  have h2' : supp (σ ++ σ') ⊆ K := by
    rw [supp_append]; exact Set.union_subset h2 (fun x hx => (h3 hx).1)
  have h1' : (↑(T K) : Set X) ⊆ supp (σ ++ σ') := by
    rw [supp_append]; exact h1.trans Set.subset_union_left
  refine ⟨?_, hsub _ h2' h1'⟩
  rw [witnessGenerator_apply hT hK h1 h2, witnessGenerator_apply hT hK h1' h2']

/-- A generator for which every target has a stable generation teaching set
is a stable generator. -/
theorem isStableGenerator_of_teachingSets {G : Generator X} {H : Set (Set X)}
    (hG : ∀ K ∈ H, ∃ T, IsStableGenerationTeachingSet G K T) :
    IsStableGenerator G H := by
  intro K hK e he
  obtain ⟨T, hTK, hT⟩ := hG K hK
  obtain ⟨n₀, hn₀⟩ := he.eventually_subset T hTK
  have key : ∀ n, n₀ ≤ n → G (textPrefix e n₀) = G (textPrefix e n) ∧
      G (textPrefix e n) ⊆ K := by
    intro n hn
    obtain ⟨ρ, hρ, -, hρs⟩ := he.textPrefix_eq_append hn
    rw [hρ]
    exact hT _ _ (he.supp_textPrefix_subset n₀) (hn₀ n₀ le_rfl) hρs
  exact ⟨n₀, fun n hn => ⟨((key n hn).1).symm, (key n₀ le_rfl).2⟩⟩

/-- A generator for which every target has a generation teaching set is a
generator in the limit. -/
theorem isLimitGenerator_of_teachingSets {G : Generator X} {H : Set (Set X)}
    (hG : ∀ K ∈ H, ∃ T, IsGenerationTeachingSet G K T) :
    IsLimitGenerator G H := by
  intro K hK e he
  obtain ⟨T, hTK, hT⟩ := hG K hK
  obtain ⟨n₀, hn₀⟩ := he.eventually_subset T hTK
  exact ⟨n₀, fun n hn => hT _ (he.supp_textPrefix_subset n) (hn₀ n hn)⟩

/-- Theorem 3.4, if direction. -/
theorem stablyGeneratable_of_assignment [Infinite X] {H : Set (Set X)}
    {T : Set X → Finset X} (hT : IsStableWitnessAssignment H T) :
    StablyGeneratable H :=
  ⟨witnessGenerator H T, isStableGenerator_of_teachingSets fun _ hK =>
    ⟨_, witnessGenerator_teachingSet hT hK⟩⟩

/-! ## Only-if direction -/

section Construction

open Classical

theorem exists_argminNat {α : Type*} (f : α → ℕ) {S : Set α} (h : S.Nonempty) :
    ∃ a ∈ S, ∀ y ∈ S, f a ≤ f y := by
  have h' : ∃ k, ∃ a ∈ S, f a = k := by
    obtain ⟨a, ha⟩ := h
    exact ⟨_, a, ha, rfl⟩
  obtain ⟨a, ha, hfa⟩ := Nat.find_spec h'
  refine ⟨a, ha, fun y hy => ?_⟩
  rw [hfa]
  exact Nat.find_min' h' ⟨y, hy, rfl⟩

/-- A minimiser of `f` on `S`, when `S` is nonempty. -/
noncomputable def argminNat {α : Type*} [Nonempty α] (f : α → ℕ) (S : Set α) : α :=
  if h : S.Nonempty then Classical.choose (exists_argminNat f h)
  else Classical.arbitrary α

theorem argminNat_spec {α : Type*} [Nonempty α] (f : α → ℕ) {S : Set α}
    (h : S.Nonempty) : argminNat f S ∈ S ∧ ∀ y ∈ S, f (argminNat f S) ≤ f y := by
  unfold argminNat
  rw [dif_pos h]
  exact Classical.choose_spec (exists_argminNat f h)

theorem argminNat_eq {α : Type*} [Nonempty α] {f : α → ℕ} (hf : Function.Injective f)
    {S : Set α} {a : α} (ha : a ∈ S) (hmin : ∀ y ∈ S, f a ≤ f y) :
    argminNat f S = a := by
  obtain ⟨h1, h2⟩ := argminNat_spec f ⟨a, ha⟩
  exact hf (le_antisymm (h2 a ha) (hmin _ h1))

theorem nodup_append_of_not_mem {τ ρ : List X} (h1 : τ.Nodup) (h2 : ρ.Nodup)
    (h3 : ∀ x ∈ ρ, x ∉ τ) : (τ ++ ρ).Nodup := by
  rw [List.nodup_append]
  refine ⟨h1, h2, ?_⟩
  intro a ha b hb hab
  subst hab
  exact h3 _ hb ha

theorem prefix_chain_mono {s : ℕ → List X} (hpre : ∀ k, s k <+: s (k + 1)) {k k' : ℕ}
    (h : k ≤ k') : s k <+: s k' := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (hpre _)

/-- A prefix chain of repetition-free lists exhausting `L` is the chain of prefixes of an
enumeration of `L`. -/
theorem chain_enumeration [Nonempty X] {L : Set X} (s : ℕ → List X)
    (hpre : ∀ k, s k <+: s (k + 1)) (hlen : ∀ k, k ≤ (s k).length)
    (hnd : ∀ k, (s k).Nodup) (hL : ∀ k, supp (s k) ⊆ L)
    (hex : ∀ x ∈ L, ∃ k, x ∈ s k) :
    ∃ e : ℕ → X, IsEnumeration e L ∧ ∀ k l, l <+: s k → l = textPrefix e l.length := by
  have hmono : ∀ {k k'}, k ≤ k' → s k <+: s k' := fun h => prefix_chain_mono hpre h
  let e : ℕ → X := fun n => (s (n + 1)).getD n (Classical.arbitrary X)
  have agree : ∀ k i (h : i < (s k).length), e i = (s k)[i] := by
    intro k i h
    have h2 : i < (s (i + 1)).length := Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (hlen _)
    have he : e i = (s (i + 1))[i] := by
      simp [e, List.getD_eq_getElem?_getD, h2]
    rw [he]
    rcases le_total k (i + 1) with hk | hk
    · exact ((hmono hk).getElem h).symm
    · exact ((hmono hk).getElem h2)
  refine ⟨e, ⟨?_, ?_⟩, ?_⟩
  · intro i j hij
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this hij.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    have hj : j < (s (j + 1)).length := Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (hlen _)
    have hi : i < (s (j + 1)).length := lt_trans hlt hj
    rw [agree (j + 1) i hi, agree (j + 1) j hj] at hij
    exact hne ((List.Nodup.getElem_inj_iff (hnd (j + 1))).mp hij)
  · ext x
    constructor
    · rintro ⟨n, rfl⟩
      have h2 : n < (s (n + 1)).length := Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (hlen _)
      rw [agree (n + 1) n h2]
      exact hL _ (List.getElem_mem h2)
    · intro hx
      obtain ⟨k, hk⟩ := hex x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hk
      exact ⟨i, agree k i hi⟩
  · intro k l hl
    have hlen' : l.length ≤ (s k).length := hl.length_le
    apply List.ext_getElem
    · rw [textPrefix_length]
    · intro i h1 h2
      have h3 : i < (s k).length := lt_of_lt_of_le h1 hlen'
      rw [show l[i] = (s k)[i] from (hl.getElem h1), ← agree k i h3]
      simp [textPrefix]

variable [Nonempty X] (G : Generator X) (encX : X → ℕ) (encL : List X → ℕ)

/-- The continuations over the unseen part of `L` that change the output of `G`. -/
def changes (L : Set X) (η : List X) : Set (List X) :=
  {ρ | ρ.Nodup ∧ supp ρ ⊆ L \ supp η ∧ G (η ++ ρ) ≠ G η}

/-- The least unseen element of `L`. -/
noncomputable def zpick (L : Set X) (τ : List X) : X :=
  argminNat encX (L \ supp τ)

/-- The least repetition-free output-changing continuation. -/
noncomputable def rpick (L : Set X) (η : List X) : List X :=
  argminNat encL (changes G L η)

/-- One phase of the construction. -/
noncomputable def phase (L : Set X) (τ : List X) : List X × Bool :=
  if (changes G L (τ ++ [zpick encX L τ])).Nonempty then
    ((τ ++ [zpick encX L τ]) ++ rpick G encL L (τ ++ [zpick encX L τ]), true)
  else (τ ++ [zpick encX L τ], false)

/-- The run of the construction on `L`. -/
noncomputable def run (L : Set X) : ℕ → List X × Bool
  | 0 => ([], true)
  | k + 1 =>
    if (run L k).2 = true then phase G encX encL L (run L k).1 else run L k

variable {G encX encL}

theorem phase_true {L : Set X} {τ : List X}
    (h : (changes G L (τ ++ [zpick encX L τ])).Nonempty) :
    phase G encX encL L τ = ((τ ++ [zpick encX L τ]) ++
      rpick G encL L (τ ++ [zpick encX L τ]), true) := by
  unfold phase; rw [if_pos h]

theorem phase_false {L : Set X} {τ : List X}
    (h : ¬ (changes G L (τ ++ [zpick encX L τ])).Nonempty) :
    phase G encX encL L τ = (τ ++ [zpick encX L τ], false) := by
  unfold phase; rw [if_neg h]

theorem run_zero (L : Set X) : run G encX encL L 0 = ([], true) := rfl

theorem run_succ_true {L : Set X} {k : ℕ} (h : (run G encX encL L k).2 = true) :
    run G encX encL L (k + 1) = phase G encX encL L (run G encX encL L k).1 := by
  rw [run]; rw [if_pos h]

theorem run_succ_false {L : Set X} {k : ℕ} (h : (run G encX encL L k).2 = false) :
    run G encX encL L (k + 1) = run G encX encL L k := by
  rw [run]; rw [if_neg (by simp [h])]

theorem zpick_mem {L : Set X} (hL : L.Infinite) (τ : List X) :
    zpick encX L τ ∈ L \ supp τ :=
  (argminNat_spec encX (hL.diff (supp_finite τ)).nonempty).1

theorem zpick_le {L : Set X} (τ : List X) {y : X} (hy : y ∈ L \ supp τ) :
    encX (zpick encX L τ) ≤ encX y :=
  (argminNat_spec encX ⟨y, hy⟩).2 y hy

theorem zpick_eq {L : Set X} (hX : Function.Injective encX) {τ : List X} {z : X}
    (hz : z ∈ L \ supp τ) (hmin : ∀ y ∈ L \ supp τ, encX z ≤ encX y) :
    zpick encX L τ = z := argminNat_eq hX hz hmin

theorem rpick_mem {L : Set X} {η : List X} (h : (changes G L η).Nonempty) :
    rpick G encL L η ∈ changes G L η := (argminNat_spec encL h).1

theorem rpick_le {L : Set X} {η ρ : List X} (h : ρ ∈ changes G L η) :
    encL (rpick G encL L η) ≤ encL ρ := (argminNat_spec encL ⟨ρ, h⟩).2 ρ h

theorem rpick_eq {L : Set X} (hE : Function.Injective encL) {η ρ : List X}
    (h : ρ ∈ changes G L η) (hmin : ∀ y ∈ changes G L η, encL ρ ≤ encL y) :
    rpick G encL L η = ρ := argminNat_eq hE h hmin

theorem changes_mono {L L' : Set X} {η ρ : List X} (h : ρ ∈ changes G L η)
    (hL' : supp ρ ⊆ L') : ρ ∈ changes G L' η :=
  ⟨h.1, fun x hx => ⟨hL' hx, (h.2.1 hx).2⟩, h.2.2⟩

/-- Properties of the first part of a phase. -/
theorem eta_props {L : Set X} (hL : L.Infinite) {τ : List X} (hτ : τ.Nodup)
    (hτL : supp τ ⊆ L) :
    (τ ++ [zpick encX L τ]).Nodup ∧ supp (τ ++ [zpick encX L τ]) ⊆ L := by
  have hz := zpick_mem (encX := encX) hL τ
  refine ⟨nodup_append_of_not_mem hτ (by simp) ?_, ?_⟩
  · intro x hx
    simp only [List.mem_singleton] at hx
    subst hx; exact hz.2
  · rw [supp_append]
    refine Set.union_subset hτL ?_
    intro x hx
    simp only [supp, List.mem_singleton, Set.mem_setOf_eq] at hx
    subst hx; exact hz.1

theorem phase_props {L : Set X} (hL : L.Infinite) {τ : List X} (hτ : τ.Nodup)
    (hτL : supp τ ⊆ L) :
    (phase G encX encL L τ).1.Nodup ∧ supp (phase G encX encL L τ).1 ⊆ L ∧
      (τ ++ [zpick encX L τ]) <+: (phase G encX encL L τ).1 ∧
      τ.length + 1 ≤ (phase G encX encL L τ).1.length := by
  obtain ⟨hn, hs⟩ := eta_props (encX := encX) hL hτ hτL
  by_cases hN : (changes G L (τ ++ [zpick encX L τ])).Nonempty
  · rw [phase_true hN]
    have hρ := rpick_mem (encL := encL) hN
    refine ⟨nodup_append_of_not_mem hn hρ.1 fun x hx => (hρ.2.1 hx).2, ?_, ?_, ?_⟩
    · rw [supp_append]; exact Set.union_subset hs fun x hx => (hρ.2.1 hx).1
    · exact List.prefix_append _ _
    · simp
  · rw [phase_false hN]
    exact ⟨hn, hs, List.prefix_refl _, by simp⟩

theorem phase_flag_iff {L : Set X} {τ : List X} :
    (phase G encX encL L τ).2 = true ↔ (changes G L (τ ++ [zpick encX L τ])).Nonempty := by
  by_cases hN : (changes G L (τ ++ [zpick encX L τ])).Nonempty
  · rw [phase_true hN]; simp [hN]
  · rw [phase_false hN]; simp [hN]

theorem run_inv {L : Set X} (hL : L.Infinite) (k : ℕ) :
    (run G encX encL L k).1.Nodup ∧ supp (run G encX encL L k).1 ⊆ L := by
  induction k with
  | zero => simp [run_zero]
  | succ k ih =>
    by_cases hb : (run G encX encL L k).2 = true
    · rw [run_succ_true hb]
      exact (phase_props hL ih.1 ih.2).imp id (fun h => h.1)
    · rw [run_succ_false (by simpa using hb)]; exact ih

theorem run_prefix {L : Set X} (hL : L.Infinite) (k : ℕ) :
    (run G encX encL L k).1 <+: (run G encX encL L (k + 1)).1 := by
  by_cases hb : (run G encX encL L k).2 = true
  · rw [run_succ_true hb]
    have hi := run_inv (G := G) (encX := encX) (encL := encL) hL k
    exact (List.prefix_append _ _).trans (phase_props hL hi.1 hi.2).2.2.1
  · rw [run_succ_false (by simpa using hb)]

theorem run_eta_prefix {L : Set X} (hL : L.Infinite) {k : ℕ}
    (hb : (run G encX encL L k).2 = true) :
    ((run G encX encL L k).1 ++ [zpick encX L (run G encX encL L k).1]) <+:
      (run G encX encL L (k + 1)).1 := by
  rw [run_succ_true hb]
  have hi := run_inv (G := G) (encX := encX) (encL := encL) hL k
  exact (phase_props hL hi.1 hi.2).2.2.1

theorem run_length {L : Set X} (hL : L.Infinite) {k : ℕ}
    (hb : (run G encX encL L k).2 = true) : k ≤ (run G encX encL L k).1.length := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hb' : (run G encX encL L k).2 = true := by
      by_contra hc
      rw [run_succ_false (by simpa using hc)] at hb
      exact hc hb
    rw [run_succ_true hb'] at hb ⊢
    have hi := run_inv (G := G) (encX := encX) (encL := encL) hL k
    have := (phase_props (encX := encX) (encL := encL) (G := G) hL hi.1 hi.2).2.2.2
    have := ih hb'
    omega

theorem run_const_after {L : Set X} {k₀ : ℕ} (h : (run G encX encL L k₀).2 = false) {k : ℕ}
    (hk : k₀ ≤ k) : run G encX encL L k = run G encX encL L k₀ := by
  induction hk with
  | refl => rfl
  | step _ ih =>
    rw [run_succ_false (by rw [ih]; exact h), ih]

theorem run_terminates [Countable X] {H : Set (Set X)} (hG : IsStableGenerator G H)
    (hX : Function.Injective encX) {L : Set X} (hLH : L ∈ H) (hL : L.Infinite) :
    ∃ k, (run G encX encL L k).2 = false := by
  by_contra hcon
  have hflag : ∀ k, (run G encX encL L k).2 = true := fun k => by
    by_contra hk
    exact hcon ⟨k, by simpa using hk⟩
  let s : ℕ → List X := fun k => (run G encX encL L k).1
  have hpre : ∀ k, s k <+: s (k + 1) := fun k => run_prefix hL k
  have hlen : ∀ k, k ≤ (s k).length := fun k => run_length hL (hflag k)
  have hnd : ∀ k, (s k).Nodup := fun k => (run_inv hL k).1
  have hsub : ∀ k, supp (s k) ⊆ L := fun k => (run_inv hL k).2
  have hex : ∀ x ∈ L, ∃ k, x ∈ s k := by
    intro x hx
    by_contra hnot
    push_neg at hnot
    let z : ℕ → X := fun k => zpick encX L (s k)
    have hzle : ∀ k, encX (z k) ≤ encX x := fun k => zpick_le _ ⟨hx, hnot k⟩
    have hzmem : ∀ k, z k ∈ s (k + 1) := fun k =>
      (run_eta_prefix hL (hflag k)).subset
        (List.mem_append_right _ (List.mem_singleton_self _))
    have hzn : ∀ k, z k ∉ s k := fun k => (zpick_mem hL (s k)).2
    have hinj : Function.Injective z := by
      intro k k' h
      by_contra hne
      wlog hlt : k < k' generalizing k k'
      · exact this h.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
      exact hzn k' (h ▸ (prefix_chain_mono hpre (Nat.succ_le_of_lt hlt)).subset (hzmem k))
    have hfin : (Set.range fun k => encX (z k)).Finite :=
      (Set.finite_Iic (encX x)).subset (by rintro _ ⟨k, rfl⟩; exact hzle k)
    exact Set.infinite_range_of_injective (hX.comp hinj) hfin
  obtain ⟨e, he, hpfx⟩ := chain_enumeration s hpre hlen hnd hsub hex
  obtain ⟨n₁, hn₁⟩ := hG L hLH e he
  have hb := hflag n₁
  have hb1 : (phase G encX encL L (s n₁)).2 = true := by
    rw [← run_succ_true hb]; exact hflag _
  have hN := phase_flag_iff.mp hb1
  have hρ := rpick_mem (encL := encL) hN
  have hrun := run_succ_true hb
  rw [phase_true hN] at hrun
  have hηρ : (s n₁ ++ [zpick encX L (s n₁)]) ++ rpick G encL L (s n₁ ++ [zpick encX L (s n₁)])
      = s (n₁ + 1) := (congrArg Prod.fst hrun).symm
  have hη : (s n₁ ++ [zpick encX L (s n₁)]) <+: s (n₁ + 1) := run_eta_prefix hL hb
  have e1 := hpfx (n₁ + 1) _ hη
  have e2 := hpfx (n₁ + 1) ((s n₁ ++ [zpick encX L (s n₁)]) ++
      rpick G encL L (s n₁ ++ [zpick encX L (s n₁)])) (by rw [hηρ])
  have hl1 : n₁ ≤ (s n₁ ++ [zpick encX L (s n₁)]).length := by
    have := hlen n₁; simp; omega
  have hl2 : n₁ ≤ ((s n₁ ++ [zpick encX L (s n₁)]) ++
      rpick G encL L (s n₁ ++ [zpick encX L (s n₁)])).length := by
    simp at hl1 ⊢; omega
  apply hρ.2.2
  calc G ((s n₁ ++ [zpick encX L (s n₁)]) ++ rpick G encL L (s n₁ ++ [zpick encX L (s n₁)]))
      = G (textPrefix e ((s n₁ ++ [zpick encX L (s n₁)]) ++
          rpick G encL L (s n₁ ++ [zpick encX L (s n₁)])).length) := by
        exact congrArg G e2
    _ = G (textPrefix e n₁) := (hn₁ _ hl2).1
    _ = G (textPrefix e (s n₁ ++ [zpick encX L (s n₁)]).length) := ((hn₁ _ hl1).1).symm
    _ = G (s n₁ ++ [zpick encX L (s n₁)]) := (congrArg G e1).symm

/-- The final list of a run. -/
noncomputable def finalList (r : ℕ → List X × Bool) : List X :=
  if h : ∃ k, (r k).2 = false then (r (Nat.find h)).1 else []

/-- The sequence `σ_L` of the construction. -/
noncomputable def sigma (G : Generator X) (encX : X → ℕ) (encL : List X → ℕ) (L : Set X) :
    List X :=
  finalList (run G encX encL L)

theorem sigma_spec {L : Set X} (h : ∃ k, (run G encX encL L k).2 = false) :
    ∃ k, (run G encX encL L k).2 = true ∧ (run G encX encL L (k + 1)).2 = false ∧
      sigma G encX encL L = (run G encX encL L (k + 1)).1 ∧
      ∀ j, k + 1 ≤ j → run G encX encL L j = run G encX encL L (k + 1) := by
  have hs : sigma G encX encL L = (run G encX encL L (Nat.find h)).1 := by
    unfold sigma finalList; rw [dif_pos h]
  have h0 := Nat.find_spec h
  have hne : Nat.find h ≠ 0 := by
    intro h00; rw [h00, run_zero] at h0; simp at h0
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
  have hk1 : (run G encX encL L k).2 = true := by
    have := Nat.find_min h (show k < Nat.find h by omega)
    simpa using this
  rw [hk] at h0 hs
  exact ⟨k, hk1, h0, hs, fun j hj => run_const_after h0 hj⟩

theorem sigma_props {L : Set X} (hL : L.Infinite)
    (hex : ∃ k, (run G encX encL L k).2 = false) :
    (sigma G encX encL L).Nodup ∧ supp (sigma G encX encL L) ⊆ L ∧
      (∀ ρ : List X, ρ.Nodup → supp ρ ⊆ L \ supp (sigma G encX encL L) →
        G (sigma G encX encL L ++ ρ) = G (sigma G encX encL L)) ∧
      ∀ k, (run G encX encL L k).1 <+: sigma G encX encL L := by
  obtain ⟨k, hk, hk1, hsig, hconst⟩ := sigma_spec hex
  have hrun := run_succ_true hk
  have hN : ¬ (changes G L ((run G encX encL L k).1 ++
      [zpick encX L (run G encX encL L k).1])).Nonempty := by
    intro hN
    have := (phase_flag_iff (G := G) (encX := encX) (encL := encL)).mpr hN
    rw [← hrun] at this
    rw [this] at hk1; exact absurd hk1 (by simp)
  have hrun2 := hrun
  rw [phase_false hN] at hrun2
  have hsig2 : sigma G encX encL L =
      (run G encX encL L k).1 ++ [zpick encX L (run G encX encL L k).1] := by
    rw [hsig, hrun2]
  have hinv := run_inv (G := G) (encX := encX) (encL := encL) hL (k + 1)
  rw [← hsig] at hinv
  refine ⟨hinv.1, hinv.2, ?_, ?_⟩
  · intro ρ hρ hρs
    by_contra hne
    rw [hsig2] at hρs hne
    exact hN ⟨ρ, hρ, hρs, hne⟩
  · intro k'
    rw [hsig]
    rcases le_total k' (k + 1) with h | h
    · exact prefix_chain_mono (fun j => run_prefix (G := G) (encX := encX) (encL := encL) hL j) h
    · rw [hconst k' h]

theorem sigma_subset [Countable X] {H : Set (Set X)} (hG : IsStableGenerator G H)
    {L : Set X} (hLH : L ∈ H) (hL : L.Infinite)
    (hex : ∃ k, (run G encX encL L k).2 = false) :
    G (sigma G encX encL L) ⊆ L := by
  obtain ⟨hnd, hsub, hlock, -⟩ := sigma_props hL hex
  obtain ⟨e, he, hpre⟩ := exists_enumeration_extending hL hnd hsub
  obtain ⟨n₀, hn₀⟩ := hG L hLH e he
  obtain ⟨ρ, hρ, hρn, hρs⟩ :=
    he.textPrefix_eq_append (le_max_right n₀ (sigma G encX encL L).length)
  rw [hpre] at hρ hρs
  have h1 := hlock ρ hρn hρs
  have h2 := hn₀ (max n₀ (sigma G encX encL L).length) (le_max_left _ _)
  rw [hρ, h1] at h2
  exact h2.1.trans_subset h2.2

theorem phase_agree {L L' : Set X} (hX : Function.Injective encX)
    (hE : Function.Injective encL) (hL : L.Infinite) (hL' : L'.Infinite) {τ : List X}
    (hτ : τ.Nodup) (hτL : supp τ ⊆ L) (hτL' : supp τ ⊆ L')
    (h1 : supp (phase G encX encL L τ).1 ⊆ L')
    (h2 : supp (phase G encX encL L' τ).1 ⊆ L) :
    phase G encX encL L τ = phase G encX encL L' τ := by
  have hzL := zpick_mem (encX := encX) hL τ
  have hzL' := zpick_mem (encX := encX) hL' τ
  have hη1 := (phase_props (G := G) (encX := encX) (encL := encL) hL hτ hτL).2.2.1
  have hη2 := (phase_props (G := G) (encX := encX) (encL := encL) hL' hτ hτL').2.2.1
  have hzL_mem : zpick encX L τ ∈ supp (phase G encX encL L τ).1 :=
    hη1.subset (List.mem_append_right _ (List.mem_singleton_self _))
  have hzL'_mem : zpick encX L' τ ∈ supp (phase G encX encL L' τ).1 :=
    hη2.subset (List.mem_append_right _ (List.mem_singleton_self _))
  have hz : zpick encX L τ = zpick encX L' τ := by
    have a1 := zpick_le (encX := encX) (L := L') τ ⟨h1 hzL_mem, hzL.2⟩
    have a2 := zpick_le (encX := encX) (L := L) τ ⟨h2 hzL'_mem, hzL'.2⟩
    exact hX (le_antisymm a2 a1)
  by_cases hN : (changes G L (τ ++ [zpick encX L τ])).Nonempty <;>
    by_cases hN' : (changes G L' (τ ++ [zpick encX L' τ])).Nonempty
  · have hρ := rpick_mem (encL := encL) hN
    have hρ' := rpick_mem (encL := encL) hN'
    have hs1 := h1
    have hs2 := h2
    rw [phase_true hN, supp_append] at hs1
    rw [phase_true hN', supp_append] at hs2
    rw [phase_true hN, phase_true hN']
    rw [hz] at hρ ⊢
    have m1 : rpick G encL L (τ ++ [zpick encX L' τ]) ∈
        changes G L' (τ ++ [zpick encX L' τ]) := by
      refine changes_mono hρ fun x hx => hs1 (Or.inr ?_)
      rw [hz]; exact hx
    have m2 : rpick G encL L' (τ ++ [zpick encX L' τ]) ∈
        changes G L (τ ++ [zpick encX L' τ]) :=
      changes_mono hρ' fun x hx => hs2 (Or.inr hx)
    have := hE (le_antisymm (rpick_le m2) (rpick_le m1))
    rw [this]
  · exfalso
    have hρ := rpick_mem (encL := encL) hN
    have hs1 := h1
    rw [phase_true hN, supp_append] at hs1
    exact hN' ⟨rpick G encL L (τ ++ [zpick encX L τ]),
      changes_mono (L := L) (L' := L') (by rw [← hz]; exact hρ)
        fun x hx => hs1 (Or.inr hx)⟩
  · exfalso
    have hρ' := rpick_mem (encL := encL) hN'
    have hs2 := h2
    rw [phase_true hN', supp_append] at hs2
    exact hN ⟨rpick G encL L' (τ ++ [zpick encX L' τ]),
      changes_mono (L := L') (L' := L) (by rw [hz]; exact hρ')
        fun x hx => hs2 (Or.inr hx)⟩
  · rw [phase_false hN, phase_false hN', hz]

theorem run_agree {L L' : Set X} (hX : Function.Injective encX)
    (hE : Function.Injective encL) (hL : L.Infinite) (hL' : L'.Infinite)
    (hex : ∃ k, (run G encX encL L k).2 = false)
    (hex' : ∃ k, (run G encX encL L' k).2 = false)
    (h1 : supp (sigma G encX encL L) ⊆ L') (h2 : supp (sigma G encX encL L') ⊆ L) :
    run G encX encL L = run G encX encL L' := by
  obtain ⟨-, -, -, hpL⟩ := sigma_props hL hex
  obtain ⟨-, -, -, hpL'⟩ := sigma_props hL' hex'
  funext k
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hb : (run G encX encL L k).2 = true
    · have hb' : (run G encX encL L' k).2 = true := by rw [← ih]; exact hb
      have hrunL := run_succ_true hb
      have hrunL' := run_succ_true hb'
      rw [ih] at hrunL
      have hinv' := run_inv (G := G) (encX := encX) (encL := encL) hL' k
      have hinv := run_inv (G := G) (encX := encX) (encL := encL) hL k
      have sτ : supp (run G encX encL L' k).1 ⊆ L := by
        rw [← ih]; exact hinv.2
      have e1 : supp (phase G encX encL L (run G encX encL L' k).1).1 ⊆ L' := by
        rw [← hrunL]
        exact fun x hx => h1 ((hpL (k + 1)).subset hx)
      have e2 : supp (phase G encX encL L' (run G encX encL L' k).1).1 ⊆ L := by
        rw [← hrunL']
        exact fun x hx => h2 ((hpL' (k + 1)).subset hx)
      rw [hrunL, hrunL']
      exact phase_agree hX hE hL hL' hinv'.1 sτ hinv'.2 e1 e2
    · have hb' : (run G encX encL L' k).2 = false := by rw [← ih]; simpa using hb
      rw [run_succ_false (by simpa using hb), run_succ_false hb', ih]

end Construction

/-- Termination, locking and agreement packaged for the construction. -/
theorem exists_assignment_of_stable_aux [Countable X] [Nonempty X] {H : Set (Set X)}
    (hH : Generic.UUS H) {G : Generator X} (hG : IsStableGenerator G H) :
    ∃ T : Set X → Finset X, IsStableWitnessAssignment H T ∧
      ∀ L ∈ H, ∃ σ : List X, σ.Nodup ∧ supp σ = ↑(T L) ∧
        ∀ ρ : List X, ρ.Nodup → supp ρ ⊆ L \ supp σ →
          G (σ ++ ρ) = G σ ∧ G σ ⊆ L := by
  classical
  obtain ⟨encX, hX⟩ := Countable.exists_injective_nat X
  obtain ⟨encL, hE⟩ := Countable.exists_injective_nat (List X)
  have hex : ∀ L ∈ H, ∃ k, (run G encX encL L k).2 = false :=
    fun L hL => run_terminates hG hX hL (hH L hL)
  let T : Set X → Finset X := fun L => if L ∈ H then (sigma G encX encL L).toFinset else ∅
  have hTL : ∀ L ∈ H, T L = (sigma G encX encL L).toFinset := fun L hL => if_pos hL
  have hTs : ∀ L ∈ H, (↑(T L) : Set X) = supp (sigma G encX encL L) := by
    intro L hL
    rw [hTL L hL]; exact List.coe_toFinset _
  have key : ∀ L ∈ H, ∀ L' ∈ H, (↑(T L) : Set X) ⊆ L' → (↑(T L') : Set X) ⊆ L →
      sigma G encX encL L = sigma G encX encL L' := by
    intro L hL L' hL' h1 h2
    rw [hTs L hL] at h1
    rw [hTs L' hL'] at h2
    have := run_agree hX hE (hH L hL) (hH L' hL') (hex L hL) (hex L' hL') h1 h2
    unfold sigma
    rw [this]
  have hsupp : ∀ L ∈ H, (↑(T L) : Set X) ⊆ L := by
    intro L hL
    rw [hTs L hL]
    exact (sigma_props (hH L hL) (hex L hL)).2.1
  refine ⟨T, ⟨hsupp, ?_, ?_⟩, ?_⟩
  · intro L hL
    have hsub : G (sigma G encX encL L) ⊆ Generic.subclassCore {L' | L' ∈ H ∧ T L' = T L} := by
      intro x hx L' ⟨hL', hTeq⟩
      have h1 : (↑(T L) : Set X) ⊆ L' := hTeq ▸ hsupp L' hL'
      have h2 : (↑(T L') : Set X) ⊆ L := hTeq ▸ hsupp L hL
      have hs := key L hL L' hL' h1 h2
      rw [hs] at hx
      exact sigma_subset hG hL' (hH L' hL') (hex L' hL') hx
    exact (G.infinite_toFun _).mono hsub
  · intro L hL L' hL' h1 h2
    rw [hTL L hL, hTL L' hL', key L hL L' hL' h1 h2]
  · intro L hL
    obtain ⟨hnd, -, hlock, -⟩ := sigma_props (hH L hL) (hex L hL)
    exact ⟨sigma G encX encL L, hnd, (hTs L hL).symm, fun ρ hρ hρs =>
      ⟨hlock ρ hρ hρs, sigma_subset hG hL (hH L hL) (hex L hL)⟩⟩


/-- Theorem 3.4, only-if direction, with the locking property (3) of the
canonical sequences: for a stable generator `G`, there is an assignment `T`
satisfying (1) and (2), and each `T L` is the support of a repetition-free
sequence `σ ∈ L*` such that no repetition-free continuation over `L ∖ T L`
changes the output, which is contained in `L`. -/
theorem exists_assignment_of_stable [Countable X] {H : Set (Set X)}
    (hH : Generic.UUS H) {G : Generator X} (hG : IsStableGenerator G H) :
    ∃ T : Set X → Finset X, IsStableWitnessAssignment H T ∧
      ∀ L ∈ H, ∃ σ : List X, σ.Nodup ∧ supp σ = ↑(T L) ∧
        ∀ ρ : List X, ρ.Nodup → supp ρ ⊆ L \ supp σ →
          G (σ ++ ρ) = G σ ∧ G σ ⊆ L := by
  rcases isEmpty_or_nonempty X with hXe | hXn
  · refine ⟨fun _ => ∅, ⟨fun L hL => ?_, fun L hL => ?_, fun L hL => ?_⟩, fun L hL => ?_⟩ <;>
    · exfalso
      obtain ⟨x, -⟩ := (hH L hL).nonempty
      exact hXe.false x
  · exact exists_assignment_of_stable_aux hH hG

/-- Theorem 3.4. -/
theorem stablyGeneratable_iff_assignment [Countable X] [Infinite X]
    {H : Set (Set X)} (hH : Generic.UUS H) :
    StablyGeneratable H ↔ ∃ T : Set X → Finset X, IsStableWitnessAssignment H T := by
  constructor
  · rintro ⟨G, hG⟩
    obtain ⟨T, hT, -⟩ := exists_assignment_of_stable hH hG
    exact ⟨T, hT⟩
  · rintro ⟨T, hT⟩
    exact stablyGeneratable_of_assignment hT

end GenLimit.StableCertifiableGeneration
