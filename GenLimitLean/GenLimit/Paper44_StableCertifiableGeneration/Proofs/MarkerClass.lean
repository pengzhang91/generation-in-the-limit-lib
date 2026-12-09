import GenLimit.Paper44_StableCertifiableGeneration.Proofs.Teaching

/-!
# Theorem C.2: `SGTD = 1` but `SNC⁺ = n`

Fix `n ≥ 1`, `r = n − 1`, `q = r²`, `N = (2q + 1)(q + 1)`, and let `F` range
over the `r`-element subsets of `[N] = Fin N`. The domain is
`(A ⊔ B) ⊔ (U ⊔ V)` with markers `A = Fin N`, `B = {F}`, and two copies `U`,
`V` of `ℕ`.

* `P i = {b_F : i ∉ F} ∪ A ∪ U ∪ V`, `Q F = {a_i : i ∈ F} ∪ B ∪ U ∪ V`;
* the collection: every `P i`, `P i ∖ {v}` (`v ∈ V`), `Q F`, `Q F ∖ {u}`
  (`u ∈ U`);
* the generator outputs `U` if some observed `a_i` is not covered by the
  sets `F` of the observed `b_F`, and `V` otherwise.

The lower bound `SNC⁺ ≥ n` is the counting argument of the paper: at most
`2q + 1` distinct witnesses among the `P i`, hence one witness shared by
`q + 1` of them, which is then shared by some `Q F` and spreads to all the
one-point deletions, making the common core finite.
-/

namespace GenLimit.StableCertifiableGeneration

namespace MarkerConstruction

/-- `r = n − 1`. -/
def r (n : ℕ) : ℕ := n - 1

/-- `q = r²`. -/
def q (n : ℕ) : ℕ := r n ^ 2

/-- `N = (2q + 1)(q + 1)`. -/
def N (n : ℕ) : ℕ := (2 * q n + 1) * (q n + 1)

/-- The `r`-element subsets of `[N]`. -/
abbrev RSubset (n : ℕ) : Type := {F : Finset (Fin (N n)) // F.card = r n}

/-- The domain `(A ⊔ B) ⊔ (U ⊔ V)`. -/
abbrev Dom (n : ℕ) : Type := (Fin (N n) ⊕ RSubset n) ⊕ (ℕ ⊕ ℕ)

/-- The marker `a_i`. -/
def a {n : ℕ} (i : Fin (N n)) : Dom n := .inl (.inl i)

/-- The marker `b_F`. -/
def b {n : ℕ} (F : RSubset n) : Dom n := .inl (.inr F)

/-- The infinite block `U`. -/
def U (n : ℕ) : Set (Dom n) := Set.range fun k : ℕ => .inr (.inl k)

/-- The infinite block `V`. -/
def V (n : ℕ) : Set (Dom n) := Set.range fun k : ℕ => .inr (.inr k)

/-- `P i = {b_F : i ∉ F} ∪ A ∪ U ∪ V`. -/
def P {n : ℕ} (i : Fin (N n)) : Set (Dom n) :=
  {x | ∃ F : RSubset n, i ∉ F.1 ∧ x = b F} ∪ Set.range a ∪ U n ∪ V n

/-- `Q F = {a_i : i ∈ F} ∪ B ∪ U ∪ V`. -/
def Q {n : ℕ} (F : RSubset n) : Set (Dom n) :=
  {x | ∃ i ∈ F.1, x = a i} ∪ Set.range b ∪ U n ∪ V n

/-- The collection `L_n`. -/
def markerClass (n : ℕ) : Set (Set (Dom n)) :=
  {L | ∃ i, L = P i ∨ ∃ v ∈ V n, L = P i \ {v}} ∪
    {L | ∃ F, L = Q F ∨ ∃ u ∈ U n, L = Q F \ {u}}

/-- `J(σ)`: indices of observed `a_i` that are not in any `F` with `b_F`
observed. -/
def J {n : ℕ} (σ : List (Dom n)) : Set (Fin (N n)) :=
  {i | a i ∈ σ ∧ ∀ F : RSubset n, b F ∈ σ → i ∉ F.1}

theorem U_infinite (n : ℕ) : (U n).Infinite :=
  Set.infinite_range_of_injective fun k k' h => by simpa using h

theorem V_infinite (n : ℕ) : (V n).Infinite :=
  Set.infinite_range_of_injective fun k k' h => by simpa using h

/-- The generator: `U` if `J(σ) ≠ ∅`, else `V`. -/
noncomputable def markerGenerator (n : ℕ) : Generator (Dom n) where
  toFun σ := by
    classical
    exact if (J σ).Nonempty then U n else V n
  infinite_toFun σ := by
    classical
    split_ifs
    · exact U_infinite n
    · exact V_infinite n

theorem N_pos (n : ℕ) : 0 < N n := by
  unfold N; exact Nat.mul_pos (by omega) (by omega)

theorem r_le_q (n : ℕ) : r n ≤ q n := by
  unfold q; exact Nat.le_self_pow (by norm_num) _

theorem n_le_N (n : ℕ) : n ≤ N n := by
  have h1 := r_le_q n
  have : n ≤ r n + 1 := by unfold r; omega
  unfold N; nlinarith

theorem r_lt_N (n : ℕ) : r n < N n := by
  have := r_le_q n; unfold N; nlinarith

theorem exists_rsubset (n : ℕ) : Nonempty (RSubset n) := by
  obtain ⟨u, -, -, hu⟩ := Finset.exists_subsuperset_card_eq
    (Finset.empty_subset (Finset.univ : Finset (Fin (N n)))) (by simp)
    (by simpa using (r_lt_N n).le)
  exact ⟨⟨u, hu⟩⟩

theorem dom_cases {n : ℕ} (x : Dom n) :
    (∃ j, x = a j) ∨ (∃ F, x = b F) ∨ x ∈ U n ∨ x ∈ V n := by
  rcases x with ((j | F) | (k | k))
  · exact Or.inl ⟨j, rfl⟩
  · exact Or.inr (Or.inl ⟨F, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨k, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨k, rfl⟩))

theorem U_not_V {n : ℕ} {x : Dom n} (h : x ∈ U n) : x ∉ V n := by
  obtain ⟨k, rfl⟩ := h
  rintro ⟨k', hk'⟩
  simp at hk'

theorem a_mem_P {n : ℕ} (i j : Fin (N n)) : a j ∈ P i :=
  Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))

theorem U_subset_P {n : ℕ} (i : Fin (N n)) : U n ⊆ P i :=
  fun _ hx => Or.inl (Or.inr hx)

theorem V_subset_P {n : ℕ} (i : Fin (N n)) : V n ⊆ P i :=
  fun _ hx => Or.inr hx

theorem U_subset_Q {n : ℕ} (F : RSubset n) : U n ⊆ Q F :=
  fun _ hx => Or.inl (Or.inr hx)

theorem V_subset_Q {n : ℕ} (F : RSubset n) : V n ⊆ Q F :=
  fun _ hx => Or.inr hx

theorem b_mem_Q {n : ℕ} (F F' : RSubset n) : b F' ∈ Q F :=
  Or.inl (Or.inl (Or.inr ⟨F', rfl⟩))

theorem a_mem_Q_iff {n : ℕ} (F : RSubset n) (j : Fin (N n)) : a j ∈ Q F ↔ j ∈ F.1 := by
  constructor
  · rintro (((⟨i, hi, h⟩ | ⟨F', h⟩) | h) | h)
    · have : i = j := by simpa [a] using h.symm
      exact this ▸ hi
    · simp [a, b] at h
    · obtain ⟨k, hk⟩ := h; simp [a] at hk
    · obtain ⟨k, hk⟩ := h; simp [a] at hk
  · intro h; exact Or.inl (Or.inl (Or.inl ⟨j, h, rfl⟩))

theorem b_mem_P_iff {n : ℕ} (i : Fin (N n)) (F : RSubset n) : b F ∈ P i ↔ i ∉ F.1 := by
  constructor
  · rintro (((⟨F', hF', h⟩ | ⟨j, h⟩) | h) | h)
    · have : F' = F := by simpa [b] using h.symm
      exact this ▸ hF'
    · simp [a, b] at h
    · obtain ⟨k, hk⟩ := h; simp [b] at hk
    · obtain ⟨k, hk⟩ := h; simp [b] at hk
  · intro h; exact Or.inl (Or.inl (Or.inl ⟨F, h, rfl⟩))

theorem a_not_U {n : ℕ} (j : Fin (N n)) : a j ∉ U n := by
  rintro ⟨k, hk⟩; simp [a] at hk

theorem a_not_V {n : ℕ} (j : Fin (N n)) : a j ∉ V n := by
  rintro ⟨k, hk⟩; simp [a] at hk

theorem b_not_U {n : ℕ} (F : RSubset n) : b F ∉ U n := by
  rintro ⟨k, hk⟩; simp [b] at hk

theorem b_not_V {n : ℕ} (F : RSubset n) : b F ∉ V n := by
  rintro ⟨k, hk⟩; simp [b] at hk

theorem U_not_ab {n : ℕ} {x : Dom n} (h : x ∈ U n) :
    (∀ j, x ≠ a j) ∧ (∀ F, x ≠ b F) := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨fun j h => by simp [a] at h, fun F h => by simp [b] at h⟩

theorem V_not_ab {n : ℕ} {x : Dom n} (h : x ∈ V n) :
    (∀ j, x ≠ a j) ∧ (∀ F, x ≠ b F) := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨fun j h => by simp [a] at h, fun F h => by simp [b] at h⟩

theorem a_inj {n : ℕ} {i j : Fin (N n)} (h : (a i : Dom n) = a j) : i = j := by
  simpa [a] using h

theorem b_inj {n : ℕ} {F F' : RSubset n} (h : (b F : Dom n) = b F') : F = F' := by
  simpa [b] using h

theorem a_ne_b {n : ℕ} (j : Fin (N n)) (F : RSubset n) : (a j : Dom n) ≠ b F := by
  simp [a, b]

/-- Every language of the collection contains `U ∪ V` minus one point. -/
theorem markerClass_UV {n : ℕ} {L : Set (Dom n)} (hL : L ∈ markerClass n) :
    ∃ x0 : Dom n, ∀ x, (x ∈ U n ∨ x ∈ V n) → x ≠ x0 → x ∈ L := by
  rcases hL with ⟨i, h | ⟨v, hv, h⟩⟩ | ⟨F, h | ⟨u, hu, h⟩⟩
  · exact ⟨a i, fun x hx _ => h ▸ hx.elim (fun hx => U_subset_P i hx) (fun hx => V_subset_P i hx)⟩
  · refine ⟨v, fun x hx hne => ?_⟩
    rw [h]
    exact ⟨hx.elim (fun hx => U_subset_P i hx) (fun hx => V_subset_P i hx), hne⟩
  · exact ⟨a (⟨0, N_pos n⟩), fun x hx _ => h ▸ hx.elim (fun hx => U_subset_Q F hx) (fun hx => V_subset_Q F hx)⟩
  · refine ⟨u, fun x hx hne => ?_⟩
    rw [h]
    exact ⟨hx.elim (fun hx => U_subset_Q F hx) (fun hx => V_subset_Q F hx), hne⟩

theorem markerClass_countable (n : ℕ) : (markerClass n).Countable := by
  have hU : (U n).Countable := Set.countable_range _
  have hV : (V n).Countable := Set.countable_range _
  have h1 : ((Set.range (P (n := n)) ∪ ⋃ i : Fin (N n), (fun v => P i \ {v}) '' V n) ∪
      (Set.range (Q (n := n)) ∪ ⋃ F : RSubset n, (fun u => Q F \ {u}) '' U n)).Countable :=
    (((Set.countable_range _).union
      (Set.countable_iUnion fun i => hV.image _))).union
      ((Set.countable_range _).union (Set.countable_iUnion fun F => hU.image _))
  refine h1.mono ?_
  rintro L ((⟨i, h | ⟨v, hv, h⟩⟩) | ⟨F, h | ⟨u, hu, h⟩⟩)
  · exact Or.inl (Or.inl ⟨i, h.symm⟩)
  · exact Or.inl (Or.inr (Set.mem_iUnion.2 ⟨i, v, hv, h.symm⟩))
  · exact Or.inr (Or.inl ⟨F, h.symm⟩)
  · exact Or.inr (Or.inr (Set.mem_iUnion.2 ⟨F, u, hu, h.symm⟩))

theorem markerClass_infinite (n : ℕ) : (markerClass n).Infinite := by
  let i0 : Fin (N n) := ⟨0, N_pos n⟩
  have hinj : Set.InjOn (fun v : Dom n => P i0 \ {v}) (V n) := by
    intro v hv v' hv' h
    have h' : P i0 \ {v} = P i0 \ {v'} := h
    have hvP : v ∈ P i0 := V_subset_P i0 hv
    have hvP' : v' ∈ P i0 := V_subset_P i0 hv'
    by_contra hne
    have : v' ∈ P i0 \ {v} := ⟨hvP', fun e => hne (e.symm)⟩
    rw [h'] at this
    exact this.2 rfl
  have hinf : ((fun v : Dom n => P i0 \ {v}) '' V n).Infinite :=
    (V_infinite n).image hinj
  refine hinf.mono ?_
  rintro L ⟨v, hv, rfl⟩
  exact Or.inl ⟨i0, Or.inr ⟨v, hv, rfl⟩⟩

theorem markerClass_cofinite (n : ℕ) :
    ∀ L ∈ markerClass n, L.Infinite ∧ Lᶜ.Finite := by
  intro L hL
  obtain ⟨x0, hx0⟩ := markerClass_UV hL
  refine ⟨?_, ?_⟩
  · have hinf : (U n \ {x0}).Infinite := (U_infinite n).diff (Set.finite_singleton x0)
    refine hinf.mono ?_
    intro x hx
    exact hx0 x (Or.inl hx.1) hx.2
  · have hfin : (Set.range (a (n := n)) ∪ Set.range (b (n := n)) ∪ {x0}).Finite :=
      ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_singleton _)
    refine hfin.subset ?_
    intro x hx
    rcases dom_cases x with ⟨j, rfl⟩ | ⟨F, rfl⟩ | hU | hV
    · exact Or.inl (Or.inl ⟨j, rfl⟩)
    · exact Or.inl (Or.inr ⟨F, rfl⟩)
    · by_cases he : x = x0
      · exact Or.inr he
      · exact absurd (hx0 x (Or.inl hU) he) hx
    · by_cases he : x = x0
      · exact Or.inr he
      · exact absurd (hx0 x (Or.inr hV) he) hx

theorem markerClass_uus (n : ℕ) : Generic.UUS (markerClass n) :=
  fun L hL => (markerClass_cofinite n L hL).1

theorem gen_eq_U {n : ℕ} {τ : List (Dom n)} (h : (J τ).Nonempty) :
    markerGenerator n τ = U n := by
  classical
  show (if (J τ).Nonempty then U n else V n) = U n
  rw [if_pos h]

theorem gen_eq_V {n : ℕ} {τ : List (Dom n)} (h : ¬ (J τ).Nonempty) :
    markerGenerator n τ = V n := by
  classical
  show (if (J τ).Nonempty then U n else V n) = V n
  rw [if_neg h]

theorem gen_P {n : ℕ} (i : Fin (N n)) {τ : List (Dom n)} (hsub : supp τ ⊆ P i)
    (hi : a i ∈ τ) : markerGenerator n τ = U n := by
  apply gen_eq_U
  refine ⟨i, hi, fun F hF hiF => ?_⟩
  have : b F ∈ P i := hsub hF
  exact (b_mem_P_iff i F).1 this hiF

theorem gen_Q {n : ℕ} (F : RSubset n) {τ : List (Dom n)} (hsub : supp τ ⊆ Q F)
    (hF : b F ∈ τ) : markerGenerator n τ = V n := by
  apply gen_eq_V
  rintro ⟨i, hi, hall⟩
  have : a i ∈ Q F := hsub hi
  exact hall F hF ((a_mem_Q_iff F i).1 this)

/-- Every target has a singleton stable generation teaching set (`{a_i}` for
the `P i` family, `{b_F}` for the `Q F` family). -/
theorem markerGenerator_teachingSet (n : ℕ) :
    ∀ L ∈ markerClass n, ∃ t : Dom n,
      IsStableGenerationTeachingSet (markerGenerator n) L {t} := by
  rintro L (⟨i, h | ⟨v, hv, h⟩⟩ | ⟨F, h | ⟨u, hu, h⟩⟩)
  · -- `L = P i`
    refine ⟨a i, ?_, fun σ σ' hσ hT hσ' => ?_⟩
    · simpa [h] using a_mem_P i i
    · have hσP : supp σ ⊆ P i := h ▸ hσ
      have hai : a i ∈ σ := hT (by simp)
      have h1 := gen_P i hσP hai
      have h2 := gen_P i (n := n) (τ := σ ++ σ')
        (by rw [supp_append]; exact Set.union_subset hσP (h ▸ hσ'.trans Set.diff_subset))
        (List.mem_append_left _ hai)
      rw [h1, h2]
      exact ⟨rfl, h ▸ U_subset_P i⟩
  · -- `L = P i \ {v}`
    have hvne : ∀ x ∈ U n, x ≠ v := fun x hx hxv => U_not_V hx (hxv ▸ hv)
    have hUL : U n ⊆ L := by
      rw [h]; exact fun x hx => ⟨U_subset_P i hx, hvne x hx⟩
    refine ⟨a i, ?_, fun σ σ' hσ hT hσ' => ?_⟩
    · have : a i ∈ L := by
        rw [h]; exact ⟨a_mem_P i i, fun e => a_not_V i (e ▸ hv)⟩
      simpa using this
    · have hLP : L ⊆ P i := h ▸ Set.diff_subset
      have hσP : supp σ ⊆ P i := hσ.trans hLP
      have hai : a i ∈ σ := hT (by simp)
      have h1 := gen_P i hσP hai
      have h2 := gen_P i (n := n) (τ := σ ++ σ')
        (by rw [supp_append]; exact Set.union_subset hσP (hσ'.trans Set.diff_subset |>.trans hLP))
        (List.mem_append_left _ hai)
      rw [h1, h2]
      exact ⟨rfl, hUL⟩
  · -- `L = Q F`
    refine ⟨b F, ?_, fun σ σ' hσ hT hσ' => ?_⟩
    · simpa [h] using b_mem_Q F F
    · have hσQ : supp σ ⊆ Q F := h ▸ hσ
      have hbF : b F ∈ σ := hT (by simp)
      have h1 := gen_Q F hσQ hbF
      have h2 := gen_Q F (n := n) (τ := σ ++ σ')
        (by rw [supp_append]; exact Set.union_subset hσQ (h ▸ hσ'.trans Set.diff_subset))
        (List.mem_append_left _ hbF)
      rw [h1, h2]
      exact ⟨rfl, h ▸ V_subset_Q F⟩
  · -- `L = Q F \ {u}`
    have hvne : ∀ x ∈ V n, x ≠ u := fun x hx hxu => U_not_V hu (hxu ▸ hx)
    have hVL : V n ⊆ L := by
      rw [h]; exact fun x hx => ⟨V_subset_Q F hx, hvne x hx⟩
    refine ⟨b F, ?_, fun σ σ' hσ hT hσ' => ?_⟩
    · have : b F ∈ L := by
        rw [h]; exact ⟨b_mem_Q F F, fun e => b_not_U F (e ▸ hu)⟩
      simpa using this
    · have hLQ : L ⊆ Q F := h ▸ Set.diff_subset
      have hσQ : supp σ ⊆ Q F := hσ.trans hLQ
      have hbF : b F ∈ σ := hT (by simp)
      have h1 := gen_Q F hσQ hbF
      have h2 := gen_Q F (n := n) (τ := σ ++ σ')
        (by rw [supp_append]; exact Set.union_subset hσQ (hσ'.trans Set.diff_subset |>.trans hLQ))
        (List.mem_append_left _ hbF)
      rw [h1, h2]
      exact ⟨rfl, hVL⟩

theorem markerClass_core_finite (n : ℕ) : (Generic.subclassCore (markerClass n)).Finite := by
  obtain ⟨F0⟩ := exists_rsubset n
  let i0 : Fin (N n) := ⟨0, N_pos n⟩
  have hfin : (Set.range (a (n := n)) ∪ Set.range (b (n := n))).Finite :=
    (Set.finite_range _).union (Set.finite_range _)
  refine hfin.subset ?_
  intro x hx
  rcases dom_cases x with ⟨j, rfl⟩ | ⟨F, rfl⟩ | hU | hV
  · exact Or.inl ⟨j, rfl⟩
  · exact Or.inr ⟨F, rfl⟩
  · exfalso
    have hmem : Q F0 \ {x} ∈ markerClass n := Or.inr ⟨F0, Or.inr ⟨x, hU, rfl⟩⟩
    exact (hx _ hmem).2 rfl
  · exfalso
    have hmem : P i0 \ {x} ∈ markerClass n := Or.inl ⟨i0, Or.inr ⟨x, hV, rfl⟩⟩
    exact (hx _ hmem).2 rfl

theorem markerGenerator_setDriven (n : ℕ) (σ τ : List (Dom n)) (h : supp σ = supp τ) :
    markerGenerator n σ = markerGenerator n τ := by
  have hmem : ∀ x, x ∈ σ ↔ x ∈ τ := fun x => Set.ext_iff.1 h x
  have hJ : J σ = J τ := by
    ext i
    simp only [J, Set.mem_setOf_eq, hmem]
  classical
  show (if (J σ).Nonempty then U n else V n) = (if (J τ).Nonempty then U n else V n)
  rw [hJ]

theorem markerGenerator_range_ncard (n : ℕ) :
    (Set.range (markerGenerator n).toFun).ncard = 2 := by
  have hne : U n ≠ V n := by
    intro h
    obtain ⟨x, hx⟩ := (U_infinite n).nonempty
    exact U_not_V hx (h ▸ hx)
  have hrange : Set.range (markerGenerator n).toFun = {U n, V n} := by
    classical
    ext X
    constructor
    · rintro ⟨σ, rfl⟩
      show (if (J σ).Nonempty then U n else V n) ∈ ({U n, V n} : Set (Set (Dom n)))
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · refine ⟨[a ⟨0, N_pos n⟩], ?_⟩
        apply gen_eq_U
        refine ⟨⟨0, N_pos n⟩, by simp, fun F hF => ?_⟩
        simp at hF
        exact absurd hF.symm (a_ne_b _ _)
      · refine ⟨[], gen_eq_V ?_⟩
        rintro ⟨i, hi, -⟩
        simp at hi
  rw [hrange]
  exact Set.ncard_pair hne

/-- Languages of the `P`-families. -/
def PType {n : ℕ} (L : Set (Dom n)) : Prop :=
  ∃ i, L = P i ∨ ∃ v ∈ V n, L = P i \ {v}

/-- Languages of the `Q`-families. -/
def QType {n : ℕ} (L : Set (Dom n)) : Prop :=
  ∃ F, L = Q F ∨ ∃ u ∈ U n, L = Q F \ {u}

theorem mem_markerClass_iff {n : ℕ} (L : Set (Dom n)) :
    L ∈ markerClass n ↔ PType L ∨ QType L := Iff.rfl

theorem PType.a_mem {n : ℕ} {L : Set (Dom n)} (h : PType L) (j : Fin (N n)) : a j ∈ L := by
  obtain ⟨i, rfl | ⟨v, hv, rfl⟩⟩ := h
  · exact a_mem_P i j
  · exact ⟨a_mem_P i j, fun e => a_not_V j (e ▸ hv)⟩

theorem PType.U_subset {n : ℕ} {L : Set (Dom n)} (h : PType L) : U n ⊆ L := by
  obtain ⟨i, rfl | ⟨v, hv, rfl⟩⟩ := h
  · exact U_subset_P i
  · exact fun x hx => ⟨U_subset_P i hx, fun e => U_not_V hx (e ▸ hv)⟩

theorem QType.V_subset {n : ℕ} {L : Set (Dom n)} (h : QType L) : V n ⊆ L := by
  obtain ⟨F, rfl | ⟨u, hu, rfl⟩⟩ := h
  · exact V_subset_Q F
  · exact fun x hx => ⟨V_subset_Q F hx, fun e => U_not_V hu (e ▸ hx)⟩

theorem QType.subset_Q {n : ℕ} {L : Set (Dom n)} (h : QType L) : ∃ F, L ⊆ Q F := by
  obtain ⟨F, rfl | ⟨u, hu, rfl⟩⟩ := h
  · exact ⟨F, le_rfl⟩
  · exact ⟨F, Set.diff_subset⟩

/-- The witness `{a_1, …, a_n}` used for the `P`-families. -/
noncomputable def T0 (n : ℕ) : Finset (Dom n) :=
  Finset.univ.image (fun k : Fin n => (a (Fin.castLE (n_le_N n) k) : Dom n))

theorem T0_card_le (n : ℕ) : (T0 n).card ≤ n := by
  unfold T0
  exact Finset.card_image_le.trans (by simp)

theorem T0_nonempty (n : ℕ) (hn : 1 ≤ n) : (T0 n).Nonempty :=
  ⟨a (Fin.castLE (n_le_N n) ⟨0, hn⟩), Finset.mem_image.2 ⟨⟨0, hn⟩, Finset.mem_univ _, rfl⟩⟩

theorem T0_not_subset {n : ℕ} (hn : 1 ≤ n) {L : Set (Dom n)} (hL : QType L) :
    ¬ (↑(T0 n) : Set (Dom n)) ⊆ L := by
  intro hsub
  obtain ⟨F, hF⟩ := hL.subset_Q
  have hsubF : Finset.univ.image (Fin.castLE (n_le_N n)) ⊆ F.1 := by
    intro j hj
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hj
    have : a (Fin.castLE (n_le_N n) k) ∈ L :=
      hsub (Finset.mem_coe.2 (Finset.mem_image.2 ⟨k, Finset.mem_univ _, rfl⟩))
    exact (a_mem_Q_iff F _).1 (hF this)
  have hc := Finset.card_le_card hsubF
  rw [Finset.card_image_of_injective _ (Fin.castLE_injective _), F.2] at hc
  simp only [Finset.card_univ, Fintype.card_fin] at hc
  unfold r at hc
  omega

open Classical in
/-- The assignment of the upper bound. -/
noncomputable def Tassign (n : ℕ) (L : Set (Dom n)) : Finset (Dom n) :=
  if PType L then T0 n else ∅

theorem markerClass_sncPlus_le (n : ℕ) (hn : 1 ≤ n) : SNCPlus (markerClass n) ≤ n := by
  classical
  refine (SNCPlus_le_iff (markerClass n) n).2 ⟨Tassign n, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro L hL
    by_cases hP : PType L
    · simp only [Tassign, if_pos hP]
      intro x hx
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      exact hP.a_mem _
    · simp [Tassign, hP]
  · intro L hL
    by_cases hP : PType L
    · refine (U_infinite n).mono ?_
      intro x hx L' hL'
      obtain ⟨hL'H, hT⟩ := hL'
      have hP' : PType L' := by
        by_contra hP'
        simp only [Tassign, if_pos hP, if_neg hP'] at hT
        exact (T0_nonempty n hn).ne_empty hT.symm
      exact hP'.U_subset hx
    · have hQ : QType L := (mem_markerClass_iff L).1 hL |>.resolve_left hP
      refine (V_infinite n).mono ?_
      intro x hx L' hL'
      obtain ⟨hL'H, hT⟩ := hL'
      have hP' : ¬ PType L' := by
        intro hP'
        simp only [Tassign, if_neg hP, if_pos hP'] at hT
        exact (T0_nonempty n hn).ne_empty hT
      exact ((mem_markerClass_iff L').1 hL'H |>.resolve_left hP').V_subset hx
  · intro L hL L' hL' h1 h2
    by_cases hP : PType L <;> by_cases hP' : PType L'
    · simp [Tassign, hP, hP']
    · exfalso
      have hQ' : QType L' := (mem_markerClass_iff L').1 hL' |>.resolve_left hP'
      simp only [Tassign, if_pos hP] at h1
      exact T0_not_subset hn hQ' h1
    · exfalso
      have hQ : QType L := (mem_markerClass_iff L).1 hL |>.resolve_left hP
      simp only [Tassign, if_pos hP'] at h2
      exact T0_not_subset hn hQ h2
    · simp [Tassign, hP, hP']
  · intro L hL
    by_cases hP : PType L
    · simp only [Tassign, if_pos hP]; exact T0_card_le n
    · simp [Tassign, hP]

/-- The indices `j` with `x ∉ P j`: `F` for `x = b_F`, and `∅` otherwise. -/
def Ef {n : ℕ} : Dom n → Finset (Fin (N n))
  | .inl (.inr F) => F.1
  | _ => ∅

/-- `E(T) = ⋃ {F : b_F ∈ T}`. -/
def E {n : ℕ} (T : Finset (Dom n)) : Finset (Fin (N n)) := by
  classical
  exact T.biUnion Ef

theorem mem_E {n : ℕ} (T : Finset (Dom n)) (j : Fin (N n)) :
    j ∈ E T ↔ ∃ x ∈ T, j ∈ Ef x := by
  classical
  unfold E
  simp [Finset.mem_biUnion]

theorem Ef_card_le {n : ℕ} (x : Dom n) : (Ef x).card ≤ r n := by
  rcases x with ((j | F) | (k | k))
  · simp [Ef]
  · exact F.2.le
  · simp [Ef]
  · simp [Ef]

theorem E_card_le {n : ℕ} (T : Finset (Dom n)) : (E T).card ≤ r n * T.card := by
  classical
  unfold E
  refine Finset.card_biUnion_le.trans ?_
  have := Finset.sum_le_card_nsmul T (fun x => (Ef x).card) (r n) (fun x _ => Ef_card_le x)
  rw [smul_eq_mul, mul_comm] at this
  exact this

theorem mem_P_iff {n : ℕ} (x : Dom n) (i : Fin (N n)) : x ∈ P i ↔ i ∉ Ef x := by
  rcases x with ((j | F) | (k | k))
  · simpa [Ef] using a_mem_P i j
  · exact b_mem_P_iff i F
  · simpa [Ef] using U_subset_P i (⟨k, rfl⟩ : (Sum.inr (Sum.inl k) : Dom n) ∈ U n)
  · simpa [Ef] using V_subset_P i (⟨k, rfl⟩ : (Sum.inr (Sum.inr k) : Dom n) ∈ V n)

/-- Fact (5): `T ⊆ P j ↔ j ∉ E(T)`. -/
theorem subset_P_iff {n : ℕ} (T : Finset (Dom n)) (j : Fin (N n)) :
    (↑T : Set (Dom n)) ⊆ P j ↔ j ∉ E T := by
  constructor
  · intro h hj
    obtain ⟨x, hx, hjx⟩ := (mem_E T j).1 hj
    exact (mem_P_iff x j).1 (h (Finset.mem_coe.2 hx)) hjx
  · intro h x hx
    rw [mem_P_iff]
    intro hjx
    exact h ((mem_E T j).2 ⟨x, Finset.mem_coe.1 hx, hjx⟩)

/-- Counting: if all witnesses with `j ∉ E i` and `i ∉ E j` coincide, there are at most
`2q + 1` distinct values. -/
theorem card_image_le_of_cover {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (W : ι → α) (E : ι → Finset ι) (q : ℕ) (hE : ∀ i, (E i).card ≤ q)
    (h : ∀ i j, W i ≠ W j → j ∈ E i ∨ i ∈ E j) :
    (Finset.univ.image W).card ≤ 2 * q + 1 := by
  classical
  obtain ⟨S, -, hS⟩ := Set.exists_subset_bijOn (Set.univ : Set ι) W
  let S' : Finset ι := Finset.univ.filter (· ∈ S)
  have hS' : ∀ i, i ∈ S' ↔ i ∈ S := fun i => by simp [S']
  have hinj : Set.InjOn W (S' : Set ι) := by
    intro i hi j hj hij
    exact hS.injOn ((hS' i).1 hi) ((hS' j).1 hj) hij
  have himg : Finset.univ.image W = S'.image W := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy
      have : W x ∈ W '' S := by
        rw [hS.image_eq]; exact ⟨x, Set.mem_univ _, rfl⟩
      obtain ⟨z, hz, hzy⟩ := this
      exact Finset.mem_image.2 ⟨z, (hS' z).2 hz, hzy⟩
    · intro hy
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  rw [himg, Finset.card_image_of_injOn hinj]
  let R : Finset (ι × ι) := S'.biUnion (fun i => (E i).image (fun j => (i, j)))
  have hR : R.card ≤ S'.card * q := by
    refine Finset.card_biUnion_le.trans ?_
    have := Finset.sum_le_card_nsmul S' (fun i => ((E i).image (fun j => (i, j))).card) q
      (fun i _ => Finset.card_image_le.trans (hE i))
    simpa [smul_eq_mul] using this
  have hoff : S'.offDiag ⊆ R ∪ R.image Prod.swap := by
    rintro ⟨i, j⟩ hij
    rw [Finset.mem_offDiag] at hij
    obtain ⟨hi, hj, hne⟩ := hij
    have hWne : W i ≠ W j := fun e => hne (hinj hi hj e)
    rcases h i j hWne with h1 | h1
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_image.2 ⟨j, h1, rfl⟩⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨(j, i), ?_, rfl⟩)
      exact Finset.mem_biUnion.2 ⟨j, hj, Finset.mem_image.2 ⟨i, h1, rfl⟩⟩
  have hcard := (Finset.card_le_card hoff).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add le_rfl Finset.card_image_le))
  rw [Finset.offDiag_card] at hcard
  generalize S'.card = s at hcard hR ⊢
  have h2 : s * s - s ≤ 2 * (s * q) := by omega
  rcases Nat.eq_zero_or_pos s with h0 | hpos
  · omega
  · have h3 : s * s ≤ s * (2 * q + 1) := by
      have : s * s ≤ 2 * (s * q) + s := by omega
      nlinarith
    exact Nat.le_of_mul_le_mul_left h3 hpos

theorem no_small_assignment (n : ℕ) (T : Set (Dom n) → Finset (Dom n))
    (hT : IsStableWitnessAssignment (markerClass n) T)
    (hcard : ∀ L ∈ markerClass n, (T L).card ≤ r n) : False := by
  classical
  obtain ⟨hT0, hT1, hT2⟩ := hT
  have hPmem : ∀ i : Fin (N n), P i ∈ markerClass n := fun i => Or.inl ⟨i, Or.inl rfl⟩
  have hEcard : ∀ L ∈ markerClass n, (E (T L)).card ≤ q n := fun L hL =>
    (E_card_le _).trans (by
      calc r n * (T L).card ≤ r n * r n := Nat.mul_le_mul_left _ (hcard L hL)
        _ = q n := by unfold q; ring)
  have hdist : ∀ i j : Fin (N n), T (P i) ≠ T (P j) → j ∈ E (T (P i)) ∨ i ∈ E (T (P j)) := by
    intro i j hne
    by_contra hcon
    push_neg at hcon
    apply hne
    apply hT2 (P i) (hPmem i) (P j) (hPmem j)
    · rw [subset_P_iff]; exact hcon.1
    · rw [subset_P_iff]; exact hcon.2
  have himg := card_image_le_of_cover (fun i : Fin (N n) => T (P i)) (fun i => E (T (P i)))
    (q n) (fun i => hEcard _ (hPmem i)) hdist
  -- pigeonhole
  have hex : ∃ Ts ∈ Finset.univ.image (fun i : Fin (N n) => T (P i)),
      q n < (Finset.univ.filter (fun i : Fin (N n) => T (P i) = Ts)).card := by
    by_contra hno
    push_neg at hno
    have := Finset.card_le_mul_card_image (Finset.univ : Finset (Fin (N n))) (q n)
      (f := fun i : Fin (N n) => T (P i)) hno
    simp only [Finset.card_univ, Fintype.card_fin] at this
    have h1 : q n * (Finset.univ.image (fun i : Fin (N n) => T (P i))).card ≤
        q n * (2 * q n + 1) := Nat.mul_le_mul_left _ himg
    have h2 : q n * (2 * q n + 1) < N n := by unfold N; nlinarith
    omega
  obtain ⟨Ts, -, hfib⟩ := hex
  set I : Finset (Fin (N n)) := Finset.univ.filter (fun i => T (P i) = Ts) with hI
  obtain ⟨i0, hi0⟩ : I.Nonempty := Finset.card_pos.1 (by omega)
  have hi0' : T (P i0) = Ts := (Finset.mem_filter.1 hi0).2
  have hTsP : ∀ x ∈ Ts, x ∈ P i0 := fun x hx => hT0 (P i0) (hPmem i0) (by
    rw [hi0']; exact Finset.mem_coe.2 hx)
  have hTscard : Ts.card ≤ r n := hi0' ▸ hcard _ (hPmem i0)
  -- the set `F`
  set Aidx : Finset (Fin (N n)) := Finset.univ.filter (fun j => a j ∈ Ts) with hAidx
  have hAcard : Aidx.card ≤ r n := by
    have : (Aidx.image (fun j => (a j : Dom n))).card = Aidx.card :=
      Finset.card_image_of_injective _ (fun _ _ h => a_inj h)
    rw [← this]
    refine (Finset.card_le_card ?_).trans hTscard
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    exact (Finset.mem_filter.1 hj).2
  obtain ⟨t, hAt, -, htc⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ Aidx) hAcard
    (by simpa using (r_lt_N n).le)
  let F : RSubset n := ⟨t, htc⟩
  have hTsQ : ∀ x ∈ Ts, x ∈ Q F := by
    intro x hx
    rcases dom_cases x with ⟨j, rfl⟩ | ⟨F', rfl⟩ | hU | hV
    · exact (a_mem_Q_iff F j).2 (hAt (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩))
    · exact b_mem_Q F F'
    · exact U_subset_Q F hU
    · exact V_subset_Q F hV
  have hQmem : Q F ∈ markerClass n := Or.inr ⟨F, Or.inl rfl⟩
  obtain ⟨i, hiI, hiE⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := E (T (Q F))) (t := I) (lt_of_le_of_lt (hEcard _ hQmem) (by omega))
  have hi : T (P i) = Ts := (Finset.mem_filter.1 hiI).2
  have hTQ : T (Q F) = Ts := by
    have := hT2 (P i) (hPmem i) (Q F) hQmem
      (by rw [hi]; intro x hx; exact hTsQ x (Finset.mem_coe.1 hx))
      (by rw [subset_P_iff]; exact hiE)
    rw [← this, hi]
  have hTsP' : ∀ x ∈ Ts, x ∈ P i := fun x hx => hT0 (P i) (hPmem i) (by
    rw [hi]; exact Finset.mem_coe.2 hx)
  have hTsQ' : ∀ x ∈ Ts, x ∈ Q F := hTsQ
  -- spreading
  have hspreadV : ∀ x ∈ V n, x ∉ Ts → T (P i \ {x}) = Ts := by
    intro x hx hxT
    have hmem : P i \ {x} ∈ markerClass n := Or.inl ⟨i, Or.inr ⟨x, hx, rfl⟩⟩
    have := hT2 (P i) (hPmem i) _ hmem
      (by
        rw [hi]; intro y hy
        exact ⟨hTsP' y (Finset.mem_coe.1 hy), fun e => hxT (by
          rw [Set.mem_singleton_iff] at e; exact e ▸ Finset.mem_coe.1 hy)⟩)
      ((hT0 _ hmem).trans Set.diff_subset)
    rw [← this, hi]
  have hspreadU : ∀ x ∈ U n, x ∉ Ts → T (Q F \ {x}) = Ts := by
    intro x hx hxT
    have hmem : Q F \ {x} ∈ markerClass n := Or.inr ⟨F, Or.inr ⟨x, hx, rfl⟩⟩
    have := hT2 (Q F) hQmem _ hmem
      (by
        rw [hTQ]; intro y hy
        exact ⟨hTsQ' y (Finset.mem_coe.1 hy), fun e => hxT (by
          rw [Set.mem_singleton_iff] at e; exact e ▸ Finset.mem_coe.1 hy)⟩)
      ((hT0 _ hmem).trans Set.diff_subset)
    rw [← this, hTQ]
  -- the core is finite
  have hfin : ((Set.range (a (n := n)) ∪ Set.range (b (n := n))) ∪ (↑Ts : Set (Dom n))).Finite :=
    ((Set.finite_range _).union (Set.finite_range _)).union Ts.finite_toSet
  refine (hT1 (P i) (hPmem i)) (hfin.subset ?_)
  intro x hx
  by_contra hnot
  rcases dom_cases x with ⟨j, rfl⟩ | ⟨F', rfl⟩ | hU | hV
  · exact hnot (Or.inl (Or.inl ⟨j, rfl⟩))
  · exact hnot (Or.inl (Or.inr ⟨F', rfl⟩))
  · have hxT : x ∉ Ts := fun h => hnot (Or.inr (Finset.mem_coe.2 h))
    have hmem : Q F \ {x} ∈ {L' | L' ∈ markerClass n ∧ T L' = T (P i)} :=
      ⟨Or.inr ⟨F, Or.inr ⟨x, hU, rfl⟩⟩, by rw [hspreadU x hU hxT, hi]⟩
    exact (hx _ hmem).2 rfl
  · have hxT : x ∉ Ts := fun h => hnot (Or.inr (Finset.mem_coe.2 h))
    have hmem : P i \ {x} ∈ {L' | L' ∈ markerClass n ∧ T L' = T (P i)} :=
      ⟨Or.inl ⟨i, Or.inr ⟨x, hV, rfl⟩⟩, by rw [hspreadV x hV hxT, hi]⟩
    exact (hx _ hmem).2 rfl

/-- The counting lower bound `SNC⁺ ≥ n`. -/
theorem markerClass_le_sncPlus (n : ℕ) (hn : 1 ≤ n) : (n : ℕ∞) ≤ SNCPlus (markerClass n) := by
  by_contra hlt
  rw [not_le] at hlt
  have hn' : (n : ℕ∞) = ((n - 1 : ℕ) : ℕ∞) + 1 := by
    exact_mod_cast (by omega : n = n - 1 + 1)
  rw [hn'] at hlt
  have hle : SNCPlus (markerClass n) ≤ ((n - 1 : ℕ) : ℕ∞) :=
    (ENat.lt_add_one_iff (ENat.coe_ne_top _)).1 hlt
  obtain ⟨T, hT, hc⟩ := (SNCPlus_le_iff (markerClass n) (n - 1)).1 hle
  exact no_small_assignment n T hT hc

theorem markerGenerator_sgtdWith (n : ℕ) :
    SGTDWith (markerClass n) (markerGenerator n) = 1 := by
  apply le_antisymm
  · have := (SGTDWith_le_iff (markerClass n) (markerGenerator n) 1).2 (fun K hK => by
      obtain ⟨t, ht⟩ := markerGenerator_teachingSet n K hK
      exact ⟨{t}, ht, by simp⟩)
    simpa using this
  · rw [ENat.one_le_iff_ne_zero]
    intro h0
    have hsub : markerGenerator n [] ⊆ Generic.subclassCore (markerClass n) := by
      intro x hx K hK
      obtain ⟨T, hT, hc⟩ := (SGTDWith_le_iff (markerClass n) (markerGenerator n) 0).1
        (by simp [h0]) K hK
      have hT0 : T = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hc)
      subst hT0
      have := (hT.2 [] [] (by simp) (by simp) (by simp)).2
      exact this (by simpa using hx)
    exact ((markerGenerator n).infinite_toFun []) ((markerClass_core_finite n).subset hsub)

theorem markerClass_sgtd (n : ℕ) : SGTD (markerClass n) = 1 := by
  haveI : Infinite (Dom n) := Sum.infinite_of_right
  apply le_antisymm
  · have := (SGTD_le_iff (markerClass n) 1).2
      ⟨markerGenerator n, (markerGenerator_sgtdWith n).le.trans (by simp)⟩
    simpa using this
  · exact (one_le_gtd_of_core_finite (markerClass_core_finite n)).trans (gtd_le_sgtd _)

end MarkerConstruction

end GenLimit.StableCertifiableGeneration
