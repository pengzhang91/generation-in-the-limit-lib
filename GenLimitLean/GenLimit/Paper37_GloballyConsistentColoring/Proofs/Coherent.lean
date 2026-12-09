import GenLimit.Paper37_GloballyConsistentColoring.Definitions
import Mathlib.Data.Nat.Pairing

/-!
# Paper 37 proofs: Lemmas 5.1 and 5.2 (coherent sets)

Both lemmas are proved by one uniform argument; the induction on `t` in the
paper is never used. We try to extend a chain of finite sets forever by the
extension steps (4), resp. (7).

* If the search fails at some stage (`Stuck`), the current finite set is
  `(t − 1)`-coherent (`isCoherent_of_stuck`, shared by both lemmas). This is
  alternative (2).
* If it never fails, the unions of the chain give alternative (1).

For `t = 1` the first case cannot happen, because no set is `0`-coherent; the
argument needs no separate base case.
-/

namespace GenLimit.GloballyConsistentColoring

variable {P : Type}

/-! ## Shared definitions and facts -/

/-- Every member of `H` outside `G` lies above all of `G`. -/
def AboveOutside (G H : Finset ℕ) : Prop := ∀ x ∈ H, x ∉ G → ∀ g ∈ G, g < x

/-- The extension search of (4) and (7) fails at `(E, H)`: every finite `S`
above `H` with largest element `u` has `f(E ∪ {u}) ≠ f(H ∪ S)`. -/
def Stuck (f : Finset ℕ → P) (E H : Finset ℕ) : Prop :=
  ∀ (S : Finset ℕ) (u : ℕ), (∀ s ∈ S, ∀ h ∈ H, h < s) → u ∈ S → (∀ s ∈ S, s ≤ u) →
    f (insert u E) ≠ f (H ∪ S)

/-- `L_{≤x}` of a finite set. -/
theorem prefixSet_coe (E : Finset ℕ) (x : ℕ) : prefixSet ↑E x = E.filter (· ≤ x) := by
  classical
  ext y
  simp only [prefixSet, Finset.mem_filter, Finset.mem_range, Finset.mem_coe]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, h1⟩

/-- The end of the proofs of Lemmas 5.1 and 5.2: if the extension search is
stuck at `(E, H)` with `G ⊆ E ⊆ H`, then `H` is `(t − 1)`-coherent. -/
theorem isCoherent_of_stuck {f : Finset ℕ → P} {G E H : Finset ℕ} {t : ℕ}
    (hG : IsCoherent f G t) (hGE : G ⊆ E) (hEH : E ⊆ H) (hH : AboveOutside G H)
    (hst : Stuck f E H) : IsCoherent f H (t - 1) := by
  classical
  intro u hu
  have huG : ∀ g ∈ G, g < u := fun g hg => hu g (hEH (hGE hg))
  obtain ⟨Pu, hcard, hPu⟩ := hG u huG
  -- `E ∪ {u} = G ∪ T₂` with `T₂ = (E ∖ G) ∪ {u}` above `G` and `max T₂ = u`
  have e1 : G ∪ insert u (E \ G) = insert u E := by
    ext z
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff]
    constructor
    · rintro (hz | rfl | ⟨hz, -⟩)
      · exact Or.inr (hGE hz)
      · exact Or.inl rfl
      · exact Or.inr hz
    · rintro (rfl | hz)
      · exact Or.inr (Or.inl rfl)
      · by_cases hzG : z ∈ G
        · exact Or.inl hzG
        · exact Or.inr (Or.inr ⟨hz, hzG⟩)
  have hc : f (insert u E) ∈ Pu := by
    have h := hPu (insert u (E \ G)) (fun s hs g hg => ?_) (Finset.mem_insert_self _ _)
      (fun s hs => ?_)
    · rwa [e1] at h
    · rcases Finset.mem_insert.1 hs with rfl | hs
      · exact huG g hg
      · exact hH s (hEH (Finset.mem_sdiff.1 hs).1) (Finset.mem_sdiff.1 hs).2 g hg
    · rcases Finset.mem_insert.1 hs with rfl | hs
      · exact le_rfl
      · exact (hu s (hEH (Finset.mem_sdiff.1 hs).1)).le
  refine ⟨Pu.erase (f (insert u E)), ?_, fun S hSH huS hSu => ?_⟩
  · rw [Finset.card_erase_of_mem hc]
    omega
  · refine Finset.mem_erase.2 ⟨(hst S u hSH huS hSu).symm, ?_⟩
    -- `H ∪ S = G ∪ T₁` with `T₁ = (H ∖ G) ∪ S` above `G` and `max T₁ = u`
    have e2 : G ∪ ((H \ G) ∪ S) = H ∪ S := by
      ext z
      simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro (hz | ⟨hz, -⟩ | hz)
        · exact Or.inl (hEH (hGE hz))
        · exact Or.inl hz
        · exact Or.inr hz
      · rintro (hz | hz)
        · by_cases hzG : z ∈ G
          · exact Or.inl hzG
          · exact Or.inr (Or.inl ⟨hz, hzG⟩)
        · exact Or.inr (Or.inr hz)
    have h := hPu ((H \ G) ∪ S) (fun s hs g hg => ?_) (Finset.mem_union_right _ huS)
      (fun s hs => ?_)
    · rwa [e2] at h
    · rcases Finset.mem_union.1 hs with hs | hs
      · exact hH s (Finset.mem_sdiff.1 hs).1 (Finset.mem_sdiff.1 hs).2 g hg
      · exact hSH s hs g (hEH (hGE hg))
    · rcases Finset.mem_union.1 hs with hs | hs
      · exact (hu s (Finset.mem_sdiff.1 hs).1).le
      · exact hSu s hs

/-- Prefixes of the union of a chain of finite sets in which every step adds
only elements above everything present so far. -/
theorem prefixSet_iUnion_eq (E : ℕ → Finset ℕ) (hmono : ∀ n, E n ⊆ E (n + 1))
    (habove : ∀ n, ∀ y ∈ E (n + 1), y ∉ E n → ∀ z ∈ E n, z < y) {n x : ℕ} (hx : x ∈ E n) :
    prefixSet (⋃ k, (↑(E k) : Set ℕ)) x = prefixSet ↑(E n) x := by
  classical
  have hmono' : Monotone E := monotone_nat_of_le_succ hmono
  have key : ∀ k, ∀ y ∈ E k, y ≤ x → y ∈ E n := by
    intro k
    induction k with
    | zero => exact fun y hy _ => hmono' (Nat.zero_le n) hy
    | succ k ih =>
      intro y hy hyx
      by_cases hk : k + 1 ≤ n
      · exact hmono' hk hy
      · by_cases hyk : y ∈ E k
        · exact ih y hyk hyx
        · have := habove k y hy hyk x (hmono' (by omega) hx)
          omega
  ext y
  simp only [prefixSet, Finset.mem_filter, Finset.mem_range, Set.mem_iUnion, Finset.mem_coe]
  constructor
  · rintro ⟨hy, k, hk⟩
    exact ⟨hy, key k y hk (by omega)⟩
  · rintro ⟨hy, hyn⟩
    exact ⟨hy, n, hyn⟩

/-! ## Lemma 5.1 -/

/-- The invariant of the chain `(E_i, F_i)` in the proof of Lemma 5.1; `m₀`
plays the role of `g + 1`. -/
def Inv51 (f : Finset ℕ → P) (G : Finset ℕ) (m₀ : ℕ) (E F : Finset ℕ) : Prop :=
  G ⊆ E ∧ E ⊆ F ∧ m₀ ∈ F ∧ m₀ ∉ E ∧ AboveOutside G F ∧
    ∀ x ∈ E, f (prefixSet ↑E x) = f (prefixSet ↑F x)

/-- One extension step (4): `(E, F) ↦ (E ∪ {u}, F ∪ S)` with `S` above `F` and
`u = max S`. -/
def Step51 (f : Finset ℕ → P) (E F E' F' : Finset ℕ) : Prop :=
  ∃ (S : Finset ℕ) (u : ℕ), (∀ s ∈ S, ∀ h ∈ F, h < s) ∧ u ∈ S ∧ (∀ s ∈ S, s ≤ u) ∧
    f (insert u E) = f (F ∪ S) ∧ E' = insert u E ∧ F' = F ∪ S

/-- `(E₀, F₀) = (G, G ∪ {m₀})` satisfies the invariant. -/
theorem inv51_init {f : Finset ℕ → P} {G : Finset ℕ} {m₀ : ℕ} (hm₀ : ∀ g ∈ G, g < m₀) :
    Inv51 f G m₀ G (insert m₀ G) := by
  classical
  refine ⟨subset_rfl, Finset.subset_insert _ _, Finset.mem_insert_self _ _,
    fun h => lt_irrefl _ (hm₀ _ h), fun x hx hxG g hg => ?_, fun x hx => ?_⟩
  · rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hm₀ g hg
    · exact absurd hx hxG
  · have hx' : ¬ m₀ ≤ x := by
      have := hm₀ x hx
      omega
    rw [prefixSet_coe, prefixSet_coe, Finset.filter_insert, if_neg hx']

/-- An extension step preserves the invariant. -/
theorem inv51_step {f : Finset ℕ → P} {G : Finset ℕ} {m₀ : ℕ} {E F E' F' : Finset ℕ}
    (h : Inv51 f G m₀ E F) (hst : Step51 f E F E' F') : Inv51 f G m₀ E' F' := by
  classical
  obtain ⟨hGE, hEF, hm₀F, hm₀E, hab, hpre⟩ := h
  obtain ⟨S, u, hSF, huS, hSu, heq, rfl, rfl⟩ := hst
  have hFu : ∀ z ∈ F, z < u := fun z hz => hSF u huS z hz
  refine ⟨hGE.trans (Finset.subset_insert _ _), fun z hz => ?_, Finset.mem_union_left _ hm₀F,
    fun hm => ?_, fun z hz hzG g hg => ?_, fun x hx => ?_⟩
  · rcases Finset.mem_insert.1 hz with rfl | hz
    · exact Finset.mem_union_right _ huS
    · exact Finset.mem_union_left _ (hEF hz)
  · rcases Finset.mem_insert.1 hm with h | h
    · exact lt_irrefl _ (h ▸ hFu _ hm₀F)
    · exact hm₀E h
  · rcases Finset.mem_union.1 hz with hz | hz
    · exact hab z hz hzG g hg
    · exact hSF z hz g (hEF (hGE hg))
  · rw [prefixSet_coe, prefixSet_coe]
    rcases Finset.mem_insert.1 hx with rfl | hx
    · rw [Finset.filter_true_of_mem fun z hz => ?_, Finset.filter_true_of_mem fun z hz => ?_]
      · exact heq
      · rcases Finset.mem_union.1 hz with hz | hz
        · exact (hFu z hz).le
        · exact hSu z hz
      · rcases Finset.mem_insert.1 hz with rfl | hz
        · exact le_rfl
        · exact (hFu z (hEF hz)).le
    · have hxu : ¬ u ≤ x := by
        have := hFu x (hEF hx)
        omega
      have hS' : S.filter (· ≤ x) = ∅ := Finset.filter_false_of_mem fun z hz => by
        have := hSF z hz x (hEF hx)
        omega
      rw [Finset.filter_insert, if_neg hxu, Finset.filter_union, hS', Finset.union_empty,
        ← prefixSet_coe, ← prefixSet_coe]
      exact hpre x hx

/-- If the search never gets stuck, there is an infinite chain. -/
theorem chain51 {f : Finset ℕ → P} {G : Finset ℕ} {m₀ : ℕ} (hm₀ : ∀ g ∈ G, g < m₀)
    (hext : ∀ E F, Inv51 f G m₀ E F → ¬ Stuck f E F) :
    ∃ E F : ℕ → Finset ℕ, ∀ n, Inv51 f G m₀ (E n) (F n) ∧
      Step51 f (E n) (F n) (E (n + 1)) (F (n + 1)) := by
  classical
  have hnext : ∀ p : {p : Finset ℕ × Finset ℕ // Inv51 f G m₀ p.1 p.2},
      ∃ q : {p : Finset ℕ × Finset ℕ // Inv51 f G m₀ p.1 p.2},
        Step51 f p.1.1 p.1.2 q.1.1 q.1.2 := by
    rintro ⟨⟨E, F⟩, hEF⟩
    have hns := hext E F hEF
    unfold Stuck at hns
    push_neg at hns
    obtain ⟨S, u, hS, hu, hmax, heq⟩ := hns
    have hst : Step51 f E F (insert u E) (F ∪ S) := ⟨S, u, hS, hu, hmax, heq, rfl, rfl⟩
    exact ⟨⟨(insert u E, F ∪ S), inv51_step hEF hst⟩, hst⟩
  choose next hnext using hnext
  let seq : ℕ → {p : Finset ℕ × Finset ℕ // Inv51 f G m₀ p.1 p.2} := fun n =>
    Nat.rec ⟨(G, insert m₀ G), inv51_init hm₀⟩ (fun _ p => next p) n
  exact ⟨fun n => (seq n).1.1, fun n => (seq n).1.2, fun n => ⟨(seq n).2, hnext (seq n)⟩⟩

/-- An infinite chain gives alternative (1) of Lemma 5.1: `A = ⋃ E_i ⊊ B = ⋃ F_i`. -/
theorem lemma_5_1_of_chain {f : Finset ℕ → P} {G : Finset ℕ} {m₀ : ℕ} (E F : ℕ → Finset ℕ)
    (h : ∀ n, Inv51 f G m₀ (E n) (F n) ∧ Step51 f (E n) (F n) (E (n + 1)) (F (n + 1))) :
    ∃ A B : Set ℕ, A.Infinite ∧ B.Infinite ∧ A ⊂ B ∧
      ∀ x ∈ A, f (prefixSet A x) = f (prefixSet B x) := by
  classical
  have hInv := fun n => (h n).1
  have hStep := fun n => (h n).2
  have hEmono : ∀ n, E n ⊆ E (n + 1) := fun n => by
    obtain ⟨S, u, -, -, -, -, hE, -⟩ := hStep n
    rw [hE]
    exact Finset.subset_insert _ _
  have hFmono : ∀ n, F n ⊆ F (n + 1) := fun n => by
    obtain ⟨S, u, -, -, -, -, -, hF⟩ := hStep n
    rw [hF]
    exact Finset.subset_union_left
  have hEabove : ∀ n, ∀ y ∈ E (n + 1), y ∉ E n → ∀ z ∈ E n, z < y := by
    intro n y hy hyn z hz
    obtain ⟨S, u, hSF, huS, -, -, hE, -⟩ := hStep n
    rw [hE] at hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact hSF y huS z ((hInv n).2.1 hz)
    · exact absurd hy hyn
  have hFabove : ∀ n, ∀ y ∈ F (n + 1), y ∉ F n → ∀ z ∈ F n, z < y := by
    intro n y hy hyn z hz
    obtain ⟨S, u, hSF, -, -, -, -, hF⟩ := hStep n
    rw [hF] at hy
    rcases Finset.mem_union.1 hy with hy | hy
    · exact absurd hy hyn
    · exact hSF y hy z hz
  have hEgrow : ∀ n, (E n).card < (E (n + 1)).card := by
    intro n
    obtain ⟨S, u, hSF, huS, -, -, hE, -⟩ := hStep n
    rw [hE, Finset.card_insert_of_notMem]
    · omega
    · intro hu
      exact lt_irrefl u (hSF u huS u ((hInv n).2.1 hu))
  have hcard : ∀ n, n ≤ (E n).card := fun n => by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hEgrow n))
  have hAinf : (⋃ n, (↑(E n) : Set ℕ)).Infinite := by
    intro hfin
    have hsub : ∀ n, E n ⊆ hfin.toFinset := fun n z hz =>
      hfin.mem_toFinset.2 (Set.mem_iUnion.2 ⟨n, hz⟩)
    have := (hcard (hfin.toFinset.card + 1)).trans (Finset.card_le_card (hsub _))
    omega
  have hAB : (⋃ n, (↑(E n) : Set ℕ)) ⊆ ⋃ n, (↑(F n) : Set ℕ) :=
    Set.iUnion_mono fun n => Finset.coe_subset.2 (hInv n).2.1
  refine ⟨_, _, hAinf, hAinf.mono hAB, ⟨hAB, fun hBA => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (hBA (Set.mem_iUnion.2 ⟨0, (hInv 0).2.2.1⟩))
    exact (hInv n).2.2.2.1 hn
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hx
    rw [prefixSet_iUnion_eq E hEmono hEabove hn,
      prefixSet_iUnion_eq F hFmono hFabove ((hInv n).2.1 hn)]
    exact (hInv n).2.2.2.2.2 x hn

/-- Lemma 5.1 (p. 14). -/
theorem lemma_5_1' (f : Finset ℕ → P) (G : Finset ℕ) (t : ℕ) (hG : IsCoherent f G t) :
    (∃ A B : Set ℕ, A.Infinite ∧ B.Infinite ∧ A ⊂ B ∧
        ∀ x ∈ A, f (prefixSet A x) = f (prefixSet B x)) ∨
      ∃ G' : Finset ℕ, G ⊆ G' ∧ IsCoherent f G' (t - 1) := by
  classical
  have hm₀ : ∀ g ∈ G, g < G.sup id + 1 := fun g hg =>
    Nat.lt_succ_of_le (Finset.le_sup (f := id) hg)
  by_cases hstuck : ∃ E F, Inv51 f G (G.sup id + 1) E F ∧ Stuck f E F
  · obtain ⟨E, F, ⟨hGE, hEF, -, -, hab, -⟩, hst⟩ := hstuck
    exact Or.inr ⟨F, hGE.trans hEF, isCoherent_of_stuck hG hGE hEF hab hst⟩
  · push_neg at hstuck
    obtain ⟨E, F, h⟩ := chain51 hm₀ hstuck
    exact Or.inl (lemma_5_1_of_chain E F h)

/-! ## Lemma 5.2 -/

/-- `d(s)`: the index of the set `A_i` in focus at step `s`. Every `i` is in
focus at the infinitely many steps `s = ⟨i, k⟩`. -/
def focus (s : ℕ) : ℕ := (Nat.unpair s).1

theorem focus_le (s : ℕ) : focus s ≤ s := Nat.unpair_left_le s

theorem focus_pair (i k : ℕ) : focus (Nat.pair i k) = i := by
  simp [focus, Nat.unpair_pair]

/-- Invariant (6) at step `s`, with `A_s[s] = H_s` and `G ⊆ A_i[s] ⊆ H_s`. -/
def Inv52 (f : Finset ℕ → P) (G : Finset ℕ) (s : ℕ) (H : Finset ℕ) (A : ℕ → Finset ℕ) :
    Prop :=
  G ⊆ H ∧ AboveOutside G H ∧ A s = H ∧
    ∀ i ≤ s, G ⊆ A i ∧ A i ⊆ H ∧ ∀ x ∈ A i, f (prefixSet ↑(A i) x) = f (prefixSet ↑H x)

/-- The new family after step `s`: `A_{s+1}[s+1] = H'`, `u` is appended to the
set in focus, the others are unchanged. -/
def step52A (s : ℕ) (A : ℕ → Finset ℕ) (u : ℕ) (H' : Finset ℕ) : ℕ → Finset ℕ :=
  fun i => if i = s + 1 then H' else if i = focus s then insert u (A i) else A i

/-- One extension step (7) at stage `s`. -/
def Step52 (f : Finset ℕ → P) (s : ℕ) (H : Finset ℕ) (A : ℕ → Finset ℕ) (u : ℕ)
    (H' : Finset ℕ) (A' : ℕ → Finset ℕ) : Prop :=
  ∃ S : Finset ℕ, (∀ y ∈ S, ∀ h ∈ H, h < y) ∧ u ∈ S ∧ (∀ y ∈ S, y ≤ u) ∧
    f (insert u (A (focus s))) = f (H ∪ S) ∧ H' = H ∪ S ∧ A' = step52A s A u H'

theorem inv52_init {f : Finset ℕ → P} {G : Finset ℕ} : Inv52 f G 0 G (fun _ => G) :=
  ⟨subset_rfl, fun _ hx hxG => absurd hx hxG, rfl,
    fun _ _ => ⟨subset_rfl, subset_rfl, fun _ _ => rfl⟩⟩

theorem inv52_step {f : Finset ℕ → P} {G : Finset ℕ} {s : ℕ} {H H' : Finset ℕ}
    {A A' : ℕ → Finset ℕ} {u : ℕ} (h : Inv52 f G s H A) (hst : Step52 f s H A u H' A') :
    Inv52 f G (s + 1) H' A' := by
  classical
  obtain ⟨hGH, hab, -, hA⟩ := h
  obtain ⟨S, hSH, huS, hSu, heq, rfl, rfl⟩ := hst
  have hHu : ∀ z ∈ H, z < u := fun z hz => hSH u huS z hz
  have hS' : ∀ x ∈ H, S.filter (· ≤ x) = ∅ := fun x hx => Finset.filter_false_of_mem fun z hz => by
    have := hSH z hz x hx
    omega
  refine ⟨hGH.trans Finset.subset_union_left, fun z hz hzG g hg => ?_, by simp [step52A],
    fun i hi => ?_⟩
  · rcases Finset.mem_union.1 hz with hz | hz
    · exact hab z hz hzG g hg
    · exact hSH z hz g (hGH hg)
  · by_cases his : i = s + 1
    · subst his
      have hA' : step52A s A u (H ∪ S) (s + 1) = H ∪ S := if_pos rfl
      rw [hA']
      exact ⟨hGH.trans Finset.subset_union_left, subset_rfl, fun _ _ => rfl⟩
    · have hi' : i ≤ s := by omega
      obtain ⟨hGA, hAH, hpre⟩ := hA i hi'
      by_cases hif : i = focus s
      · subst hif
        simp only [step52A, if_neg his, if_true]
        refine ⟨hGA.trans (Finset.subset_insert _ _), fun z hz => ?_, fun x hx => ?_⟩
        · rcases Finset.mem_insert.1 hz with rfl | hz
          · exact Finset.mem_union_right _ huS
          · exact Finset.mem_union_left _ (hAH hz)
        · rw [prefixSet_coe, prefixSet_coe]
          rcases Finset.mem_insert.1 hx with rfl | hx
          · rw [Finset.filter_true_of_mem fun z hz => ?_, Finset.filter_true_of_mem fun z hz => ?_]
            · exact heq
            · rcases Finset.mem_union.1 hz with hz | hz
              · exact (hHu z hz).le
              · exact hSu z hz
            · rcases Finset.mem_insert.1 hz with rfl | hz
              · exact le_rfl
              · exact (hHu z (hAH hz)).le
          · have hxu : ¬ u ≤ x := by
              have := hHu x (hAH hx)
              omega
            rw [Finset.filter_insert, if_neg hxu, Finset.filter_union, hS' x (hAH hx),
              Finset.union_empty, ← prefixSet_coe, ← prefixSet_coe]
            exact hpre x hx
      · simp only [step52A, if_neg his, if_neg hif]
        refine ⟨hGA, hAH.trans Finset.subset_union_left, fun x hx => ?_⟩
        rw [prefixSet_coe, prefixSet_coe, Finset.filter_union, hS' x (hAH hx), Finset.union_empty,
          ← prefixSet_coe, ← prefixSet_coe]
        exact hpre x hx

/-- If the search never gets stuck, there is an infinite construction. -/
theorem chain52 {f : Finset ℕ → P} {G : Finset ℕ}
    (hext : ∀ s H A, Inv52 f G s H A → ¬ Stuck f (A (focus s)) H) :
    ∃ (H : ℕ → Finset ℕ) (A : ℕ → ℕ → Finset ℕ) (u : ℕ → ℕ), ∀ s,
      Inv52 f G s (H s) (A s) ∧ Step52 f s (H s) (A s) (u s) (H (s + 1)) (A (s + 1)) := by
  classical
  have hnext : ∀ s (p : {p : Finset ℕ × (ℕ → Finset ℕ) // Inv52 f G s p.1 p.2}),
      ∃ (u : ℕ) (q : {q : Finset ℕ × (ℕ → Finset ℕ) // Inv52 f G (s + 1) q.1 q.2}),
        Step52 f s p.1.1 p.1.2 u q.1.1 q.1.2 := by
    rintro s ⟨⟨H, A⟩, hInv⟩
    have hns := hext s H A hInv
    unfold Stuck at hns
    push_neg at hns
    obtain ⟨S, u, hS, hu, hmax, heq⟩ := hns
    have hst : Step52 f s H A u (H ∪ S) (step52A s A u (H ∪ S)) :=
      ⟨S, hS, hu, hmax, heq, rfl, rfl⟩
    exact ⟨u, ⟨(H ∪ S, step52A s A u (H ∪ S)), inv52_step hInv hst⟩, hst⟩
  choose uu next hnext using hnext
  let seq : (s : ℕ) → {p : Finset ℕ × (ℕ → Finset ℕ) // Inv52 f G s p.1 p.2} := fun s =>
    Nat.rec (motive := fun s => {p : Finset ℕ × (ℕ → Finset ℕ) // Inv52 f G s p.1 p.2})
      ⟨(G, fun _ => G), inv52_init⟩ (fun s p => next s p) s
  exact ⟨fun s => (seq s).1.1, fun s => (seq s).1.2, fun s => uu s (seq s),
    fun s => ⟨(seq s).2, hnext s (seq s)⟩⟩

/-- An infinite construction gives alternative (1) of Lemma 5.2, with
`B = ⋃ H_s` and `A_i = ⋃_{s ≥ i} A_i[s]`. -/
theorem lemma_5_2_of_chain {f : Finset ℕ → P} {G : Finset ℕ} (H : ℕ → Finset ℕ)
    (A : ℕ → ℕ → Finset ℕ) (u : ℕ → ℕ)
    (h : ∀ s, Inv52 f G s (H s) (A s) ∧ Step52 f s (H s) (A s) (u s) (H (s + 1)) (A (s + 1))) :
    ∃ B : Set ℕ, ∃ A : ℕ → Set ℕ, B.Infinite ∧ (∀ i, (A i).Infinite) ∧
      ∀ T : Finset ℕ, T.Nonempty → (↑T : Set ℕ) ⊆ B →
        ∃ i, (↑T : Set ℕ) ⊆ A i ∧ A i ⊂ B ∧
          ∀ x ∈ A i, f (prefixSet (A i) x) = f (prefixSet B x) := by
  classical
  have hInv := fun s => (h s).1
  have hStep := fun s => (h s).2
  have hHmono : ∀ s, H s ⊆ H (s + 1) := fun s => by
    obtain ⟨S, -, -, -, -, hH, -⟩ := hStep s
    rw [hH]
    exact Finset.subset_union_left
  have hHmono' : Monotone H := monotone_nat_of_le_succ hHmono
  have hHabove : ∀ s, ∀ y ∈ H (s + 1), y ∉ H s → ∀ z ∈ H s, z < y := by
    intro s y hy hyn z hz
    obtain ⟨S, hS, -, -, -, hH, -⟩ := hStep s
    rw [hH] at hy
    rcases Finset.mem_union.1 hy with hy | hy
    · exact absurd hy hyn
    · exact hS y hy z hz
  have huH : ∀ s, u s ∈ H (s + 1) ∧ ∀ z ∈ H s, z < u s := fun s => by
    obtain ⟨S, hS, hu, -, -, hH, -⟩ := hStep s
    exact ⟨hH ▸ Finset.mem_union_right _ hu, fun z hz => hS _ hu z hz⟩
  have hAstep : ∀ i t, i ≤ t →
      A (t + 1) i = if i = focus t then insert (u t) (A t i) else A t i := by
    intro i t hit
    obtain ⟨S, -, -, -, -, -, hA⟩ := hStep t
    rw [hA]
    simp only [step52A, if_neg (show i ≠ t + 1 by omega)]
  have hAsubH : ∀ i t, i ≤ t → A t i ⊆ H t := fun i t hit => ((hInv t).2.2.2 i hit).2.1
  have hAmono : ∀ i k, A (i + k) i ⊆ A (i + (k + 1)) i := by
    intro i k
    rw [show i + (k + 1) = (i + k) + 1 by omega, hAstep i (i + k) (by omega)]
    split_ifs
    · exact Finset.subset_insert _ _
    · exact subset_rfl
  have hAabove : ∀ i k, ∀ y ∈ A (i + (k + 1)) i, y ∉ A (i + k) i → ∀ z ∈ A (i + k) i, z < y := by
    intro i k y hy hyn z hz
    rw [show i + (k + 1) = (i + k) + 1 by omega, hAstep i (i + k) (by omega)] at hy
    split_ifs at hy
    · rcases Finset.mem_insert.1 hy with rfl | hy
      · exact (huH (i + k)).2 z (hAsubH i (i + k) (by omega) hz)
      · exact absurd hy hyn
    · exact absurd hy hyn
  have hu_mono : StrictMono u :=
    strictMono_nat_of_lt_succ fun s => (huH (s + 1)).2 (u s) (huH s).1
  let Ai : ℕ → Set ℕ := fun i => ⋃ k, (↑(A (i + k) i) : Set ℕ)
  let B : Set ℕ := ⋃ s, (↑(H s) : Set ℕ)
  have hBinf : B.Infinite := by
    refine (Set.infinite_range_of_injective hu_mono.injective).mono ?_
    rintro _ ⟨s, rfl⟩
    exact Set.mem_iUnion.2 ⟨s + 1, (huH s).1⟩
  have hAiinf : ∀ i, (Ai i).Infinite := fun i => by
    have hinj : Function.Injective fun k => u (Nat.pair i k) :=
      hu_mono.injective.comp fun k₁ k₂ hk => (Nat.pair_eq_pair.1 hk).2
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨k, rfl⟩
    have hle : i ≤ Nat.pair i k := Nat.left_le_pair i k
    refine Set.mem_iUnion.2 ⟨Nat.pair i k + 1 - i, ?_⟩
    rw [show i + (Nat.pair i k + 1 - i) = Nat.pair i k + 1 by omega, hAstep i _ hle,
      if_pos (focus_pair i k).symm]
    exact Finset.mem_insert_self _ _
  have hAiB : ∀ i, Ai i ⊆ B := fun i => Set.iUnion_subset fun k =>
    (Finset.coe_subset.2 (hAsubH i (i + k) (by omega))).trans
      (Set.subset_iUnion (fun s => (↑(H s) : Set ℕ)) (i + k))
  have hnotin : ∀ i, u (Nat.pair (i + 1) i) ∉ Ai i := by
    intro i hmem
    have his : i < Nat.pair (i + 1) i :=
      lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.left_le_pair (i + 1) i)
    have key : ∀ t, i ≤ t → u (Nat.pair (i + 1) i) ∉ A t i := by
      intro t hit
      induction t, hit using Nat.le_induction with
      | base =>
        intro hm
        exact lt_irrefl _ ((huH _).2 _ (hHmono' his.le (hAsubH i i le_rfl hm)))
      | succ t hit ih =>
        intro hm
        rw [hAstep i t hit] at hm
        split_ifs at hm with hf
        · rcases Finset.mem_insert.1 hm with he | hm
          · have hts : Nat.pair (i + 1) i = t := hu_mono.injective he
            rw [← hts, focus_pair] at hf
            omega
          · exact ih hm
        · exact ih hm
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hmem
    exact key (i + k) (by omega) hk
  have hAiss : ∀ i, Ai i ⊂ B := fun i =>
    ⟨hAiB i, fun hBA => hnotin i (hBA (Set.mem_iUnion.2 ⟨_, (huH _).1⟩))⟩
  have hpre : ∀ i, ∀ x ∈ Ai i, f (prefixSet (Ai i) x) = f (prefixSet B x) := by
    intro i x hx
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hx
    rw [prefixSet_iUnion_eq (fun k => A (i + k) i) (hAmono i) (hAabove i) hk,
      prefixSet_iUnion_eq H hHmono hHabove (hAsubH i (i + k) (by omega) hk)]
    exact ((hInv (i + k)).2.2.2 i (by omega)).2.2 x hk
  refine ⟨B, Ai, hBinf, hAiinf, fun T _ hTB => ?_⟩
  have hex : ∀ y ∈ T, ∃ n, y ∈ H n := fun y hy => Set.mem_iUnion.1 (hTB hy)
  choose! n hn using hex
  refine ⟨T.sup n, fun y hy => ?_, hAiss _, hpre _⟩
  refine Set.mem_iUnion.2 ⟨0, ?_⟩
  rw [Nat.add_zero, (hInv _).2.2.1]
  exact hHmono' (Finset.le_sup hy) (hn y hy)

/-- Lemma 5.2 (p. 16). -/
theorem lemma_5_2' (f : Finset ℕ → P) (G : Finset ℕ) (t : ℕ) (hG : IsCoherent f G t) :
    (∃ B : Set ℕ, ∃ A : ℕ → Set ℕ, B.Infinite ∧ (∀ i, (A i).Infinite) ∧
        ∀ T : Finset ℕ, T.Nonempty → (↑T : Set ℕ) ⊆ B →
          ∃ i, (↑T : Set ℕ) ⊆ A i ∧ A i ⊂ B ∧
            ∀ x ∈ A i, f (prefixSet (A i) x) = f (prefixSet B x)) ∨
      ∃ G' : Finset ℕ, G ⊆ G' ∧ IsCoherent f G' (t - 1) := by
  classical
  by_cases hstuck : ∃ s H A, Inv52 f G s H A ∧ Stuck f (A (focus s)) H
  · obtain ⟨s, H, A, ⟨hGH, hab, -, hA⟩, hst⟩ := hstuck
    obtain ⟨hGA, hAH, -⟩ := hA (focus s) (focus_le s)
    exact Or.inr ⟨H, hGH, isCoherent_of_stuck hG hGA hAH hab hst⟩
  · push_neg at hstuck
    obtain ⟨H, A, u, h⟩ := chain52 hstuck
    exact Or.inl (lemma_5_2_of_chain H A u h)

end GenLimit.GloballyConsistentColoring
