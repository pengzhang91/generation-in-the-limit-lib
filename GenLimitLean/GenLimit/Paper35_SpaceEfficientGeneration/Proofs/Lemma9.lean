import GenLimit.Paper35_SpaceEfficientGeneration.Proofs.Automata

/-!
# P35 proofs: Lemma 9

Blueprint ids `L9a`–`L9g`. The proof follows the paper (pp. 21–23) with the
relations `D_i` ("the right languages agree on strings of length at least
`i`") on the disjoint union of the two automata. `D_{i+1}` is determined by
`D_i` one step later, so once two consecutive relations agree the sequence is
constant; the number of classes drops at each strict step, so this happens by
`i = |Q₁| + |Q₂| - 1`.
-/

namespace GenLimit.SpaceEfficientGeneration.Proofs

open GenLimit.SpaceEfficientGeneration
open scoped symmDiff

universe u v

variable {σ : Type u}

/-- L9a. The disjoint-union automaton `M` of the proof (its start state is
irrelevant). -/
def sumDFA {Q₁ Q₂ : Type v} (A : DFA σ Q₁) (B : DFA σ Q₂) : DFA σ (Q₁ ⊕ Q₂) where
  step q a := Sum.elim (fun q => Sum.inl (A.step q a)) (fun q => Sum.inr (B.step q a)) q
  start := Sum.inl A.start
  accept := {q | Sum.elim (fun q => q ∈ A.accept) (fun q => q ∈ B.accept) q}

theorem sumDFA_evalFrom_inl {Q₁ Q₂ : Type v} (A : DFA σ Q₁) (B : DFA σ Q₂) (q : Q₁)
    (x : List σ) : (sumDFA A B).evalFrom (Sum.inl q) x = Sum.inl (A.evalFrom q x) := by
  induction x generalizing q with
  | nil => rfl
  | cons a x ih => exact ih _

theorem sumDFA_evalFrom_inr {Q₁ Q₂ : Type v} (A : DFA σ Q₁) (B : DFA σ Q₂) (q : Q₂)
    (x : List σ) : (sumDFA A B).evalFrom (Sum.inr q) x = Sum.inr (B.evalFrom q x) := by
  induction x generalizing q with
  | nil => rfl
  | cons a x ih => exact ih _

/-- L9b. `D_i`: the right languages of `p` and `q` agree on strings of length
at least `i`. -/
def AgreeFrom {Q : Type v} (M : DFA σ Q) (i : ℕ) (p q : Q) : Prop :=
  ∀ w : List σ, i ≤ w.length → (M.evalFrom p w ∈ M.accept ↔ M.evalFrom q w ∈ M.accept)

theorem agreeFrom_equivalence {Q : Type v} (M : DFA σ Q) (i : ℕ) :
    Equivalence (AgreeFrom M i) := by
  exact ⟨fun _ _ _ => Iff.rfl, fun h w hw => (h w hw).symm,
    fun h1 h2 w hw => (h1 w hw).trans (h2 w hw)⟩

theorem agreeFrom_mono {Q : Type v} (M : DFA σ Q) {i j : ℕ} (hij : i ≤ j) {p q : Q}
    (h : AgreeFrom M i p q) : AgreeFrom M j p q := by
  exact fun w hw => h w (le_trans hij hw)

/-- L9c. Recursion (8): `D_{i+1}(p, q)` iff `D_i` holds after every symbol. -/
theorem agreeFrom_succ_iff {Q : Type v} (M : DFA σ Q) (i : ℕ) (p q : Q) :
    AgreeFrom M (i + 1) p q ↔ ∀ a, AgreeFrom M i (M.step p a) (M.step q a) := by
  constructor
  · intro h a w hw
    exact h (a :: w) (by simp only [List.length_cons]; omega)
  · intro h w hw
    cases w with
    | nil => simp at hw
    | cons a w => exact h a w (by simp only [List.length_cons] at hw; omega)

/-- L9d. Once `D_{i+1} ⊆ D_i`, every later `D_j` is contained in `D_i`. -/
theorem agreeFrom_stable {Q : Type v} (M : DFA σ Q) {i : ℕ}
    (h : ∀ p q, AgreeFrom M (i + 1) p q → AgreeFrom M i p q) :
    ∀ j, i ≤ j → ∀ p q, AgreeFrom M j p q → AgreeFrom M i p q := by
  intro j hij
  induction j, hij using Nat.le_induction with
  | base => intro p q h; exact h
  | succ j hij ih =>
    intro p q hpq
    apply h
    rw [agreeFrom_succ_iff] at hpq ⊢
    exact fun a => ih _ _ (hpq a)

/-- L9e. The relations stabilize by `|Q| - 1` (class counting). -/
theorem agreeFrom_stable_at_card {Q : Type v} [Fintype Q] [Nonempty Q] (M : DFA σ Q) :
    ∀ j p q, AgreeFrom M j p q → AgreeFrom M (Fintype.card Q - 1) p q := by
  classical
  let S : ℕ → Setoid Q := fun i => ⟨AgreeFrom M i, agreeFrom_equivalence M i⟩
  let n : ℕ → ℕ := fun i => Fintype.card (Quotient (S i))
  have hstep : ∀ i, (∀ p q, AgreeFrom M (i + 1) p q → AgreeFrom M i p q) ∨ n (i + 1) < n i := by
    intro i
    by_cases hst : ∀ p q, AgreeFrom M (i + 1) p q → AgreeFrom M i p q
    · exact Or.inl hst
    · right
      push_neg at hst
      obtain ⟨p, q, h1, h2⟩ := hst
      let f : Quotient (S i) → Quotient (S (i + 1)) :=
        Quotient.map id (fun a b h => agreeFrom_mono M (Nat.le_succ i) h)
      have hsurj : Function.Surjective f := by
        intro y
        induction y using Quotient.inductionOn with
        | h a => exact ⟨Quotient.mk _ a, rfl⟩
      have hninj : ¬ Function.Injective f := by
        intro hinj
        have hq : (Quotient.mk (S i) p) = Quotient.mk (S i) q := hinj (Quotient.sound h1)
        exact h2 (Quotient.exact hq)
      exact Fintype.card_lt_of_surjective_not_injective f hsurj hninj
  have hpos : ∀ i, 1 ≤ n i := fun i => by
    obtain ⟨q⟩ := ‹Nonempty Q›
    haveI : Nonempty (Quotient (S i)) := ⟨Quotient.mk _ q⟩
    exact Fintype.card_pos
  have hn0 : n 0 ≤ Fintype.card Q := Fintype.card_quotient_le _
  have hc : 0 < Fintype.card Q := Fintype.card_pos
  have hex : ∃ i, i ≤ Fintype.card Q - 1 ∧ ∀ p q, AgreeFrom M (i + 1) p q → AgreeFrom M i p q := by
    by_contra hne
    push_neg at hne
    have hstrict : ∀ i, i ≤ Fintype.card Q - 1 → n (i + 1) < n i := by
      intro i hi
      rcases hstep i with h | h
      · exfalso
        obtain ⟨p, q, h1, h2⟩ := hne i hi
        exact h2 (h p q h1)
      · exact h
    have hdec : ∀ i, i ≤ Fintype.card Q - 1 → n (i + 1) + (i + 1) ≤ n 0 := by
      intro i
      induction i with
      | zero => intro hi; have := hstrict 0 hi; omega
      | succ i ih =>
        intro hi
        have h1 := ih (by omega)
        have h2 := hstrict (i + 1) hi
        omega
    have h1 := hdec (Fintype.card Q - 1) le_rfl
    have h2 := hpos (Fintype.card Q - 1 + 1)
    omega
  obtain ⟨i, hi, hst⟩ := hex
  intro j p q hpq
  have hj : AgreeFrom M (max i j) p q := agreeFrom_mono M (le_max_right _ _) hpq
  have hi' := agreeFrom_stable M hst (max i j) (le_max_left _ _) p q hj
  exact agreeFrom_mono M hi hi'

/-- L9f. The bound the proof of Lemma 9 gives: `|Q_A| + |Q_B| - 1`. -/
theorem lemma_9_sharp {Q₁ Q₂ : Type v} [Fintype Q₁] [Fintype Q₂] (A : DFA σ Q₁)
    (B : DFA σ Q₂) (hfin : (langOf A ∆ langOf B).Finite) (x : List σ)
    (hx : Fintype.card Q₁ + Fintype.card Q₂ - 1 ≤ x.length) :
    x ∉ langOf A ∆ langOf B := by
  classical
  intro hxmem
  obtain ⟨Bd, hBd⟩ : ∃ Bd : ℕ, ∀ y ∈ langOf A ∆ langOf B, y.length < Bd :=
    ⟨hfin.toFinset.sup List.length + 1, fun y hy =>
      Nat.lt_succ_of_le (Finset.le_sup (f := List.length) (hfin.mem_toFinset.mpr hy))⟩
  have hmemA : ∀ y, y ∈ langOf A ↔ A.evalFrom A.start y ∈ A.accept := fun y => Iff.rfl
  have hmemB : ∀ y, y ∈ langOf B ↔ B.evalFrom B.start y ∈ B.accept := fun y => Iff.rfl
  have hacc : ∀ y, ((sumDFA A B).evalFrom (Sum.inl A.start) y ∈ (sumDFA A B).accept ↔
      (sumDFA A B).evalFrom (Sum.inr B.start) y ∈ (sumDFA A B).accept) ↔
      (y ∈ langOf A ↔ y ∈ langOf B) := by
    intro y
    rw [sumDFA_evalFrom_inl, sumDFA_evalFrom_inr, hmemA, hmemB]
    rfl
  have hagree : AgreeFrom (sumDFA A B) Bd (Sum.inl A.start) (Sum.inr B.start) := by
    intro w hw
    rw [hacc]
    by_contra hne
    have hw' : w ∈ langOf A ∆ langOf B := by
      rw [Set.mem_symmDiff]
      tauto
    have := hBd w hw'
    omega
  haveI : Nonempty (Q₁ ⊕ Q₂) := ⟨Sum.inl A.start⟩
  have h2 := agreeFrom_stable_at_card (sumDFA A B) _ _ _ hagree
  rw [Fintype.card_sum] at h2
  have h3 := (hacc x).mp (h2 x hx)
  rw [Set.mem_symmDiff] at hxmem
  tauto

/-- L9g. Lemma 9 (pp. 10, 21). -/
theorem lemma_9 {Q₁ Q₂ : Type v} [Fintype Q₁] [Fintype Q₂] (A : DFA σ Q₁) (B : DFA σ Q₂)
    {s : ℕ} (hA : Fintype.card Q₁ ≤ s) (hB : Fintype.card Q₂ ≤ s)
    (hfin : (langOf A ∆ langOf B).Finite) (x : List σ) (hx : 2 * s - 1 ≤ x.length) :
    x ∉ langOf A ∆ langOf B := by
  exact lemma_9_sharp A B hfin x (by omega)

end GenLimit.SpaceEfficientGeneration.Proofs
