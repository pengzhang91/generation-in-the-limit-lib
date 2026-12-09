import GenLimit.Paper46_PACLearningToSample.Proofs.Samples

/-!
# P46 proofs: Theorem 6.12 for the count-first Algorithm 2 (blueprint DN1–DN11)

Union bound: Lemma 6.13 at `(ε/(n+1), δ/4)` for the positives, and per round
`δ/(4n)` each for counting, Claim 3.3 (`β = 8γ`, `η = δ/(8nN⁻)`) and Lemma 6.14
(`c = ½`). The rounds are handled by induction on the number of rounds left
(`alg2Rounds_bad_le`), with the invariant `RoundInv`.
-/

namespace GenLimit.PACLearningToSample.Proofs

open GenLimit.DiscreteIID GenLimit.PACLearningToSample
open scoped ENNReal NNReal

noncomputable section

universe u

variable {α : Type u}

/-- DN1. -/
theorem one_le_alg2NMinus {n sizeC : ℕ} (hn : 1 ≤ n) (hC : 1 ≤ sizeC) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1) : 1 ≤ alg2NMinus n sizeC δ := by
  unfold alg2NMinus
  apply Nat.one_le_iff_ne_zero.mpr
  apply Nat.pos_iff_ne_zero.mp
  apply Nat.ceil_pos.mpr
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hC' : (1 : ℝ) ≤ sizeC := by exact_mod_cast hC
  have h1 : 1 < 8 * (n : ℝ) * sizeC / δ := by
    rw [one_lt_div hδ]; nlinarith
  have := Real.log_pos h1
  linarith

/-- DN2. -/
theorem alg2Gamma_pos_le_one {n sizeC : ℕ} (hn : 1 ≤ n) (hC : 1 ≤ sizeC) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1) : 0 < alg2Gamma n sizeC δ ∧ alg2Gamma n sizeC δ ≤ 1 := by
  have hN : (1 : ℝ) ≤ alg2NMinus n sizeC δ := by exact_mod_cast one_le_alg2NMinus hn hC hδ hδ1
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold alg2Gamma
  constructor
  · positivity
  · rw [div_le_one (by positivity)]
    nlinarith

/-- DN3. -/
theorem inv_two_pow_le_mass {n : ℕ} (s : Finset (Word n)) (hs : s.Nonempty) :
    (1 / 2 : ℝ) ^ n ≤ mass s := by
  unfold mass
  have hc : (Fintype.card (Word n) : ℝ) = 2 ^ n := by simp
  rw [hc, div_pow, one_pow]
  have h1 : (1 : ℝ) ≤ s.card := by exact_mod_cast hs.card_pos
  exact div_le_div_of_nonneg_right h1 (by positivity)

/-- DN4. -/
theorem interLang_append_singleton [Fintype α] [DecidableEq α] (hs : List (Concept α))
    (h : Concept α) : interLang (hs ++ [h]) = interLang hs ∩ lang h := by
  ext x
  simp [interLang, lang, or_imp, forall_and]

/-- DN5: breadth of an intersection, by the union bound. -/
theorem breadth_interLang_ge [Fintype α] [Inhabited α] (L : Finset α) (hs : List (Concept α))
    (ε' : ℝ) (h : ∀ c ∈ hs, 1 - ε' ≤ probability (uniformOn L) {x | c x = true}) :
    1 - hs.length * ε' ≤ probability (uniformOn L) ↑(interLang hs) := by
  induction hs with
  | nil =>
    have : (↑(interLang ([] : List (Concept α))) : Set α) = Set.univ := by
      ext x; simp [interLang]
    rw [this, probability_univ]
    simp
  | cons c hs ih =>
    have ih' := ih (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))
    have hc := h c List.mem_cons_self
    have hset : (↑(interLang (c :: hs)) : Set α) = {x | c x = true} ∩ ↑(interLang hs) := by
      ext x; simp [interLang]
    rw [hset]
    have hU := probability_union_le (uniformOn L) {x | c x = true}ᶜ (↑(interLang hs))ᶜ
    rw [← Set.compl_inter, probability_compl, probability_compl, probability_compl] at hU
    simp only [List.length_cons]
    push_cast
    linarith

/-- DN6: an ERM output on data that a concept of `C` labels without error
also labels it without error. -/
theorem erm_consistent (C : Set (Concept α)) (erm : List (α × Bool) → Concept α)
    (herm : IsERMOracle C erm) (f : Concept α) (hf : f ∈ C) (S : List (α × Bool))
    (hS : ∀ e ∈ S, f e.1 = e.2) : erm S ∈ C ∧ ∀ e ∈ S, erm S e.1 = e.2 := by
  have hf0 : empiricalError f S = 0 := by
    unfold empiricalError
    rw [List.countP_eq_zero]
    intro e he
    simp [hS e he]
  obtain ⟨hC, hmin⟩ := herm S
  have h0 : empiricalError (erm S) S = 0 := Nat.le_zero.mp (hf0 ▸ hmin f hf)
  refine ⟨hC, fun e he => ?_⟩
  unfold empiricalError at h0
  rw [List.countP_eq_zero] at h0
  have := h0 e he
  simpa using this

/-- The invariant of the corrected rounds with `r` rounds left. -/
def RoundInv {n : ℕ} (C : Set (Concept (Word n))) (Spos : List (Word n)) (r : ℕ)
    (hs : List (Concept (Word n))) : Prop :=
  hs ≠ [] ∧ hs.length + r = n + 1 ∧ (∀ h ∈ hs, h ∈ C ∧ ∀ x ∈ Spos, h x = true) ∧
    mass (interLang hs) ≤ (1 / 2 : ℝ) ^ (hs.length - 1)

/-- The success event of Theorem 6.12. -/
def Alg2Good {n : ℕ} (f : Concept (Word n)) (ε γ : ℝ) (hs : List (Concept (Word n))) : Prop :=
  hs.length ≤ n + 1 ∧ 1 - ε ≤ probability (uniformOn (lang f)) ↑(interLang hs) ∧
    mass (interLang hs) ≤ mass (lang f) / γ

/-- DN7: one round's negatives are good (Claim 3.3 and Lemma 6.14) except with
probability `δ/(2n)`, when `⋂ hs` is large. -/
theorem round_negatives_bad_le {n : ℕ} (hn : 1 ≤ n) (C : Set (Concept (Word n)))
    (O : DensifierOracles (Word n)) (hgen : IsApproxGeneratorForIntersections C n O.gen)
    (x₀ : Word n) (f : Concept (Word n)) (hf : f ∈ C) (hne : (lang f).Nonempty) (δ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hs : List (Concept (Word n))) (hsne : hs ≠ [])
    (hslen : hs.length ≤ n) (hsC : ∀ h ∈ hs, h ∈ C)
    (hlarge : mass (lang f) / (8 * alg2Gamma n C.ncard δ) ≤ mass (interLang hs)) :
    probability
      (samples (genDraw O x₀ hs (δ / (8 * n * alg2NMinus n C.ncard δ))) (alg2NMinus n C.ncard δ))
      {Sneg | ¬ ((∀ x ∈ Sneg, x ∉ lang f) ∧ ∀ c ∈ C, (∀ x ∈ Sneg, c x = false) →
        mass ((interLang hs).filter fun x => c x = true) ≤ (1 / 2) * mass (interLang hs))} ≤
      δ / (2 * n) := by
  classical
  set g := interLang hs with hg
  set Nm := alg2NMinus n C.ncard δ with hNm
  set γ := alg2Gamma n C.ncard δ with hγ
  have hC1 : 1 ≤ C.ncard := (Set.ncard_pos (Set.toFinite C)).mpr ⟨f, hf⟩
  obtain ⟨hγ0, hγ1⟩ := alg2Gamma_pos_le_one hn hC1 hδ hδ1
  have hNm1 : (1 : ℝ) ≤ Nm := by exact_mod_cast one_le_alg2NMinus hn hC1 hδ hδ1
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hmL : 0 < mass (lang f) :=
    lt_of_lt_of_le (by positivity) (inv_two_pow_le_mass _ hne)
  have hmg : 0 < mass g := lt_of_lt_of_le (by positivity) hlarge
  have hgne : g.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h] at hmg
    simp [mass] at hmg
  set η := δ / (8 * n * Nm) with hη
  have hη0 : 0 < η := by positivity
  have hD : tvDist (genDraw O x₀ hs η) (uniformOn g) ≤ η :=
    genSpec_failure_replaced' g hgne _ η hη0 (hgen hs hsne hslen hsC hgne η hη0) x₀
  have hc : (0 : ℝ) < Fintype.card (Word n) := by exact_mod_cast Fintype.card_pos
  have hβ : (((lang f) ∩ g).card : ℝ) ≤ 8 * γ * g.card := by
    have h1 : (((lang f) ∩ g).card : ℝ) ≤ (lang f).card := by
      exact_mod_cast Finset.card_le_card Finset.inter_subset_left
    have h2 := hlarge
    unfold mass at h2
    rw [div_le_iff₀ (by positivity), div_mul_eq_mul_div, div_le_div_iff_of_pos_right hc] at h2
    linarith
  have h33 := claim_3_3' (lang f) g hgne (genDraw O x₀ hs η) η (8 * γ) hD hβ Nm
  have h614 := lemma_6_14' C g hgne (genDraw O x₀ hs η) (1 / 2) (δ / (4 * n)) (by norm_num)
    (by positivity) Nm (by
      unfold Nm alg2NMinus
      refine le_trans (le_of_eq ?_) (Nat.le_ceil _)
      rw [show (2 : ℝ) * C.ncard / (δ / (4 * n)) = 8 * n * C.ncard / δ by field_simp; ring]
      ring) (by
      rw [show δ / (4 * (n : ℝ)) / (2 * Nm) = η by rw [hη]; field_simp; ring]
      exact hD)
  have hsub : {Sneg : List (Word n) | ¬ ((∀ x ∈ Sneg, x ∉ lang f) ∧ ∀ c ∈ C,
      (∀ x ∈ Sneg, c x = false) → mass (g.filter fun x => c x = true) ≤ (1 / 2) * mass g)} ⊆
      {S : List (Word n) | ∀ x ∈ S, x ∉ lang f}ᶜ ∪ {S | ∃ c ∈ C, (∀ x ∈ S, c x = false) ∧
        1 / 2 * mass g < mass (g.filter fun x => c x = true)} := by
    intro S hS
    by_cases h1 : ∀ x ∈ S, x ∉ lang f
    · right
      have h2 : ¬ ∀ c ∈ C, (∀ x ∈ S, c x = false) →
          mass (g.filter fun x => c x = true) ≤ (1 / 2) * mass g := fun h2 => hS ⟨h1, h2⟩
      push_neg at h2
      exact h2
    · left
      exact h1
  have hA := probability_compl (samples (genDraw O x₀ hs η) Nm) {S | ∀ x ∈ S, x ∉ lang f}
  have e1 : (Nm : ℝ) * (8 * γ) = δ / (8 * n) := by
    rw [hγ]; unfold alg2Gamma; rw [← hNm]; field_simp; ring
  have e2 : (Nm : ℝ) * η = δ / (8 * n) := by
    rw [hη]; field_simp
  calc _ ≤ probability (samples (genDraw O x₀ hs η) Nm) ({S : List (Word n) | ∀ x ∈ S, x ∉ lang f}ᶜ ∪
        {S | ∃ c ∈ C, (∀ x ∈ S, c x = false) ∧
          1 / 2 * mass g < mass (g.filter fun x => c x = true)}) := probability_mono _ hsub
    _ ≤ _ := probability_union_le _ _ _
    _ ≤ δ / (2 * n) := by
        have : δ / (2 * (n : ℝ)) = δ / (8 * n) + δ / (8 * n) + δ / (4 * n) := by field_simp; ring
        rw [this]
        linarith

theorem mass_le_one [Fintype α] (s : Finset α) : mass s ≤ 1 := by
  unfold mass
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h | h
  · rw [h]; simp
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast Finset.card_le_univ s

theorem mass_nonneg [Fintype α] (s : Finset α) : 0 ≤ mass s := by
  unfold mass; positivity

theorem probability_pure_of_not_mem {β : Type*} (b : β) (E : Set β) (h : b ∉ E) :
    probability (PMF.pure b) E = 0 := by
  unfold probability
  rw [PMF.toOuterMeasure_pure_apply, if_neg h]
  rfl

/-- A list of concepts of `C`, each positive on the positives, of length at most
`n + 1`, with small mass, meets the success event (Lemma 6.13's event on the
positives gives the breadth). -/
theorem alg2Good_of {n : ℕ} (C : Set (Concept (Word n))) (f : Concept (Word n)) (ε γ : ℝ)
    (Spos : List (Word n))
    (hSpos : ∀ c ∈ C, (∀ x ∈ Spos, c x = true) →
      1 - ε / (n + 1) ≤ probability (uniformOn (lang f)) {x | c x = true})
    (hs : List (Concept (Word n))) (hlen : hs.length ≤ n + 1)
    (hC : ∀ h ∈ hs, h ∈ C ∧ ∀ x ∈ Spos, h x = true) (hε : 0 < ε)
    (hmass : mass (interLang hs) ≤ mass (lang f) / γ) : Alg2Good f ε γ hs := by
  refine ⟨hlen, ?_, hmass⟩
  have h := breadth_interLang_ge (lang f) hs (ε / (n + 1))
    (fun c hc => hSpos c (hC c hc).1 (hC c hc).2)
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have : (hs.length : ℝ) * (ε / (n + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ hn1]
    have : (hs.length : ℝ) ≤ n + 1 := by exact_mod_cast hlen
    nlinarith
  linarith

/-- DN8: the rounds fail with probability at most `r · 3δ/(4n)`. -/
theorem alg2Rounds_bad_le {n : ℕ} (hn : 1 ≤ n) (C : Set (Concept (Word n)))
    (O : DensifierOracles (Word n)) (herm : IsERMOracle C O.erm)
    (hgen : IsApproxGeneratorForIntersections C n O.gen)
    (hcount : IsApproxCounterForIntersections C n O.count) (x₀ : Word n)
    (f : Concept (Word n)) (hf : f ∈ C) (hne : (lang f).Nonempty)
    (ε δ αhat : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hα : mass (lang f) ≤ αhat) (hα' : αhat ≤ (1 + ε) * mass (lang f)) (Spos : List (Word n))
    (hSposL : ∀ x ∈ Spos, f x = true)
    (hSpos : ∀ c ∈ C, (∀ x ∈ Spos, c x = true) →
      1 - ε / (n + 1) ≤ probability (uniformOn (lang f)) {x | c x = true})
    (r : ℕ) (hs : List (Concept (Word n))) (hinv : RoundInv C Spos r hs) :
    probability (alg2Rounds O x₀ n C.ncard ε δ αhat Spos r hs)
      {hs' | ¬ Alg2Good f ε (alg2Gamma n C.ncard δ) hs'} ≤ r * (3 * δ / (4 * n)) := by
  classical
  have hC1 : 1 ≤ C.ncard := (Set.ncard_pos (Set.toFinite C)).mpr ⟨f, hf⟩
  obtain ⟨hγ0, hγ1⟩ := alg2Gamma_pos_le_one hn hC1 hδ hδ1
  set γ := alg2Gamma n C.ncard δ with hγdef
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hmL0 : 0 ≤ mass (lang f) := mass_nonneg _
  induction r generalizing hs with
  | zero =>
    simp only [alg2Rounds, Nat.cast_zero, zero_mul]
    apply le_of_eq
    apply probability_pure_of_not_mem
    simp only [Set.mem_setOf_eq, not_not]
    obtain ⟨hne', hlen, hC, hmass⟩ := hinv
    refine alg2Good_of C f ε γ Spos hSpos hs (by omega) hC hε ?_
    have hlen' : hs.length - 1 = n := by omega
    rw [hlen'] at hmass
    calc mass (interLang hs) ≤ (1 / 2) ^ n := hmass
      _ ≤ mass (lang f) := inv_two_pow_le_mass _ hne
      _ ≤ mass (lang f) / γ := by
          rw [le_div_iff₀ hγ0]
          nlinarith
  | succ r ih =>
    obtain ⟨hsne, hlen, hC, hmass⟩ := hinv
    have hslen : hs.length ≤ n := by omega
    have hsC : ∀ h ∈ hs, h ∈ C := fun h hh => (hC h hh).1
    set g := interLang hs with hg
    have hτ : 0 < δ / (4 * n) := by positivity
    have hcnt := hcount hs hsne hslen hsC ε (δ / (4 * n)) hε hτ
    unfold CountSpec at hcnt
    simp only [alg2Rounds]
    refine (probability_bind_le _ _ {a | mass g / (1 + ε) ≤ a ∧ a ≤ (1 + ε) * mass g}ᶜ _
      (δ / (2 * n) + r * (3 * δ / (4 * n))) (by positivity) ?_).trans ?_
    · intro a _ ha
      simp only [Set.mem_compl_iff, not_not, Set.mem_setOf_eq] at ha
      obtain ⟨ha1, ha2⟩ := ha
      have hmg : mass g ≤ (1 + ε) * a := by
        rw [div_le_iff₀ (by linarith)] at ha1; linarith
      split_ifs with hthr
      · -- stop: the current list is good
        rw [probability_pure_of_not_mem]
        · positivity
        · simp only [Set.mem_setOf_eq, not_not]
          refine alg2Good_of C f ε γ Spos hSpos hs (by omega) hC hε ?_
          have e1 : (1 + ε) * (αhat / (γ * (1 + ε) ^ 2)) = αhat / (γ * (1 + ε)) := by
            field_simp
          have h1 : mass g ≤ αhat / (γ * (1 + ε)) := by
            rw [← e1]
            exact hmg.trans (mul_le_mul_of_nonneg_left hthr (by linarith))
          refine h1.trans ?_
          rw [div_le_div_iff₀ (by positivity) hγ0]
          nlinarith
      · -- continue: the negatives are good except with probability `δ/(2n)`
        push_neg at hthr
        have hlarge : mass (lang f) / (8 * γ) ≤ mass g := by
          rw [div_le_iff₀ (by positivity)]
          have hA : αhat / (γ * (1 + ε) ^ 2) * (γ * (1 + ε) ^ 2) = αhat := by field_simp
          have h45 : αhat / (γ * (1 + ε) ^ 2) < (1 + ε) * mass g := lt_of_lt_of_le hthr (by
            rw [div_le_iff₀ (by linarith)] at ha1; linarith)
          have h6 : αhat < γ * (1 + ε) ^ 3 * mass g := by
            have := mul_lt_mul_of_pos_left h45 (show 0 < γ * (1 + ε) ^ 2 by positivity)
            nlinarith
          have hcube : (1 + ε) ^ 3 ≤ 8 := by nlinarith
          have hmg0 : 0 ≤ mass g := mass_nonneg _
          have h7 : γ * (1 + ε) ^ 3 * mass g ≤ γ * 8 * mass g :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcube hγ0.le) hmg0
          nlinarith
        have hneg := round_negatives_bad_le hn C O hgen x₀ f hf hne δ hδ hδ1 hs hsne hslen hsC hlarge
        refine (probability_bind_le _ _ _ _ (r * (3 * δ / (4 * n))) (by positivity) ?_).trans
          (by linarith)
        intro Sneg _ hgood
        simp only [Set.mem_setOf_eq, not_not] at hgood
        obtain ⟨hout, hhalf⟩ := hgood
        set hnew := O.erm (labelAll true Spos ++ labelAll false Sneg) with hnewdef
        have hdata : ∀ e ∈ labelAll true Spos ++ labelAll false Sneg, f e.1 = e.2 := by
          intro e he
          simp only [labelAll, List.mem_append, List.mem_map] at he
          rcases he with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
          · exact hSposL x hx
          · have := hout x hx
            simp only [lang, Finset.mem_filter, Finset.mem_univ, true_and] at this
            simpa using this
        obtain ⟨hnewC, hnewcons⟩ := erm_consistent C O.erm herm f hf _ hdata
        have hnewpos : ∀ x ∈ Spos, hnew x = true := by
          intro x hx
          have := hnewcons (x, true) (by simp [labelAll, hx])
          simpa using this
        have hnewneg : ∀ x ∈ Sneg, hnew x = false := by
          intro x hx
          have := hnewcons (x, false) (by simp [labelAll, hx])
          simpa using this
        apply ih
        refine ⟨by simp, by simp; omega, ?_, ?_⟩
        · intro h hh
          rcases List.mem_append.mp hh with hh | hh
          · exact hC h hh
          · rw [List.mem_singleton] at hh
            subst hh
            exact ⟨hnewC, hnewpos⟩
        · rw [interLang_append_singleton]
          have hfil : g ∩ lang hnew = g.filter fun x => hnew x = true := by
            ext x; simp [lang]
          rw [← hg, hfil]
          refine (hhalf hnew hnewC hnewneg).trans ?_
          simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
          have hpos : 1 ≤ hs.length := List.length_pos_iff.mpr hsne
          calc (1 / 2 : ℝ) * mass g ≤ (1 / 2) * (1 / 2) ^ (hs.length - 1) :=
                mul_le_mul_of_nonneg_left hmass (by norm_num)
            _ = (1 / 2) ^ hs.length := by
                rw [← pow_succ']
                congr 1
                omega
    · have hc := probability_compl (O.count hs ε (δ / (4 * n)))
        {a | mass g / (1 + ε) ≤ a ∧ a ≤ (1 + ε) * mass g}
      push_cast
      have : δ / (4 * (n : ℝ)) + (δ / (2 * n) + r * (3 * δ / (4 * n))) =
          (r + 1) * (3 * δ / (4 * n)) := by field_simp; ring
      linarith

/-- DN9: the positives are good (Lemma 6.13 at `(ε/(n+1), δ/4)`). -/
theorem positives_bad_le {n : ℕ} (C : Set (Concept (Word n))) (f : Concept (Word n))
    (hne : (lang f).Nonempty) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    probability (samples (uniformOn (lang f)) (alg2NPlus n C.ncard ε δ))
      {Spos | ¬ ∀ c ∈ C, (∀ x ∈ Spos, c x = true) →
        1 - ε / (n + 1) ≤ probability (uniformOn (lang f)) {x | c x = true}} ≤ δ / 4 := by
  have h := lemma_6_13' C (lang f) hne (ε / (n + 1)) (δ / 4) (by positivity) (by positivity)
    (alg2NPlus n C.ncard ε δ) (by
      unfold alg2NPlus
      refine le_trans (le_of_eq ?_) (Nat.le_ceil _)
      rw [one_div_div, show (C.ncard : ℝ) / (δ / 4) = 4 * C.ncard / δ by field_simp])
  refine le_trans (probability_mono _ ?_) h
  intro S hS
  simp only [Set.mem_setOf_eq, not_forall, not_le, exists_prop] at hS ⊢
  obtain ⟨c, hc, hall, hlt⟩ := hS
  exact ⟨c, hc, hall, hlt⟩

/-- DN10 (`theorem_6_12`). -/
theorem theorem_6_12' {n : ℕ} (hn : 1 ≤ n) (C : Set (Concept (Word n)))
    (O : DensifierOracles (Word n)) (herm : IsERMOracle C O.erm)
    (hgen : IsApproxGeneratorForIntersections C n O.gen)
    (hcount : IsApproxCounterForIntersections C n O.count) (x₀ : Word n)
    (f : Concept (Word n)) (hf : f ∈ C) (hne : (lang f).Nonempty)
    (ε δ αhat : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hα : mass (lang f) ≤ αhat) (hα' : αhat ≤ (1 + ε) * mass (lang f)) :
    1 - δ ≤ probability (algorithm2 O x₀ (uniformOn (lang f)) n C.ncard ε δ αhat)
      {hs | hs.length ≤ n + 1 ∧
        1 - ε ≤ probability (uniformOn (lang f)) ↑(interLang hs) ∧
        mass (interLang hs) ≤ mass (lang f) / alg2Gamma n C.ncard δ} := by
  classical
  have hC1 : 1 ≤ C.ncard := (Set.ncard_pos (Set.toFinite C)).mpr ⟨f, hf⟩
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set E := {hs : List (Concept (Word n)) | hs.length ≤ n + 1 ∧
        1 - ε ≤ probability (uniformOn (lang f)) ↑(interLang hs) ∧
        mass (interLang hs) ≤ mass (lang f) / alg2Gamma n C.ncard δ} with hE
  have hbad : probability (algorithm2 O x₀ (uniformOn (lang f)) n C.ncard ε δ αhat) Eᶜ ≤ δ := by
    unfold algorithm2
    refine (probability_bind_le _ _ {Spos | ¬ ∀ c ∈ C, (∀ x ∈ Spos, c x = true) →
        1 - ε / (n + 1) ≤ probability (uniformOn (lang f)) {x | c x = true}} _
        (n * (3 * δ / (4 * n))) (by positivity) ?_).trans ?_
    · intro Spos hSpos hgood
      simp only [Set.mem_setOf_eq, not_not] at hgood
      have hL : ∀ x ∈ Spos, f x = true := by
        intro x hx
        have := ((samples_support _ _ Spos).mp hSpos).2 x hx
        rw [support_uniformOn _ hne] at this
        simpa [lang] using this
      have hdata : ∀ e ∈ labelAll true Spos, f e.1 = e.2 := by
        intro e he
        simp only [labelAll, List.mem_map] at he
        obtain ⟨x, hx, rfl⟩ := he
        exact hL x hx
      obtain ⟨h0C, h0cons⟩ := erm_consistent C O.erm herm f hf _ hdata
      have h0pos : ∀ x ∈ Spos, O.erm (labelAll true Spos) x = true := by
        intro x hx
        have := h0cons (x, true) (by simp [labelAll, hx])
        simpa using this
      have := alg2Rounds_bad_le hn C O herm hgen hcount x₀ f hf hne ε δ αhat hε hε1 hδ hδ1 hα hα'
        Spos hL hgood n [O.erm (labelAll true Spos)] ⟨by simp, by simp; omega, by
          intro h hh
          rw [List.mem_singleton] at hh
          subst hh
          exact ⟨h0C, h0pos⟩, by simpa using mass_le_one _⟩
      exact this
    · have hpos := positives_bad_le C f hne ε δ hε hδ
      have : (n : ℝ) * (3 * δ / (4 * n)) = 3 * δ / 4 := by field_simp
      linarith
  have hc := probability_compl (algorithm2 O x₀ (uniformOn (lang f)) n C.ncard ε δ αhat) E
  linarith

end

end GenLimit.PACLearningToSample.Proofs
