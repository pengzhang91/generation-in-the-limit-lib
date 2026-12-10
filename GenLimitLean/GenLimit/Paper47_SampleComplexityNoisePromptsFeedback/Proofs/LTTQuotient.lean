import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Proofs.ProfilePumping

/-!
# Paper 47 proofs: one profile per long continuation (Corollary 8)

Blueprint ids LQ1–LQ6 (added in step 3; they replace the use of
`lttProfile_quotient` in Corollary 8). If `p ++ w` satisfies a profile `P`
and `w` has at least `|P| - 1` letters, fixing the first `|P| - 1` letters
`x` of `w` as a front and shifting every threshold by the occurrences
gained from `p` gives one profile `Q` with `w ∈ Q`, `Q ⊆ P^p` and content
size below `2|P|`. Only the continuations that share the prefix `x` are
covered, so no finiteness of the alphabet is needed here.
-/

namespace GenLimit.SampleComplexityNPF.Proofs

open GenLimit.Generic GenLimit.ComplexityBarriers GenLimit.ComplexityBarriers.LTT
open GenLimit.SampleComplexityNPF
open scoped Classical

variable {σ : Type*}

/-- LQ1: a suffix no longer than `z` is a suffix of `p ++ z` iff of `z`. -/
theorem suffix_append_left_iff {u z : List σ} (p : List σ) (h : u.length ≤ z.length) :
    u <:+ p ++ z ↔ u <:+ z :=
  ⟨fun hu => List.suffix_of_suffix_length_le hu (List.suffix_append p z) h,
    fun hu => hu.trans (List.suffix_append p z)⟩

/-- LQ2: occurrences gained from a prefix `p` do not depend on the letters
after a long enough prefix `x`. -/
theorem occurrences_shift (u p x y : List σ) (hx : u.length ≤ x.length) :
    occurrences u (p ++ (x ++ y)) + occurrences u x =
      occurrences u (x ++ y) + occurrences u (p ++ x) := by
  induction y using List.reverseRecOn with
  | nil => simp only [List.append_nil]; omega
  | append_singleton y a ih =>
    rw [← List.append_assoc x y [a], ← List.append_assoc p (x ++ y) [a], occurrences_snoc,
      occurrences_snoc]
    have key : (u <:+ p ++ (x ++ y) ++ [a]) ↔ (u <:+ x ++ y ++ [a]) := by
      rw [List.append_assoc p]
      exact suffix_append_left_iff p (by simp only [List.length_append]; omega)
    by_cases h : u <:+ x ++ y ++ [a]
    · have h' := key.mpr h
      simp only [h, h', if_true]
      omega
    · have h' : ¬ (u <:+ p ++ (x ++ y) ++ [a]) := fun h'' => h (key.mp h'')
      simp only [h, h', if_false]
      omega

/-- LQ3: a prefix never removes occurrences. -/
theorem occurrences_le_prefix (u p x : List σ) : occurrences u x ≤ occurrences u (p ++ x) := by
  induction x using List.reverseRecOn with
  | nil =>
    rw [List.append_nil]
    induction p using List.reverseRecOn with
    | nil => exact le_rfl
    | append_singleton p a ih =>
      rw [occurrences_snoc]
      omega
  | append_singleton x a ih =>
    rw [← List.append_assoc, occurrences_snoc, occurrences_snoc]
    by_cases h : u <:+ x ++ [a]
    · have h' : u <:+ p ++ x ++ [a] := h.trans (by
        rw [List.append_assoc]
        exact List.suffix_append _ _)
      simp only [h, h', if_true]
      omega
    · simp only [h, if_false]
      split <;> omega

/-- LQ4: the shifted rule. -/
noncomputable def shiftRule (p x : List σ) (c : Constraint σ) : Constraint σ :=
  if occurrences c.word (p ++ x) - occurrences c.word x ≤ c.bound then
    ⟨c.word, c.cmp, c.bound - (occurrences c.word (p ++ x) - occurrences c.word x)⟩
  else ⟨c.word, .ge, 0⟩

/-- LQ4: the profile with front `x` and shifted rules. -/
noncomputable def shiftProfile (P : Profile σ) (p x : List σ) : Profile σ :=
  ⟨x, P.back, P.rules.map (shiftRule p x)⟩

theorem shiftRule_word (p x : List σ) (c : Constraint σ) : (shiftRule p x c).word = c.word := by
  unfold shiftRule
  split_ifs <;> rfl

theorem test_shift (c : Comparison) (n m δ t : ℕ) (hm : c.test (m + δ) t) :
    (if δ ≤ t then c.test n (t - δ) else Comparison.ge.test n 0) ↔ c.test (n + δ) t := by
  split_ifs with h
  · cases c <;> simp only [Comparison.test] <;> omega
  · cases c <;> simp only [Comparison.test] at hm ⊢ <;> omega

theorem shiftRule_test (p x : List σ) (c : Constraint σ) {n m : ℕ}
    (hm : c.cmp.test (m + (occurrences c.word (p ++ x) - occurrences c.word x)) c.bound) :
    (shiftRule p x c).cmp.test n (shiftRule p x c).bound ↔
      c.cmp.test (n + (occurrences c.word (p ++ x) - occurrences c.word x)) c.bound := by
  have := test_shift c.cmp n m _ c.bound hm
  unfold shiftRule
  split_ifs with h <;> simpa [h] using this

theorem shift_contentSum (p x : List σ) (cs : List (Constraint σ)) :
    (cs.map (fun c => 1 + (shiftRule p x c).word.length + (shiftRule p x c).bound)).sum ≤
      (cs.map (fun c => 5 + c.word.length + c.bound)).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons]
    have : 1 + (shiftRule p x c).word.length + (shiftRule p x c).bound ≤
        5 + c.word.length + c.bound := by
      unfold shiftRule
      split_ifs <;> simp only <;> omega
    omega

theorem rule_le_size {cs : List (Constraint σ)} {c : Constraint σ} (hc : c ∈ cs) :
    5 + c.word.length + c.bound ≤ (cs.map (fun c => 5 + c.word.length + c.bound)).sum := by
  induction cs with
  | nil => cases hc
  | cons d cs ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hc with rfl | hc
    · omega
    · have := ih hc
      omega

/-- LQ5: one profile for each long continuation. -/
theorem exists_quotient_profile (P : Profile σ) (p w : List σ) (hw : p ++ w ∈ P.language)
    (hlong : P.size - 1 ≤ w.length) :
    ∃ Q : Profile σ, Q.contentSize < 2 * P.size ∧ w ∈ Q.language ∧
      ∀ v ∈ Q.language, p ++ v ∈ P.language := by
  obtain ⟨hfront, hback, hrules⟩ := hw
  set m := P.size - 1 with hm
  set x := w.take m with hx
  have hsz : P.size = 7 + P.front.length + P.back.length +
      (P.rules.map (fun c => 5 + c.word.length + c.bound)).sum := rfl
  have hxlen : x.length = m := by
    rw [hx, List.length_take]
    omega
  have hxw : x <+: w := List.take_prefix m w
  have hword : ∀ c ∈ P.rules, c.word.length ≤ x.length := by
    intro c hc
    have := rule_le_size hc
    omega
  have hocc : ∀ c ∈ P.rules, ∀ y, occurrences c.word (p ++ (x ++ y)) =
      occurrences c.word (x ++ y) +
        (occurrences c.word (p ++ x) - occurrences c.word x) := by
    intro c hc y
    have h1 := occurrences_shift c.word p x y (hword c hc)
    have h2 := occurrences_le_prefix c.word p x
    omega
  obtain ⟨z, hz⟩ := hxw
  refine ⟨shiftProfile P p x, ?_, ?_, ?_⟩
  · have := shift_contentSum p x P.rules
    simp only [shiftProfile, Profile.contentSize, List.map_map, Function.comp_def]
    omega
  · refine ⟨⟨z, hz⟩, ?_, ?_⟩
    · show P.back <:+ w
      exact (suffix_append_left_iff p (by omega)).mp hback
    · intro c' hc'
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
      have hw' := hrules c hc
      rw [← hz, hocc c hc z] at hw'
      rw [shiftRule_word, ← hz]
      exact (shiftRule_test p x c hw').mpr hw'
  · rintro v ⟨⟨y, rfl⟩, hvb, hvr⟩
    simp only [shiftProfile] at hvb hvr ⊢
    refine ⟨?_, hvb.trans (List.suffix_append p _), ?_⟩
    · have h1 : P.front <+: p ++ x := List.prefix_of_prefix_length_le hfront
        (by rw [← hz, ← List.append_assoc]; exact List.prefix_append _ _)
        (by simp only [List.length_append]; omega)
      exact h1.trans (by rw [← List.append_assoc]; exact List.prefix_append _ _)
    · intro c hc
      have hw' := hrules c hc
      rw [← hz, hocc c hc z] at hw'
      have hv := hvr _ (List.mem_map_of_mem hc)
      rw [shiftRule_word] at hv
      rw [hocc c hc y]
      exact (shiftRule_test p x c hw').mp hv

/-- LQ6 (Corollary 8): for LTT languages of size at most `s`, every finite
intersection of quotients by `p` has only words shorter than `3r(r²+1)²`
with `r = 2s|F|`. -/
theorem quotientClass_ltt_mGeneratable {σ : Type} [Fintype σ] (hσ : 2 ≤ Fintype.card σ)
    (F : Finset (Set (List σ))) (s : ℕ) (hltt : ∀ L ∈ F, LTT.LTTAtMost s L) (p : List σ) :
    MGeneratable (quotientClass (F : Set (Set (List σ))) p)
      (Fintype.card σ ^ (3 * (2 * s * F.card) * ((2 * s * F.card) ^ 2 + 1) ^ 2)) := by
  haveI : Nonempty (List σ) := ⟨[]⟩
  apply mGeneratable_of_small_intersections
  intro S hS hne hf
  apply ncard_lt_of_length_lt hσ
  intro w hw
  set T : Finset (Set (List σ)) := F.filter (fun L => quotient L p ∈ S) with hTdef
  have hTne : T.Nonempty := by
    obtain ⟨L', hL'⟩ := hne
    obtain ⟨L, hLF, rfl⟩ := hS hL'
    exact ⟨L, Finset.mem_filter.mpr ⟨hLF, hL'⟩⟩
  have hFpos : 0 < F.card :=
    Finset.card_pos.mpr (hTne.mono (Finset.filter_subset _ _))
  have hwT : ∀ L ∈ T, p ++ w ∈ L := fun L hL => hw _ (Finset.mem_filter.mp hL).2
  by_cases hshort : w.length < s
  · have h1 : s ≤ 2 * s * F.card := by nlinarith
    have h2 : 1 ≤ ((2 * s * F.card) ^ 2 + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have h3 : 2 * s * F.card ≤ 3 * (2 * s * F.card) * ((2 * s * F.card) ^ 2 + 1) ^ 2 := by
      nlinarith
    omega
  · push_neg at hshort
    have hex : ∀ L ∈ T, ∃ Q : Profile σ, Q.contentSize ≤ 2 * s ∧ w ∈ Q.language ∧
        ∀ v ∈ Q.language, p ++ v ∈ L := by
      intro L hL
      obtain ⟨Ps, hPs, hLeq⟩ := hltt L (Finset.mem_filter.mp hL).1
      have hwL := hwT L hL
      rw [hLeq] at hwL
      obtain ⟨P, hP, hwP⟩ := hwL
      have hPs' : P.size ≤ s :=
        (List.le_sum_of_mem (List.mem_map_of_mem (f := Profile.size) hP)).trans hPs
      obtain ⟨Q, hQs, hwQ, hQ⟩ := exists_quotient_profile P p w hwP (by omega)
      refine ⟨Q, by omega, hwQ, fun v hv => ?_⟩
      rw [hLeq]
      exact ⟨P, hP, hQ v hv⟩
    haveI : Inhabited (Profile σ) := ⟨⟨[], [], []⟩⟩
    choose! Q hQs hwQ hQ using hex
    set Ps := T.toList.map Q with hPsdef
    have hPsne : Ps ≠ [] := by
      obtain ⟨L, hL⟩ := hTne
      intro h
      have : Q L ∈ Ps := List.mem_map_of_mem (Finset.mem_toList.mpr hL)
      rw [h] at this
      simp at this
    have hsub : Pumping.intersection Ps ⊆ Support.classIntersection S := by
      intro v hv L' hL'
      obtain ⟨L, hLF, rfl⟩ := hS hL'
      have hLT : L ∈ T := Finset.mem_filter.mpr ⟨hLF, hL'⟩
      exact hQ L hLT v (hv (Q L) (List.mem_map_of_mem (Finset.mem_toList.mpr hLT)))
    have hmem : w ∈ Pumping.intersection Ps := by
      intro P hP
      obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hP
      exact hwQ L (Finset.mem_toList.mp hL)
    have hb := Pumping.finite_intersection_bound hPsne (hf.subset hsub) hmem
    have hbud : Pumping.budget Ps ≤ 2 * s * F.card := by
      have h1 : Pumping.budget Ps ≤ (Ps.map Profile.contentSize).length • (2 * s) := by
        unfold Pumping.budget
        apply List.sum_le_card_nsmul
        intro c hc
        obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hc
        obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hP
        exact hQs L (Finset.mem_toList.mp hL)
      have h2 : (Ps.map Profile.contentSize).length = T.card := by simp [hPsdef]
      have h3 : T.card ≤ F.card := Finset.card_filter_le _ _
      rw [h2, smul_eq_mul] at h1
      nlinarith
    exact hb.trans_le (by gcongr)

end GenLimit.SampleComplexityNPF.Proofs
