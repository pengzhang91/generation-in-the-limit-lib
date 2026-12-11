import GenLimit.Paper39_DenseGeneration.PublicV1.Validity
import GenLimit.Paper39_DenseGeneration.Abstract.PatientScope
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Public v1, Lemma 3.13 fails for the public-v1 machine

Public-v1 Lemma 3.13 says: in every prefix `[n]`, the number of previously
unannounced switch losses that occur after the algorithm generates `K` is at
most `log₂ n`.  For the public-v1 machine (KM criticality) this is false.

The mechanism.  Language one is critical and stays the focus.  A blocker,
language two, is consistent but not critical, and it keeps the chain
`3 ⊋ 4 ⊋ 5 ⊋ 6` from being critical (none of them is contained in it).  The
scope therefore grows over the chain without any focus change, one index per
round.  One announcement kills the blocker, the whole chain becomes critical
at once and the focus jumps to its end.  The adversary then removes the chain
one language per round; each announcement is a switch loss and needs no
waiting time.

Concretely (zero-based values; language `i` is the set of values that
`excluded i` rejects):

* language 0 = `ℕ` (the true language `K`), language 1 = `ℕ \ {31}`,
  language 2 = `ℕ \ {30}`, language `2 + j` = `ℕ \ ({31} ∪ {10, ..., 9 + j})`
  for `j = 1, ..., 4`, all later languages = `ℕ`;
* the adversary announces `20, ..., 29` (rounds 0 to 9), `30` (round 10),
  `13, 12, 11, 10` (rounds 11 to 14) and then the remaining natural numbers in
  increasing order, each once.

The machine outputs `0, ..., 9` in rounds 0 to 9 and its focus at the start of
rounds 11, 12, 13, 14 is language 6, 5, 4, 3.  So `10, 11, 12, 13` are four
previously unannounced switch losses below `14`, while `log₂ 14 < 4`.  Every
output lies in `K` from round 0 on, and `K` is critical and in scope at every
time, so every reading of "after the algorithm generates `K`" is covered.
The source counts positive integers; the zero-based prefix `{0, ..., 13}`
corresponds to `[14]` under the order-preserving shift.
-/

namespace GenLimit.DenseGeneration.PublicV1

open GenLimit GenLimit.PatientMachine

/-! ## One-round transitions of the public-v1 machine -/

/-- The four fields of a state that drive the focus rule. -/
def skeleton (s : State) : ℕ × ℕ × ℕ × ℕ := (s.scope, s.tau, s.age, s.focus)

theorem skeleton_run_succ (O : OracleFamily) (stream : ℕ → ℕ) (t : ℕ) :
    skeleton (run O stream (t + 1)) =
      ((decide O.language stream t (run O stream t)).scope,
        (decide O.language stream t (run O stream t)).tau,
        (if (decide O.language stream t (run O stream t)).focus = (run O stream t).focus then
          (run O stream t).age + 1 else 1),
        (decide O.language stream t (run O stream t)).focus) := rfl

theorem run_succ_of_stay {O : OracleFamily} {stream : ℕ → ℕ} {t sc ta ag fo : ℕ}
    (h : skeleton (run O stream t) = (sc, ta, ag, fo))
    (hcon : Consistent O.language stream (t + 1) fo) (hwait : ¬ 2 ^ ta ≤ ag)
    (hfocus : IsFocus O.language stream (t + 1) sc fo) :
    skeleton (run O stream (t + 1)) = (sc, ta, ag + 1, fo) := by
  simp only [skeleton, Prod.mk.injEq] at h
  obtain ⟨hsc, hta, hag, hfo⟩ := h
  have hcon' : Consistent O.language stream (t + 1) (run O stream t).focus := hfo ▸ hcon
  have hkeep : highestCritical O.language stream (t + 1) sc fo = fo :=
    highestCritical_eq_of_isFocus hfocus
  rw [skeleton_run_succ, decide_of_consistent hcon']
  simp [stableDecision, hsc, hta, hag, hfo, hwait, hkeep]

theorem run_succ_of_expand {O : OracleFamily} {stream : ℕ → ℕ} {t sc ta ag fo f : ℕ}
    (h : skeleton (run O stream t) = (sc, ta, ag, fo))
    (hcon : Consistent O.language stream (t + 1) fo) (hwait : 2 ^ ta ≤ ag)
    (hfocus : IsFocus O.language stream (t + 1) (sc + 1) f) :
    skeleton (run O stream (t + 1)) =
      (sc + 1, (if f = fo then ta else ta + 1), (if f = fo then ag + 1 else 1), f) := by
  simp only [skeleton, Prod.mk.injEq] at h
  obtain ⟨hsc, hta, hag, hfo⟩ := h
  have hcon' : Consistent O.language stream (t + 1) (run O stream t).focus := hfo ▸ hcon
  have hnew : highestCritical O.language stream (t + 1) (sc + 1) fo = f :=
    highestCritical_eq_of_isFocus hfocus
  rw [skeleton_run_succ, decide_of_consistent hcon']
  simp [stableDecision, hsc, hta, hag, hfo, hwait, hnew]

theorem highestSurvivor_eq {C : LanguageFamily} {stream : ℕ → ℕ} {t scope fallback i : ℕ}
    (hi : i < scope) (h1 : Critical C stream t i) (h2 : Critical C stream (t + 1) i)
    (hmax : ∀ j, j < scope → Critical C stream t j → Critical C stream (t + 1) j → j ≤ i) :
    highestSurvivor C stream t scope fallback = i := by
  have hne : (survivingIndices C stream t scope).Nonempty :=
    ⟨i, mem_survivingIndices.mpr ⟨hi, h1, h2⟩⟩
  have hspec := highestSurvivor_spec (fallback := fallback) hne
  exact le_antisymm (hmax _ hspec.1 hspec.2.1 hspec.2.2.1) (hspec.2.2.2 i hi h1 h2)

theorem run_succ_of_backtrack {O : OracleFamily} {stream : ℕ → ℕ} {t sc ta ag fo i : ℕ}
    (h : skeleton (run O stream t) = (sc, ta, ag, fo))
    (hncon : ¬ Consistent O.language stream (t + 1) fo)
    (hi : i < sc) (h1 : Critical O.language stream t i)
    (h2 : Critical O.language stream (t + 1) i)
    (hmax : ∀ j, j < sc → Critical O.language stream t j →
      Critical O.language stream (t + 1) j → j ≤ i) :
    skeleton (run O stream (t + 1)) =
      (i + 1, ta + 1, (if i = fo then ag + 1 else 1), i) := by
  simp only [skeleton, Prod.mk.injEq] at h
  obtain ⟨hsc, hta, hag, hfo⟩ := h
  have hncon' : ¬ Consistent O.language stream (t + 1) (run O stream t).focus := hfo ▸ hncon
  have hcons : (consistentIndices O.language stream (t + 1) sc).Nonempty :=
    ⟨i, mem_consistentIndices.mpr ⟨hi, critical_consistent h2⟩⟩
  have hsurv : (survivingIndices O.language stream t sc).Nonempty :=
    ⟨i, mem_survivingIndices.mpr ⟨hi, h1, h2⟩⟩
  have hsel : highestSurvivor O.language stream t sc fo = i :=
    highestSurvivor_eq hi h1 h2 hmax
  rw [skeleton_run_succ, decide_of_not_consistent hncon']
  simp [backtrackDecision, hsc, hta, hag, hfo, hcons, hsurv, hsel]

/-- Previously unannounced switch losses: values first announced by the
adversary, at a fresh occurrence whose round is a switch round. -/
def SwitchLoss (O : OracleFamily) (stream : ℕ → ℕ) : Set ℕ :=
  {x | x ∈ AdversaryFirst stream (output O stream) ∧
    ∃ t, stream t = x ∧ x ∉ sample stream t ∧ SwitchRound O stream t}

namespace ChargingCounterexample

/-! ## The family and the presentation -/

/-- `excluded i x` holds when `x` is not in language `i`. -/
def excluded : ℕ → ℕ → Bool
  | 0, _ => false
  | 1, x => x == 31
  | 2, x => x == 30
  | 3, x => x == 31 || x == 10
  | 4, x => x == 31 || x == 10 || x == 11
  | 5, x => x == 31 || x == 10 || x == 11 || x == 12
  | 6, x => x == 31 || x == 10 || x == 11 || x == 12 || x == 13
  | _, _ => false

def family : LanguageFamily := fun i => {x | excluded i x = false}

theorem excluded_lt {i x : ℕ} (h : excluded i x = true) : x < 32 := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> simp [excluded] at h <;> omega

theorem family_infinite (i : ℕ) : (family i).Infinite := by
  apply (Set.Ici_infinite 32).mono
  intro x hx
  show excluded i x = false
  by_contra hne
  have := excluded_lt (Bool.not_eq_false _ ▸ hne)
  exact absurd (Set.mem_Ici.mp hx) (by omega)

def oracle : OracleFamily where
  language := family
  infinite' := family_infinite
  query i x := !excluded i x
  query_spec i x := by simp [family]

/-- The remaining values `ℕ \ ({10, ..., 13} ∪ {20, ..., 30})` in increasing
order. -/
def rest (k : ℕ) : ℕ :=
  if k < 10 then k else if k < 16 then k + 4 else k + 15

/-- The adversary's announcements. -/
def stream (t : ℕ) : ℕ :=
  if t < 10 then 20 + t
  else if t = 10 then 30
  else if t < 15 then 24 - t
  else rest (t - 15)

theorem stream_injective : Function.Injective stream := by
  intro a b h
  simp only [stream, rest] at h
  split_ifs at h <;> omega

theorem stream_surjective (x : ℕ) : ∃ t, stream t = x := by
  by_cases h1 : x < 10
  · exact ⟨x + 15, by simp only [stream, rest]; split_ifs <;> omega⟩
  by_cases h2 : x < 14
  · exact ⟨24 - x, by simp only [stream, rest]; split_ifs <;> omega⟩
  by_cases h3 : x < 20
  · exact ⟨x + 11, by simp only [stream, rest]; split_ifs <;> omega⟩
  by_cases h4 : x < 30
  · exact ⟨x - 20, by simp only [stream, rest]; split_ifs <;> omega⟩
  by_cases h5 : x = 30
  · exact ⟨10, by simp only [stream, rest]; split_ifs <;> omega⟩
  · exact ⟨x, by simp only [stream, rest]; split_ifs <;> omega⟩

theorem presents : Presents stream (oracle.language 0) := by
  ext x
  constructor
  · intro _
    rfl
  · intro _
    exact stream_surjective x

/-! ## Decidable forms of consistency and criticality -/

/-- Consistency, as a decidable statement about this presentation. -/
def ConsD (t i : ℕ) : Prop := ∀ s, s < t → excluded i (stream s) = false

instance (t i : ℕ) : Decidable (ConsD t i) := by unfold ConsD; infer_instance

/-- KM criticality, as a decidable statement about this presentation. -/
def CritD (t n : ℕ) : Prop :=
  ConsD t n ∧ ∀ i, i < n + 1 → ConsD t i → ∀ x, x < 32 → excluded i x = true → excluded n x = true

instance (t n : ℕ) : Decidable (CritD t n) := by unfold CritD; infer_instance

theorem consistent_iff {t i : ℕ} : Consistent oracle.language stream t i ↔ ConsD t i := by
  constructor
  · intro h s hs
    exact h (value_mem_sample hs)
  · intro h x hx
    obtain ⟨s, hs, rfl⟩ := mem_sample_iff.mp hx
    exact h s hs

theorem subset_iff {i j : ℕ} :
    oracle.language i ⊆ oracle.language j ↔
      ∀ x, x < 32 → excluded j x = true → excluded i x = true := by
  constructor
  · intro h x _ hj
    by_contra hi
    have hx : x ∈ oracle.language i := by simpa [oracle, family] using hi
    have := h hx
    simp [oracle, family, hj] at this
  · intro h x hx
    show excluded j x = false
    by_contra hj
    have hj' : excluded j x = true := by simpa using hj
    have hi := h x (excluded_lt hj') hj'
    have hx' : excluded i x = false := hx
    rw [hx'] at hi
    exact Bool.false_ne_true hi

theorem critical_iff {t n : ℕ} : Critical oracle.language stream t n ↔ CritD t n := by
  unfold Critical CritD
  simp only [consistent_iff, subset_iff, Nat.lt_succ_iff]

theorem isFocus_iff {t s f : ℕ} :
    IsFocus oracle.language stream t s f ↔
      f < s ∧ CritD t f ∧ ∀ j, j < s → CritD t j → j ≤ f := by
  simp only [IsFocus, critical_iff]

/-! ## The run -/

theorem skel0 : skeleton (run oracle stream 0) = (1, 1, 0, 0) := rfl

theorem skel1 : skeleton (run oracle stream 1) = (1, 1, 1, 0) :=
  run_succ_of_stay skel0 (consistent_iff.mpr (by decide)) (by decide)
    (isFocus_iff.mpr (by decide))

theorem skel2 : skeleton (run oracle stream 2) = (1, 1, 2, 0) :=
  run_succ_of_stay skel1 (consistent_iff.mpr (by decide)) (by decide)
    (isFocus_iff.mpr (by decide))

theorem skel3 : skeleton (run oracle stream 3) = (2, 2, 1, 1) := by
  simpa using run_succ_of_expand (f := 1) skel2 (consistent_iff.mpr (by decide)) (by decide)
    (isFocus_iff.mpr (by decide))

theorem skel4 : skeleton (run oracle stream 4) = (2, 2, 2, 1) :=
  run_succ_of_stay skel3 (consistent_iff.mpr (by decide)) (by decide)
    (isFocus_iff.mpr (by decide))

theorem skel5 : skeleton (run oracle stream 5) = (2, 2, 3, 1) :=
  run_succ_of_stay skel4 (consistent_iff.mpr (by decide)) (by decide)
    (isFocus_iff.mpr (by decide))

theorem skel6 : skeleton (run oracle stream 6) = (2, 2, 4, 1) :=
  run_succ_of_stay skel5 (consistent_iff.mpr (by decide)) (by decide)
    (isFocus_iff.mpr (by decide))

theorem skel7 : skeleton (run oracle stream 7) = (3, 2, 5, 1) := by
  simpa using run_succ_of_expand (f := 1) skel6 (consistent_iff.mpr (by decide)) (by decide)
    (isFocus_iff.mpr (by decide))

theorem skel8 : skeleton (run oracle stream 8) = (4, 2, 6, 1) := by
  simpa using run_succ_of_expand (f := 1) skel7 (consistent_iff.mpr (by decide)) (by decide)
    (isFocus_iff.mpr (by decide))

theorem skel9 : skeleton (run oracle stream 9) = (5, 2, 7, 1) := by
  simpa using run_succ_of_expand (f := 1) skel8 (consistent_iff.mpr (by decide)) (by decide)
    (isFocus_iff.mpr (by decide))

theorem skel10 : skeleton (run oracle stream 10) = (6, 2, 8, 1) := by
  simpa using run_succ_of_expand (f := 1) skel9 (consistent_iff.mpr (by decide)) (by decide)
    (isFocus_iff.mpr (by decide))

/-- Round 10 announces `30`: the blocker dies, the chain becomes critical and
the focus jumps to language 6. -/
theorem skel11 : skeleton (run oracle stream 11) = (7, 3, 1, 6) := by
  simpa using run_succ_of_expand (f := 6) skel10 (consistent_iff.mpr (by decide)) (by decide)
    (isFocus_iff.mpr (by decide))

theorem backtrack_hmax {t sc i : ℕ}
    (h : ∀ j, j < sc → CritD t j → CritD (t + 1) j → j ≤ i) :
    ∀ j, j < sc → Critical oracle.language stream t j →
      Critical oracle.language stream (t + 1) j → j ≤ i := by
  intro j hj h1 h2
  exact h j hj (critical_iff.mp h1) (critical_iff.mp h2)

theorem skel12 : skeleton (run oracle stream 12) = (6, 4, 1, 5) := by
  simpa using run_succ_of_backtrack (i := 5) skel11
    (fun h => absurd (consistent_iff.mp h) (by decide)) (by decide)
    (critical_iff.mpr (by decide)) (critical_iff.mpr (by decide))
    (backtrack_hmax (by decide))

theorem skel13 : skeleton (run oracle stream 13) = (5, 5, 1, 4) := by
  simpa using run_succ_of_backtrack (i := 4) skel12
    (fun h => absurd (consistent_iff.mp h) (by decide)) (by decide)
    (critical_iff.mpr (by decide)) (critical_iff.mpr (by decide))
    (backtrack_hmax (by decide))

theorem skel14 : skeleton (run oracle stream 14) = (4, 6, 1, 3) := by
  simpa using run_succ_of_backtrack (i := 3) skel13
    (fun h => absurd (consistent_iff.mp h) (by decide)) (by decide)
    (critical_iff.mpr (by decide)) (critical_iff.mpr (by decide))
    (backtrack_hmax (by decide))

theorem focus_of_skeleton {t a b c d : ℕ} (h : skeleton (run oracle stream t) = (a, b, c, d)) :
    (run oracle stream t).focus = d := by
  simp only [skeleton, Prod.mk.injEq] at h
  exact h.2.2.2

/-- In rounds 0 to 9 the focus is language 0 or 1, which both contain
`0, ..., 9`. -/
theorem focus_early {t : ℕ} (ht : t ≤ 10) :
    (run oracle stream t).focus = 0 ∨ (run oracle stream t).focus = 1 := by
  interval_cases t
  · exact Or.inl (focus_of_skeleton skel0)
  · exact Or.inl (focus_of_skeleton skel1)
  · exact Or.inl (focus_of_skeleton skel2)
  · exact Or.inr (focus_of_skeleton skel3)
  · exact Or.inr (focus_of_skeleton skel4)
  · exact Or.inr (focus_of_skeleton skel5)
  · exact Or.inr (focus_of_skeleton skel6)
  · exact Or.inr (focus_of_skeleton skel7)
  · exact Or.inr (focus_of_skeleton skel8)
  · exact Or.inr (focus_of_skeleton skel9)
  · exact Or.inr (focus_of_skeleton skel10)

/-- The machine outputs `0, ..., 9` in rounds 0 to 9. -/
theorem output_early : ∀ t, t < 10 → output oracle stream t = t := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
      intro ht
      have hfocus := focus_early (t := t + 1) (by omega)
      have hlang : t ∈ oracle.language (run oracle stream (t + 1)).focus := by
        show excluded _ t = false
        rcases hfocus with h | h
        · rw [h]
          rfl
        · rw [h]
          simp [excluded]
          omega
      have hsample : t ∉ sample stream (t + 1) := by
        rw [mem_sample_iff]
        rintro ⟨s, hs, hst⟩
        simp only [stream] at hst
        split_ifs at hst <;> omega
      have hused : t ∉ (run oracle stream t).used := by
        rw [mem_run_used_iff]
        rintro ⟨r, hr, hre⟩
        rw [ih r hr (by omega)] at hre
        omega
      have hle := output_minimal oracle stream t t ⟨hlang, hsample, hused⟩
      have hge : t ≤ output oracle stream t := by
        by_contra hlt
        have hlt' : output oracle stream t < t := by omega
        have hprior := output_mem_run_used oracle stream hlt'
        rw [ih _ hlt' (by omega)] at hprior
        exact (output_available oracle stream t).2.2 hprior
      omega

/-- The focus held at the start of rounds 11 to 14 (and the focus after
round 13). -/
theorem focus_late :
    (run oracle stream 11).focus = 6 ∧ (run oracle stream 12).focus = 5 ∧
      (run oracle stream 13).focus = 4 ∧ (run oracle stream 14).focus = 3 :=
  ⟨focus_of_skeleton skel11, focus_of_skeleton skel12, focus_of_skeleton skel13,
    focus_of_skeleton skel14⟩

/-- No output before round `t` equals the round-`t` announcement, for
`t = 11, ..., 14`. -/
theorem no_output_before {t : ℕ} (ht1 : 11 ≤ t) (ht2 : t ≤ 14) :
    ∀ r, r < t → output oracle stream r ≠ stream t := by
  intro r hr heq
  by_cases hr10 : r < 10
  · rw [output_early r hr10] at heq
    simp only [stream] at heq
    split_ifs at heq <;> omega
  · have hmem := output_mem_focus oracle stream r
    rw [heq] at hmem
    change excluded _ (stream t) = false at hmem
    obtain ⟨h11, h12, h13, h14⟩ := focus_late
    have hr' : r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 := by omega
    rcases hr' with rfl | rfl | rfl | rfl
    · rw [h11] at hmem
      interval_cases t <;> simp [excluded, stream] at hmem
    · rw [h12] at hmem
      interval_cases t <;> simp_all [excluded, stream]
    · rw [h13] at hmem
      interval_cases t <;> simp_all [excluded, stream]
    · rw [h14] at hmem
      interval_cases t
      simp_all [excluded, stream]

theorem switchLoss_of_round {t : ℕ} (ht1 : 11 ≤ t) (ht2 : t ≤ 14) :
    stream t ∈ SwitchLoss oracle stream := by
  refine ⟨⟨t, rfl, no_output_before ht1 ht2⟩, t, rfl, ?_, ?_⟩
  · rw [mem_sample_iff]
    rintro ⟨s, hs, hst⟩
    exact (Nat.ne_of_lt hs) (stream_injective hst)
  · show ¬ excluded _ (stream t) = false
    obtain ⟨h11, h12, h13, h14⟩ := focus_late
    interval_cases t
    · rw [h11]; decide
    · rw [h12]; decide
    · rw [h13]; decide
    · rw [h14]; decide

theorem switchLoss_values :
    ({10, 11, 12, 13} : Finset ℕ) ⊆ PatientScope.prefixFinset (SwitchLoss oracle stream) 14 := by
  classical
  intro x hx
  simp only [PatientScope.prefixFinset, Finset.mem_filter, Finset.mem_range]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, switchLoss_of_round (t := 14) (by norm_num) le_rfl⟩
  · exact ⟨by norm_num, switchLoss_of_round (t := 13) (by norm_num) (by norm_num)⟩
  · exact ⟨by norm_num, switchLoss_of_round (t := 12) (by norm_num) (by norm_num)⟩
  · exact ⟨by norm_num, switchLoss_of_round (t := 11) le_rfl (by norm_num)⟩

theorem four_le_prefixCount : 4 ≤ PatientScope.prefixCount (SwitchLoss oracle stream) 14 := by
  have h := Finset.card_le_card switchLoss_values
  simpa [PatientScope.prefixCount] using h

theorem logb_fourteen_lt_four : Real.logb 2 14 < 4 := by
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
  have h : (2 : ℝ) ^ (4 : ℝ) = 16 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [h]
  norm_num

theorem onModel : OnModel oracle stream := fun _ => ⟨0, consistent_iff.mpr fun _ _ => rfl⟩

end ChargingCounterexample

open ChargingCounterexample in
/-- Public v1, Lemma 3.13 is false for the public-v1 machine.  There is an
indexed family, a true language `K = L 0` that is critical and inside the
scope at every time, and a repetition-free presentation of `K` on which every
output is a fresh element of `K` from round 0 on, yet the prefix of the `14`
smallest values contains more previously unannounced switch losses than
`log₂ 14`. -/
theorem lemma_3_13_counterexample :
    ∃ (O : OracleFamily) (stream : ℕ → ℕ),
      Presents stream (O.language 0) ∧ Function.Injective stream ∧
      (∀ t, Critical O.language stream t 0 ∧ 0 < (run O stream t).scope) ∧
      (∀ t, output O stream t ∈ O.language 0 ∧
        (∀ s, s ≤ t → stream s ≠ output O stream t) ∧
        (∀ s, s < t → output O stream s ≠ output O stream t)) ∧
      ∃ n : ℕ, Real.logb 2 n < (PatientScope.prefixCount (SwitchLoss O stream) n : ℝ) := by
  refine ⟨oracle, ChargingCounterexample.stream, presents, stream_injective, ?_, ?_, 14, ?_⟩
  · intro t
    refine ⟨critical_iff.mpr ⟨fun _ _ => rfl, fun i hi _ x _ hx => ?_⟩, ?_⟩
    · have hi0 : i = 0 := by omega
      subst hi0
      exact absurd hx (by simp [excluded])
    · exact lt_of_le_of_lt (Nat.zero_le _) (run_isFocus oracle onModel t).1
  · intro t
    exact ⟨rfl, fun s hs => stream_ne_output oracle _ hs, fun s hs => output_ne_of_lt oracle _ hs⟩
  · have h4 : (4 : ℝ) ≤ (PatientScope.prefixCount (SwitchLoss oracle ChargingCounterexample.stream) 14 : ℝ) := by
      exact_mod_cast four_le_prefixCount
    have := logb_fourteen_lt_four
    push_cast
    linarith

end GenLimit.DenseGeneration.PublicV1
