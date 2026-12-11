import GenLimit.Paper23_BanachDensityTopologyAndGeometry.WindowObstructionCheck
import GenLimit.Paper39_DenseGeneration.Patient.FocusCongruence
import GenLimit.Core.Text

/-! The semantic patient-scope machine of #39 as a finite-history
generator. Its round-`t` output depends only on the first `t+1` inputs, so
it is the output of a map from finite input lists. Every countable family
of infinite languages carries a membership oracle by classical choice.
This is used for the target-rank counterexample to P23 Theorem 4.1. -/
namespace GenLimit.KleinbergWei.Banach.PatientHistory

open Set PatientMachine
open scoped Classical ENNReal
noncomputable section

private theorem sample_congr {s s' : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, s i = s' i) :
    sample s n = sample s' n :=
  Finset.image_congr fun i hi => h i (Finset.mem_range.mp hi)

private theorem consistent_congr (C : LanguageFamily) {s s' : ℕ → ℕ} {n : ℕ}
    (h : ∀ i < n, s i = s' i) : Consistent C s n = Consistent C s' n := by
  funext i
  simp only [Consistent, sample_congr h]

/-- One round of the machine reads only the inputs through that round. -/
theorem processRound_congr (O : OracleFamily) {s s' : ℕ → ℕ} {u : ℕ} (X : State)
    (h : ∀ i ≤ u, s i = s' i) : processRound O s u X = processRound O s' u X := by
  have below : ∀ i < u+1, s i = s' i := fun i hi => h i (by omega)
  have hd : PatientMachine.decide O.language s u X = PatientMachine.decide O.language s' u X :=
    decide_congr (consistent_congr _ fun i hi => h i (by omega)) (consistent_congr _ below)
      (fun _ _ => Iff.rfl) ⟨rfl,rfl,rfl,rfl⟩
  have avail (f x : ℕ) :
      Available O.language s (u+1) X.used f x ↔ Available O.language s' (u+1) X.used f x := by
    simp only [Available, sample_congr below]
  have hl (f : ℕ) : leastAvailable O.language O.infinite' s (u+1) X.used f =
      leastAvailable O.language O.infinite' s' (u+1) X.used f :=
    le_antisymm
      (leastAvailable_minimal _ _ _ _ _ _ _ ((avail f _).2 (leastAvailable_spec _ _ _ _ _ _)))
      (leastAvailable_minimal _ _ _ _ _ _ _ ((avail f _).1 (leastAvailable_spec _ _ _ _ _ _)))
  unfold processRound
  simp only [hd, hl]

/-- The state after `t` rounds depends only on the first `t` inputs. -/
theorem run_congr (O : OracleFamily) {s s' : ℕ → ℕ} {t : ℕ} (h : ∀ i < t, s i = s' i) :
    run O s t = run O s' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_succ, run_succ, ih fun i hi => h i (by omega)]
    exact processRound_congr O _ fun i hi => h i (by omega)

/-- The round-`t` output depends only on the inputs at times `0, …, t`. -/
theorem output_congr (O : OracleFamily) {s s' : ℕ → ℕ} {t : ℕ} (h : ∀ i ≤ t, s i = s' i) :
    output O s t = output O s' t := by
  unfold output
  rw [run_congr O fun i hi => h i (by omega)]

/-- The patient-scope machine as a map from finite input lists. -/
def generator (O : OracleFamily) (p : List ℕ) : ℕ :=
  output O (fun i => p.getD i 0) (p.length - 1)

theorem generator_textPrefix (O : OracleFamily) (s : ℕ → ℕ) (t : ℕ) :
    generator O (textPrefix s (t+1)) = output O s t := by
  unfold generator
  rw [textPrefix_length, Nat.add_sub_cancel]
  apply output_congr
  intro i hi
  simp [textPrefix, List.getD_eq_getElem?_getD, show i < t+1 by omega]

/-- A membership oracle for an indexed family of infinite languages,
chosen classically. -/
def oracle (L : LanguageFamily) (inf : ∀ i, (L i).Infinite) : OracleFamily where
  language := L
  infinite' := inf
  query i u := decide (u ∈ L i)
  query_spec i u := by simp

/-- Every nonempty countable family of infinite languages has one
finite-history generator valid on every presentation of every member, and
whose rank-window density for the bound `1+⌊k/8⌋` is at least `1/8` on every
member and every presentation, including presentations with repetitions. -/
theorem rank_windows (C : Set (Set ℕ)) (count : C.Countable) (inf : ∀ K ∈ C, K.Infinite) :
    ∃ A : List ℕ → ℕ, ∀ K ∈ C, ∀ s : ℕ → ℕ, range s = K →
      (∃ T, ∀ t ≥ T, A (textPrefix s (t+1)) ∈ K ∧ ∀ i ≤ t, s i ≠ A (textPrefix s (t+1))) ∧
      ∀ hK : K.Infinite, ENNReal.ofReal (1/8) ≤ lowerWindowDensity linearWindow
        ((OrderedLanguage.increasing K hK).rankSet (range fun t => A (textPrefix s (t+1)))) := by
  rcases C.eq_empty_or_nonempty with empty | nonempty
  · exact ⟨fun _ => 0, by simp [empty]⟩
  obtain ⟨L, rfl⟩ := count.exists_eq_range nonempty
  let O := oracle L fun i => inf _ (mem_range_self i)
  refine ⟨generator O, ?_⟩
  rintro _ ⟨z, rfl⟩ s pres
  have outputs : (fun t => generator O (textPrefix s (t+1))) = output O s :=
    funext (generator_textPrefix O s)
  have presents : Presents s (O.language z) := pres
  obtain ⟨⟨T, valid⟩, -⟩ := patientScope_generation_and_lowerDensity O s presents
  refine ⟨⟨T, fun t ht => ?_⟩, fun hK => ?_⟩
  · rw [generator_textPrefix]
    exact ⟨(valid t ht).1, (valid t ht).2.1⟩
  · rw [outputs]
    exact patient_rank_windows O s presents

end
end GenLimit.KleinbergWei.Banach.PatientHistory
