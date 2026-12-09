import GenLimit.Paper44_StableCertifiableGeneration.Results.Supporting

/-!
# Paper 44: non-vacuity probes

Small facts, proved outright, checking that the paper-local definitions are
neither vacuous nor trivially satisfied, that the query timing matches the
paper, and that the `[Infinite X]` hypotheses in the results are needed.
-/

namespace GenLimit.StableCertifiableGeneration.Probes

open GenLimit.StableCertifiableGeneration

/-! ## A trivially generatable collection -/

/-- The constant generator with output `ℕ`. -/
def univGenerator : Generator ℕ where
  toFun _ := Set.univ
  infinite_toFun _ := Set.infinite_univ

/-- `{ℕ}` is certifiably generatable (certify immediately). -/
theorem certifiable_singleton_univ : CertifiablyGeneratable ({Set.univ} : Set (Set ℕ)) :=
  ⟨univGenerator, fun _ => true,
    fun _ _ L hL _ => by rw [Set.mem_singleton_iff.mp hL]; exact Set.subset_univ _,
    fun _ _ _ _ => ⟨0, rfl⟩⟩

/-- `{ℕ}` is stably generatable. -/
theorem stable_singleton_univ : StablyGeneratable ({Set.univ} : Set (Set ℕ)) :=
  ⟨univGenerator, fun K hK _ _ =>
    ⟨0, fun _ _ => ⟨rfl, by rw [Set.mem_singleton_iff.mp hK]; exact Set.subset_univ _⟩⟩⟩

/-- `{ℕ}` is generatable in the limit. -/
theorem limit_singleton_univ : LimitGeneratable ({Set.univ} : Set (Set ℕ)) :=
  ⟨univGenerator, fun K hK _ _ =>
    ⟨0, fun _ _ => by rw [Set.mem_singleton_iff.mp hK]; exact Set.subset_univ _⟩⟩

/-- `{ℕ}` satisfies the witness conditions of Theorem 3.4 with empty witnesses. -/
theorem stableWitness_singleton_univ :
    IsStableWitnessAssignment ({Set.univ} : Set (Set ℕ)) (fun _ => ∅) := by
  refine ⟨fun _ _ => by simp, fun L _ => ?_, fun _ _ _ _ _ _ => rfl⟩
  have hcore : Generic.subclassCore {L' | L' ∈ ({Set.univ} : Set (Set ℕ)) ∧
      (∅ : Finset ℕ) = ∅} = Set.univ := by
    ext x
    simp [Generic.subclassCore]
  rw [hcore]
  exact Set.infinite_univ

/-! ## Uniform generation is not trivial -/

/-- The even numbers, enumerated by `n ↦ 2n`. -/
theorem isEnumeration_evens :
    IsEnumeration (fun n => 2 * n) {m : ℕ | Even m} := by
  refine ⟨fun a b h => by simpa using h, ?_⟩
  ext m
  simp only [Set.mem_range, Set.mem_setOf_eq]
  constructor
  · rintro ⟨n, rfl⟩
    exact even_two_mul n
  · rintro ⟨k, rfl⟩
    exact ⟨k, by ring⟩

/-- The odd numbers, enumerated by `n ↦ 2n + 1`. -/
theorem isEnumeration_odds :
    IsEnumeration (fun n => 2 * n + 1) {m : ℕ | Odd m} := by
  refine ⟨fun a b h => by simpa using h, ?_⟩
  ext m
  simp only [Set.mem_range, Set.mem_setOf_eq]
  constructor
  · rintro ⟨n, rfl⟩
    exact odd_two_mul_add_one n
  · rintro ⟨k, rfl⟩
    exact ⟨k, rfl⟩

/-- `{evens, odds}` is not `0`-uniformly generatable: the output on the empty
sequence would lie in the empty intersection. -/
theorem not_uniformAt_zero_evens_odds :
    ¬ UniformlyGeneratableAt ({{m : ℕ | Even m}, {m : ℕ | Odd m}} : Set (Set ℕ)) 0 := by
  rintro ⟨G, hG⟩
  have hE := hG _ (by simp) _ isEnumeration_evens 0 le_rfl
  have hO := hG _ (by simp) _ isEnumeration_odds 0 le_rfl
  simp only [textPrefix, List.range_zero, List.map_nil] at hE hO
  obtain ⟨x, hx⟩ := (G.infinite_toFun []).nonempty
  exact (Nat.not_even_iff_odd.mpr (hO hx)) (hE hx)

/-! ## The `[Infinite X]` hypotheses are needed -/

/-- Over a finite domain there is no generator at all (`B_X` is empty). -/
theorem isEmpty_generator_unit : IsEmpty (Generator Unit) :=
  ⟨fun G => G.infinite_toFun [] (Set.toFinite _)⟩

/-- Over `Unit`, the empty collection satisfies the right side of Theorem 3.4
but is not stably generatable: Theorem 3.4 needs `[Infinite X]`. -/
theorem theorem_3_4_needs_infinite_domain :
    (∃ T : Set Unit → Finset Unit, IsStableWitnessAssignment (∅ : Set (Set Unit)) T) ∧
      ¬ StablyGeneratable (∅ : Set (Set Unit)) := by
  refine ⟨⟨fun _ => ∅, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim⟩, ?_⟩
  rintro ⟨G, _⟩
  exact isEmpty_generator_unit.false G

/-- Over `Unit`, the empty collection is identifiable (Definition 2.3 with
codomain `Set X`) but not stably generatable, so the arrow
identification → stable of Figure 1 needs an infinite domain. -/
theorem identification_not_stable_over_unit :
    IdentifiableInLimit (∅ : Set (Set Unit)) ∧ ¬ StablyGeneratable (∅ : Set (Set Unit)) :=
  ⟨⟨fun _ => ∅, fun _ h => h.elim⟩, theorem_3_4_needs_infinite_domain.2⟩

/-! ## Teaching dimensions -/

/-- `GTD {ℕ} = 0`: the empty set teaches the constant generator. -/
theorem gtd_singleton_univ : GTD ({Set.univ} : Set (Set ℕ)) = 0 := by
  refine le_antisymm ?_ bot_le
  refine iInf_le_of_le univGenerator (iSup₂_le fun K hK => ?_)
  rw [Set.mem_singleton_iff.mp hK]
  exact iInf₂_le_of_le ∅ ⟨by simp, fun _ _ _ => subset_rfl⟩ (by simp)

/-- `CGTD {ℕ} = 0`. -/
theorem cgtd_singleton_univ : CGTD ({Set.univ} : Set (Set ℕ)) = 0 := by
  refine le_antisymm (iSup₂_le fun K hK => ?_) bot_le
  rw [Set.mem_singleton_iff.mp hK]
  refine iInf₂_le_of_le ∅ ⟨by simp, ?_⟩ (by simp)
  have hcore : Generic.commonCore ({Set.univ} : Set (Set ℕ)) ∅ = Set.univ := by
    ext x
    simp [Generic.commonCore, Generic.versionSpace]
  rw [hcore]
  exact Set.infinite_univ

/-! ## Query timing -/

/-- In round `1` the generator has seen the first example and no answer, and
the first answer is the membership of its first query in the target. -/
theorem answers_one (Q : QueryFeedbackGenerator ℕ) (K : Set ℕ) (e : ℕ → ℕ) :
    answers Q K e 1 = [FeedbackQueries.membershipAnswer K (Q.query [e 0] [])] := by
  simp [answers, QueryFeedbackGenerator.policy, FeedbackQueries.sourceQueryFeedback]

/-- The reconstructed first query is the query asked in round `1`. -/
theorem queriesOf_one (Q : QueryFeedbackGenerator ℕ) (σ : List ℕ) (a : Bool) :
    queriesOf Q σ [a] = [Q.query (σ.take 1) []] := by
  simp [queriesOf]

/-- `{ℕ}` is certifiably generatable with query feedback. -/
theorem certifiableWithQueries_singleton_univ :
    CertifiablyGeneratableWithQueries ({Set.univ} : Set (Set ℕ)) := by
  refine ⟨⟨fun _ _ => 0, fun _ _ => Set.univ, fun _ _ => Set.infinite_univ⟩,
    fun _ _ => true, ?_, fun _ _ _ _ => ⟨0, rfl⟩⟩
  intro K _ e _ n _ x _ L hL
  rw [Set.mem_singleton_iff.mp hL.1]
  trivial

/-! ## Figure 1 -/

/-- Uniform generation reaches the query box along the top row of Figure 1. -/
theorem figurePath_uniform_withQueries :
    FigurePath FigureBox.uniform FigureBox.withQueries :=
  Relation.ReflTransGen.single FigureArrow.uniform_certifiable
    |>.tail FigureArrow.certifiable_certifiableWithQueries
    |>.tail FigureArrow.certifiableWithQueries_stable
    |>.tail FigureArrow.stable_limit
    |>.tail FigureArrow.limit_withQueries

/-- No arrow leaves the query box. -/
theorem no_arrow_from_withQueries (B : FigureBox) :
    ¬ FigureArrow FigureBox.withQueries B := by
  intro h
  cases h

end GenLimit.StableCertifiableGeneration.Probes
