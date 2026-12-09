import GenLimit.Paper44_StableCertifiableGeneration.Figure1
import GenLimit.Paper44_StableCertifiableGeneration.Proofs.MarkedDeletion
import GenLimit.Paper44_StableCertifiableGeneration.Proofs.LimitBridges
import GenLimit.Paper44_StableCertifiableGeneration.Proofs.Separations
import GenLimit.Paper27_FeedbackQueriesAndMistakes.Results.Overview

/-!
# Theorem 4.7: Figure 1 is exact

* Paths give implications: each of the six arrows is an implication, and the
  two notions of the query box are equivalent (Theorem 4.5).
* Every pair of boxes without a path is separated by one of six collections:
  `evenCoreClass` (uniform, not identifiable), `dyadicClass` (certifiable,
  not uniform), `coSingletonClass` (certifiable with queries, not
  certifiable), `markedDeletionClass` (stable and identifiable, not
  certifiable with queries), `coSingletonNatClass` (limit, not stable), and
  P27's countable-union class (limit with queries, not limit).
-/

namespace GenLimit.StableCertifiableGeneration

open Examples

/-- `{ℕ ∖ {i}}` has signed certifying witnesses: `P = ∅`, `N = {i}`. -/
theorem coSingletonClass_hasSignedCertifyingWitnesses :
    HasSignedCertifyingWitnesses coSingletonClass := by
  rintro K ⟨i, rfl⟩
  refine ⟨∅, {i}, by simp, ?_, ?_⟩
  · rw [Finset.coe_singleton, Set.disjoint_left]
    intro x hx hx'
    exact hx'.2 hx
  · refine (Set.Infinite.diff Set.infinite_univ (Set.finite_singleton i)).mono ?_
    intro x hx L hL
    obtain ⟨⟨j, rfl⟩, -, hd⟩ := hL
    refine ⟨trivial, ?_⟩
    intro hxj
    rw [Finset.coe_singleton, Set.disjoint_singleton_right] at hd
    have hxi : x ≠ i := hx.2
    have hij : i = j := by
      by_contra hne
      exact hd ⟨trivial, fun h => hne h⟩
    exact hxi (hxj.trans hij.symm)

/-- Reachability in Figure 1, computed by hand. -/
def FigureBox.reaches : FigureBox → FigureBox → Bool
  | .uniform, .identification => false
  | .uniform, _ => true
  | .certifiable, .uniform => false
  | .certifiable, .identification => false
  | .certifiable, _ => true
  | .certifiableWithQueries, .certifiableWithQueries => true
  | .certifiableWithQueries, .stable => true
  | .certifiableWithQueries, .limit => true
  | .certifiableWithQueries, .withQueries => true
  | .certifiableWithQueries, _ => false
  | .stable, .stable => true
  | .stable, .limit => true
  | .stable, .withQueries => true
  | .stable, _ => false
  | .limit, .limit => true
  | .limit, .withQueries => true
  | .limit, _ => false
  | .withQueries, .withQueries => true
  | .withQueries, _ => false
  | .identification, .identification => true
  | .identification, .stable => true
  | .identification, .limit => true
  | .identification, .withQueries => true
  | .identification, _ => false

theorem figurePath_iff_reaches (a b : FigureBox) : FigurePath a b ↔ a.reaches b = true := by
  have hrefl : ∀ a : FigureBox, a.reaches a = true := by intro a; cases a <;> rfl
  have hstep : ∀ a b c : FigureBox, a.reaches b = true → FigureArrow b c →
      a.reaches c = true := by
    intro a b c hab hbc
    cases hbc <;> cases a <;> first | rfl | (revert hab; decide)
  constructor
  · intro h
    induction h with
    | refl => exact hrefl _
    | tail _ hbc ih => exact hstep _ _ _ ih hbc
  · intro h
    cases a <;> cases b <;> first | (exfalso; revert h; decide) | skip
    all_goals
      unfold FigurePath
      first
        | exact Relation.ReflTransGen.refl
        | (apply Relation.ReflTransGen.single; constructor)
        | (apply Relation.ReflTransGen.tail (Relation.ReflTransGen.single (by constructor)); constructor)
        | (apply Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.single (by constructor)) (by constructor)); constructor)
        | (apply Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.single (by constructor)) (by constructor)) (by constructor)); constructor)
        | (apply Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.single (by constructor)) (by constructor)) (by constructor)) (by constructor)); constructor)

/-- The property attached to a box of Figure 1 (the query box uses limit with queries). -/
def BoxHolds {X : Type} (H : Set (Set X)) : FigureBox → Prop
  | .uniform => UniformlyGeneratable H
  | .certifiable => CertifiablyGeneratable H
  | .certifiableWithQueries => CertifiablyGeneratableWithQueries H
  | .stable => StablyGeneratable H
  | .limit => LimitGeneratable H
  | .withQueries => LimitGeneratableWithQueries H
  | .identification => IdentifiableInLimit H

theorem holds_to_box {X : Type} [Countable X] [Infinite X] {H : Set (Set X)}
    {A : GenerationNotion} (h : A.Holds H) : BoxHolds H A.box := by
  cases A
  · exact h
  · exact h
  · exact h
  · exact h
  · exact h
  · exact limitQ_of_stableQ h
  · exact h
  · exact h

theorem box_to_holds {X : Type} [Countable X] [Infinite X] {H : Set (Set X)}
    (hH : Generic.UUS H) {B : GenerationNotion} (h : BoxHolds H B.box) : B.Holds H := by
  cases B
  · exact h
  · exact h
  · exact h
  · exact h
  · exact h
  · exact ((stableQ_iff_limitQ_iff_innerCover hH).1.2) h
  · exact h
  · exact h

theorem boxHolds_arrow {X : Type} [Countable X] [Infinite X] {H : Set (Set X)}
    (hH : Generic.UUS H) {a b : FigureBox} (h : FigureArrow a b) (ha : BoxHolds H a) :
    BoxHolds H b := by
  cases h
  · exact certifiablyGeneratable_of_uniform hH ha
  · exact certQ_of_certifiable ha
  · exact stablyGeneratable_of_certQ hH ha
  · exact StablyGeneratable.limitGeneratable ha
  · exact limitQ_of_limit ha
  · exact stablyGeneratable_of_identifiable hH ha

/-- Along a path of Figure 1, the property of the source notion implies the
property of the target notion. -/
theorem holds_of_figurePath {X : Type} [Countable X] [Infinite X] {H : Set (Set X)}
    (hH : Generic.UUS H) {A B : GenerationNotion} (h : FigurePath A.box B.box)
    (hA : A.Holds H) : B.Holds H := by
  apply box_to_holds hH
  have := holds_to_box hA
  generalize A.box = a at h this
  generalize B.box = b at h
  induction h with
  | refl => exact this
  | tail _ hbc ih => exact boxHolds_arrow hH hbc ih

/-- If a class has a notion `S` and fails a notion `T`, then it separates every `A` reachable
from `S` and every `B` that reaches `T`. -/
theorem sep_gen {X : Type} [Countable X] [Infinite X] {H : Set (Set X)}
    (hH : Generic.UUS H) {S T A B : GenerationNotion} (hS : S.Holds H) (hT : ¬ T.Holds H)
    (hA : S.box.reaches A.box = true) (hB : B.box.reaches T.box = true) :
    A.Holds H ∧ ¬ B.Holds H := by
  refine ⟨holds_of_figurePath hH ((figurePath_iff_reaches _ _).2 hA) hS, fun hB' => hT ?_⟩
  exact holds_of_figurePath hH ((figurePath_iff_reaches _ _).2 hB) hB'

/-- Every pair of boxes not joined by a path is covered by one of the seven separating
(source, sink) pairs. -/
theorem separation_cover (A B : GenerationNotion) (h : A.box.reaches B.box = false) :
    (FigureBox.uniform.reaches A.box = true ∧ B.box.reaches .identification = true) ∨
    (FigureBox.certifiable.reaches A.box = true ∧ B.box.reaches .uniform = true) ∨
    (FigureBox.certifiableWithQueries.reaches A.box = true ∧ B.box.reaches .certifiable = true) ∨
    (FigureBox.stable.reaches A.box = true ∧ B.box.reaches .certifiableWithQueries = true) ∨
    (FigureBox.identification.reaches A.box = true ∧ B.box.reaches .certifiableWithQueries = true) ∨
    (FigureBox.limit.reaches A.box = true ∧ B.box.reaches .stable = true) ∨
    (FigureBox.withQueries.reaches A.box = true ∧ B.box.reaches .limit = true) := by
  revert h
  cases A <;> cases B <;> decide

/-- Every pair of notions without a path in Figure 1 is separated. -/
theorem exists_separation {A B : GenerationNotion} (h : ¬ FigurePath A.box B.box) :
    ∃ (X : Type) (_ : Countable X) (_ : Infinite X) (H : Set (Set X)),
      Generic.UUS H ∧ A.Holds H ∧ ¬ B.Holds H := by
  have hnot : A.box.reaches B.box = false := by
    rw [figurePath_iff_reaches] at h
    simpa using h
  rcases separation_cover A B hnot with c | c | c | c | c | c | c
  · exact ⟨ℕ, inferInstance, inferInstance, _, evenCoreClass_uus,
      sep_gen (S := .uniform) (T := .identification) evenCoreClass_uus
        ⟨0, evenCoreClass_uniformAt_zero⟩ evenCoreClass_not_identifiable c.1 c.2⟩
  · exact ⟨ℕ, inferInstance, inferInstance, _, dyadicClass_uus,
      sep_gen (S := .certifiable) (T := .uniform) dyadicClass_uus
        ⟨_, _, certifiable_of_witnesses dyadicClass_hasCertifyingWitnesses⟩
        dyadicClass_not_uniform c.1 c.2⟩
  · exact ⟨ℕ, inferInstance, inferInstance, _, coSingletonClass_uus,
      sep_gen (S := .certifiableWithQueries) (T := .certifiable) coSingletonClass_uus
        (certQ_of_signedWitnesses coSingletonClass_hasSignedCertifyingWitnesses)
        (fun h => coSingletonClass_not_hasCertifyingWitnesses
          (witnesses_of_certifiable coSingletonClass_uus h)) c.1 c.2⟩
  · exact ⟨ℕ ⊕ ℕ, inferInstance, inferInstance, _, markedDeletionClass_uus,
      sep_gen (S := .stable) (T := .certifiableWithQueries) markedDeletionClass_uus
        markedDeletionClass_stable markedDeletionClass_not_certQ c.1 c.2⟩
  · exact ⟨ℕ ⊕ ℕ, inferInstance, inferInstance, _, markedDeletionClass_uus,
      sep_gen (S := .identification) (T := .certifiableWithQueries) markedDeletionClass_uus
        markedDeletionClass_identifiable markedDeletionClass_not_certQ c.1 c.2⟩
  · exact ⟨ℕ, inferInstance, inferInstance, _, coSingletonNatClass_uus,
      sep_gen (S := .limit) (T := .stable) coSingletonNatClass_uus
        coSingletonNatClass_limit coSingletonNatClass_not_stable c.1 c.2⟩
  · obtain ⟨K, hK, hcov, hnl⟩ := (FeedbackQueries.Results.theorem_3_10
      (α := ℕ) (∅ : Set (Set ℕ)) (fun L hL => absurd hL (Set.notMem_empty L))).2.2.1
    refine ⟨_, inferInstance, inferInstance, K, hK, ?_⟩
    refine sep_gen (S := .limitWithQueries) (T := .limit) hK
      ((stableQ_iff_limitQ_iff_innerCover hK).2.2 hcov) ?_ c.1 c.2
    exact fun h => hnl ((limitGeneratable_iff_generatableInLimit_proof hK).1 h)

theorem figurePath_iff_implies (A B : GenerationNotion) :
    FigurePath A.box B.box ↔
      ∀ (X : Type) [Countable X] [Infinite X] (H : Set (Set X)),
        Generic.UUS H → A.Holds H → B.Holds H := by
  constructor
  · intro h X _ _ H hH hA
    exact holds_of_figurePath hH h hA
  · intro h
    by_contra hpath
    obtain ⟨X, _, _, H, hH, hA, hB⟩ := exists_separation hpath
    exact hB (h X H hH hA)

end GenLimit.StableCertifiableGeneration
