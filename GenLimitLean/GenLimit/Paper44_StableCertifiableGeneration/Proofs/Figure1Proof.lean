import GenLimit.Paper44_StableCertifiableGeneration.Figure1
import GenLimit.Paper44_StableCertifiableGeneration.Proofs.MarkedDeletion
import GenLimit.Paper44_StableCertifiableGeneration.Proofs.LimitBridges
import GenLimit.Paper44_StableCertifiableGeneration.Proofs.Separations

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
  sorry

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
  sorry

/-- Along a path of Figure 1, the property of the source notion implies the
property of the target notion. -/
theorem holds_of_figurePath {X : Type} [Countable X] [Infinite X] {H : Set (Set X)}
    (hH : Generic.UUS H) {A B : GenerationNotion} (h : FigurePath A.box B.box)
    (hA : A.Holds H) : B.Holds H := by
  sorry

/-- Every pair of notions without a path in Figure 1 is separated. -/
theorem exists_separation {A B : GenerationNotion} (h : ¬ FigurePath A.box B.box) :
    ∃ (X : Type) (_ : Countable X) (_ : Infinite X) (H : Set (Set X)),
      Generic.UUS H ∧ A.Holds H ∧ ¬ B.Holds H := by
  sorry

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
