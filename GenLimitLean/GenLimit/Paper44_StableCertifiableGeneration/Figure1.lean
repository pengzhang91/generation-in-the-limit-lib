import GenLimit.Paper44_StableCertifiableGeneration.QueryFeedback
import Mathlib.Logic.Relation

/-!
# Figure 1: the hierarchy of generation notions (p. 9)

Figure 1 has seven boxes and six arrows:

```
uniform → certifiable → certifiable with QF → stable → limit → [stable with queries = limit with queries]
                                                ↑
                                         identification
```

One box carries two notions, stable generation with query feedback and
generation in the limit with query feedback (Theorem 4.5 says they agree).
A *path* is a finite chain of arrows, including the empty chain.
-/

namespace GenLimit.StableCertifiableGeneration

universe u

/-- The seven boxes of Figure 1. -/
inductive FigureBox
  | uniform
  | certifiable
  | certifiableWithQueries
  | stable
  | limit
  | withQueries
  | identification
  deriving DecidableEq

/-- The six arrows of Figure 1. -/
inductive FigureArrow : FigureBox → FigureBox → Prop
  | uniform_certifiable : FigureArrow .uniform .certifiable
  | certifiable_certifiableWithQueries :
      FigureArrow .certifiable .certifiableWithQueries
  | certifiableWithQueries_stable : FigureArrow .certifiableWithQueries .stable
  | stable_limit : FigureArrow .stable .limit
  | limit_withQueries : FigureArrow .limit .withQueries
  | identification_stable : FigureArrow .identification .stable

/-- A directed path in Figure 1 (possibly of length zero). -/
def FigurePath : FigureBox → FigureBox → Prop :=
  Relation.ReflTransGen FigureArrow

/-- The eight notions named in Figure 1. -/
inductive GenerationNotion
  | uniform
  | certifiable
  | certifiableWithQueries
  | stable
  | limit
  | stableWithQueries
  | limitWithQueries
  | identification
  deriving DecidableEq

/-- The box of Figure 1 in which a notion appears. -/
def GenerationNotion.box : GenerationNotion → FigureBox
  | .uniform => .uniform
  | .certifiable => .certifiable
  | .certifiableWithQueries => .certifiableWithQueries
  | .stable => .stable
  | .limit => .limit
  | .stableWithQueries => .withQueries
  | .limitWithQueries => .withQueries
  | .identification => .identification

/-- A collection "has a generator/learner of type `A`". -/
def GenerationNotion.Holds (A : GenerationNotion) {X : Type u}
    (H : Set (Set X)) : Prop :=
  match A with
  | .uniform => UniformlyGeneratable H
  | .certifiable => CertifiablyGeneratable H
  | .certifiableWithQueries => CertifiablyGeneratableWithQueries H
  | .stable => StablyGeneratable H
  | .limit => LimitGeneratable H
  | .stableWithQueries => StablyGeneratableWithQueries H
  | .limitWithQueries => LimitGeneratableWithQueries H
  | .identification => IdentifiableInLimit H

end GenLimit.StableCertifiableGeneration
