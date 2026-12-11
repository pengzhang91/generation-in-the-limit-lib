import GenLimit.Paper39_DenseGeneration.Abstract.NormalizedMain
import GenLimit.Paper39_DenseGeneration.Partial
import GenLimit.Paper39_DenseGeneration.Partial.ExampleB1
import GenLimit.Paper39_DenseGeneration.Partial.Optimality
import GenLimit.Paper39_DenseGeneration.Patient.Fact313
import GenLimit.Paper39_DenseGeneration.Patient.Accuracy
import GenLimit.Paper39_DenseGeneration.Patient.BatchDensity
import GenLimit.Paper39_DenseGeneration.Recap.Schedule
import GenLimit.Paper39_DenseGeneration.Matching.UpperBound
import GenLimit.Paper39_DenseGeneration.Randomized.PatientBlocks
import GenLimit.Paper39_DenseGeneration.Randomized.SmallBlocks
import GenLimit.Paper39_DenseGeneration.Randomized.BlockMatching
import GenLimit.Paper39_DenseGeneration.MultiOrder.Density
import GenLimit.Paper39_DenseGeneration.MultiOrder.Pairing
import GenLimit.Paper39_DenseGeneration.MultiOrder.PatientCredit
import GenLimit.Paper39_DenseGeneration.Results.Overview
import GenLimit.Paper39_DenseGeneration.Results.PublicV1

/-!
# #39 Dense Generation: arXiv:2608.01320v2

Importing this module provides the semantic patient-scope algorithm, its
validity and target-relative lower-density Theorem 3.15 with its deterministic
optimality upper bound, the q-output and infinitely-often accuracy extensions,
the Section 3.1 recap and zero-density example, and the Appendix B extension
to partial enumeration (Lemma B.2 and Theorem B.3). The umbrella also
exports the finite Ranking guarantee and its sharp triangular upper bound,
the history-conditional block estimates, the randomized lower bounds (4.2–4.3),
the oblivious randomized upper bound (4.4), the optimal randomized batch rate (Remark 4.14),
the expected and multi-order density definitions, the low-crossing
partition theorem, the within-block paired estimates, the incomplete-block counts,
the small-block and focus bounds, the simultaneous deterministic and randomized guarantees of Theorems 5.2–5.3 and 5.9, and pathwise validity
of the fixed and variable single-order, paired and grouped machines. Criticality
follows the recursive definition in the paper.

The public-v1 additions (`PublicV1/`, `Results.PublicV1`) formalize the
public-v1 patient-scope machine, which uses KM criticality: Lemma 3.11,
Fact 3.12, a counterexample to Lemma 3.13, Example 3.17, Lemma 3.18 and
Theorem 5.2 for presentations with repetitions. They import the #01 Language
Generation criticality module (`GenLimit.Critical`) and the #12 first-occurrence
adapter; the v2 development imports neither.
-/
