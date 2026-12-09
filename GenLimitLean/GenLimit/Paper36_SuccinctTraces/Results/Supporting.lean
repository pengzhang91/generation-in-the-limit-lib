import GenLimit.Paper36_SuccinctTraces.Bridges
import GenLimit.Paper36_SuccinctTraces.Proofs.LeastIndex
import GenLimit.Paper36_SuccinctTraces.Proofs.RobustColoring
import GenLimit.Paper36_SuccinctTraces.Proofs.StateColorings
import GenLimit.Paper36_SuccinctTraces.Proofs.AcceptReject
import GenLimit.Paper36_SuccinctTraces.Proofs.Proposition8
import GenLimit.Paper36_SuccinctTraces.Proofs.Lemma14
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.FinCases

/-!
# Succinct traces: supporting results

* Basic facts on traces and prefixes.
* Both directions of Theorem 1, obtained from the P00A bridge; Remark 10.
* The Coloring Lemma's construction: Observation 7, the palette bound
  (p. 9), and the explicit, collection-independent form of Lemma 2; the
  collection-independent form of Theorem 3 (Conclusion, pp. 13–14).
* Section 2: reject-extendability (Proposition 6), Example 1's facts, the
  cofinite collection, one color versus two (p. 5), finite collections (p. 10).
* Section 3.1: Observation 11, the palette bound (12), the explicit form of
  Lemma 9, the sufficient condition for corrupted traces (p. 10) and the
  resulting identification (p. 11).
* Section 4 and Appendix B: the trace coloring is a state coloring (p. 11),
  the explicit form of Lemma 4 and its lower-bound witness, Appendix B.1
  (corrected), Lemma 14, and Proposition 8's witness.
* A cross-paper consequence for Gold's superfinite classes (P00).
-/

namespace GenLimit.SuccinctTraces.Results

open GenLimit.SuccinctTraces GenLimit.SuccinctTraces.Bridges GenLimit.Generic

variable {σ P : Type}

/-! ## Traces and prefixes -/

/-- A color trace has one color per prefix: `|x| + 1` colors. -/
theorem trace_length (c : List σ → P) (x : List σ) :
    (trace c x).length = x.length + 1 := by
  simp [trace, List.length_inits]

/-- `Pref` is monotone in the language. -/
theorem pref_mono {L L' : Set (List σ)} (h : L ⊆ L') : Pref L ⊆ Pref L' := by
  rintro x ⟨t, ht⟩
  exact ⟨t, h ht⟩

/-- Every member of `L` is in `Pref(L)`. -/
theorem subset_pref (L : Set (List σ)) : L ⊆ Pref L := by
  intro x hx
  exact ⟨[], by simpa using hx⟩

/-! ## Theorem 1 through the annotated family (P00A) -/

/-- The "if" direction of Theorem 1 (pp. 15–16). No countability is needed. -/
theorem identifiable_of_traceTellTaleCondition (F : Generic.LanguageFamily (List σ))
    (c : ColoringScheme σ P) (h : TraceTellTaleCondition F c) :
    IdentifiableWithTraces F c :=
  (identifiableWithTraces_iff_semanticallyInferrable F c).mpr
    (Angluin.semanticallyInferrable_of_conditionTwo _
      ((traceTellTaleCondition_iff_conditionTwo F c).mp h))

/-- The "only if" direction of Theorem 1 (p. 16), for a finite alphabet and a
finite palette. -/
theorem traceTellTaleCondition_of_identifiable [Finite σ] [Finite P]
    (F : Generic.LanguageFamily (List σ)) (c : ColoringScheme σ P)
    (h : IdentifiableWithTraces F c) : TraceTellTaleCondition F c :=
  (traceTellTaleCondition_iff_conditionTwo F c).mpr
    (Angluin.conditionTwo_of_semanticallyIdentifiable _
      ((identifiableWithTraces_iff_semanticallyInferrable F c).mp h))

/-- Theorem 1's condition implies Remark 10's weaker condition. -/
theorem traceTellTaleCondition_later (F : Generic.LanguageFamily (List σ))
    (c : ColoringScheme σ P) (h : TraceTellTaleCondition F c) :
    LaterTraceTellTaleCondition F c := by
  intro j
  obtain ⟨T, hT, hT'⟩ := h j
  exact ⟨T, hT, fun i _ hij => hT' i hij⟩

/-- Remark 10 (p. 16): the weaker, index-ordered condition already suffices for
the algorithm of Theorem 1. -/
theorem remark_10 (F : Generic.LanguageFamily (List σ)) (c : ColoringScheme σ P)
    (h : LaterTraceTellTaleCondition F c) : IdentifiableWithTraces F c :=
  identifiable_of_laterCondition F c h

/-- A learner for traces from a one-color palette ignores the traces, so it
works with any other coloring. -/
theorem identifiableWithTraces_of_subsingleton {Q : Type} [Subsingleton P]
    (F : Generic.LanguageFamily (List σ)) (c : ColoringScheme σ P) (c' : ColoringScheme σ Q)
    (h : IdentifiableWithTraces F c) : IdentifiableWithTraces F c' := by
  obtain ⟨A, hA⟩ := h
  refine ⟨fun hist => A (hist.map (fun p => annotate (c Set.univ) p.1)), fun z x hx => ?_⟩
  obtain ⟨T, hT⟩ := hA z x hx
  refine ⟨T, fun t ht => ?_⟩
  have hc : c Set.univ = c (F z) := funext fun _ => Subsingleton.elim _ _
  have e : (textPrefix (annotatedStream (c' (F z)) x) t).map
      (fun p => annotate (c Set.univ) p.1) = textPrefix (annotatedStream (c (F z)) x) t := by
    simp [textPrefix, annotatedStream, annotate, hc, Function.comp_def]
  simp only [e]
  exact hT t ht

/-! ## The Coloring Lemma (Section 3) -/

/-- Observation 7 (p. 9): `IsAccept`, `NextLive` and the color are monotone in
the language. -/
theorem observation_7 [Finite σ] {L L' : Set (List σ)} (h : L ⊆ L') (x : List σ) :
    isAccept L x ≤ isAccept L' x ∧ nextLive L x ≤ nextLive L' x ∧
      paperColorValue L x ≤ paperColorValue L' x :=
  ⟨isAccept_mono h x, nextLive_mono h x, paperColorValue_mono h x⟩

/-- The palette of Lemma 2 (p. 9): every color lies in `{1, …, k + 1}`. -/
theorem paperColorValue_bounds [Fintype σ] (L : Set (List σ)) (x : List σ) :
    1 ≤ paperColorValue L x ∧ paperColorValue L x ≤ Fintype.card σ + 1 :=
  ⟨one_le_paperColorValue L x, paperColorValue_le L x⟩

/-- Lemma 2, explicit form (pp. 9–10): the coloring `paperColoring`, which
depends on the language only, distinguishes every nonempty `L` from every
strict superset. -/
theorem lemma_2_explicit [Fintype σ] {L L' : Set (List σ)} (hL : L.Nonempty) (h : L ⊂ L') :
    ∃ x ∈ L, trace (paperColoring L) x ≠ trace (paperColoring L') x :=
  paperColoring_distinguishes hL h

/-- Theorem 3 with one collection-independent coloring (Conclusion, pp. 13–14):
`paperColoring` makes every countable collection identifiable. Empty languages
are allowed (they are never presented and are excluded by a one-element
tell-tale). -/
theorem theorem_3_uniform [Fintype σ] (F : Generic.LanguageFamily (List σ)) :
    IdentifiableWithTraces F paperColoring := by
  classical
  apply identifiable_of_traceTellTaleCondition
  intro i
  by_cases hi : (F i).Nonempty
  · obtain ⟨a, ha⟩ := hi
    refine ⟨{a}, by simpa using ha, fun j hji => ?_⟩
    by_cases hj : (F j).Nonempty
    · exact Or.inr (lemma_2_explicit hj hji)
    · left
      intro hsub
      exact hj ⟨a, hsub (by simp)⟩
  · refine ⟨∅, by simp, fun j hji => ?_⟩
    obtain ⟨b, hb, -⟩ := Set.exists_of_ssubset hji
    exact absurd ⟨b, hb⟩ hi

/-! ## Section 2: accept-reject coloring, Example 1, cofinite collection -/

/-- Proposition 6's mechanism (pp. 7–8): for reject-extendable languages, the
accept-reject coloring satisfies Theorem 1's condition with empty tell-tales. -/
theorem rejectExtendable_traceTellTaleCondition (F : Generic.LanguageFamily (List σ))
    (hF : ∀ i, RejectExtendable (F i)) : TraceTellTaleCondition F acceptReject :=
  fun _ => ⟨∅, by simp, fun j hji => Or.inr (acceptReject_trace_ne (hF j) hji)⟩

/-- Example 1 (p. 8): every `L_i` is prefix-closed. -/
theorem exampleOne_prefixClosed (i : ℕ) {x w : List Bool} (hx : x ∈ exampleOneFamily i)
    (hw : w <+: x) : w ∈ exampleOneFamily i := by
  cases i with
  | zero => trivial
  | succ i => exact fun hp => hx (hp.trans hw)

/-- Example 1 (p. 8): under the accept-reject coloring every string of `L_i`
has the constant trace `(1, …, 1)`. -/
theorem exampleOne_trace (i : ℕ) {x : List Bool} (hx : x ∈ exampleOneFamily i) :
    trace (acceptReject (exampleOneFamily i)) x = List.replicate (x.length + 1) true :=
  trace_acceptReject_of_prefixClosed (fun _ hy _ hw => exampleOne_prefixClosed i hy hw) hx

/-- Example 1 (p. 8): `L_i ⊊ L_{i+1}` and `L_i ⊊ L_∞` for `i ≥ 1`, and
`⋃ L_i = L_∞`. -/
theorem exampleOne_chain :
    (∀ i, exampleOneFamily (i + 1) ⊂ exampleOneFamily (i + 2)) ∧
      (∀ i, exampleOneFamily (i + 1) ⊂ exampleOneFamily 0) ∧
      (⋃ i, exampleOneFamily (i + 1)) = exampleOneFamily 0 :=
  ⟨exampleOneFamily_succ_ssubset, exampleOneFamily_succ_ssubset_zero, exampleOneFamily_iUnion⟩

/-- Example 1's languages are regular and infinite. -/
theorem exampleOne_regular_infinite (i : ℕ) :
    Language.IsRegular (exampleOneFamily i) ∧ (exampleOneFamily i).Infinite :=
  ⟨exampleOneFamily_regular i, exampleOneFamily_infinite i⟩

/-- Example 1's collection violates Theorem 1's condition at `L_∞` under the
accept-reject coloring. -/
theorem exampleOne_condition_fails : ¬ TraceTellTaleCondition exampleOneFamily acceptReject :=
  exampleOne_not_traceTellTaleCondition

/-- Example 1's conclusion, through the "only if" direction of Theorem 1. -/
theorem exampleOne_not_identifiable : ¬ IdentifiableWithTraces exampleOneFamily acceptReject :=
  fun h => exampleOne_condition_fails (traceTellTaleCondition_of_identifiable _ _ h)

/-- The remark after Theorem 5 (p. 5): two colors are optimal for collections of
infinite regular languages; with one color (no trace information) Example 1's
collection is not identifiable. -/
theorem two_colors_optimal_regular :
    ∃ F : Generic.LanguageFamily (List Bool), (∀ i, Language.IsRegular (F i)) ∧
      (∀ i, (F i).Infinite) ∧ ∀ c : ColoringScheme Bool Unit, ¬ IdentifiableWithTraces F c :=
  ⟨exampleOneFamily, fun i => (exampleOne_regular_infinite i).1,
    fun i => (exampleOne_regular_infinite i).2,
    fun c h => exampleOne_not_identifiable (identifiableWithTraces_of_subsingleton _ c _ h)⟩

/-- Over a nonempty alphabet every cofinite language is reject-extendable
(p. 7). -/
theorem cofinite_rejectExtendable [Nonempty σ] :
    ∀ L ∈ cofiniteCollection σ, RejectExtendable L :=
  fun _ hL => rejectExtendable_of_mem_cofinite hL

/-- Section 2 (p. 7): the cofinite collection is identifiable with the two-color
accept-reject coloring, although it is not `k`-list identifiable for any `k`
(`Bridges.cofinite_not_listIdentifiable`). -/
theorem cofinite_identifiable_acceptReject [Nonempty σ] (F : Generic.LanguageFamily (List σ))
    (hF : Set.range F = cofiniteCollection σ) : IdentifiableWithTraces F acceptReject :=
  identifiable_of_traceTellTaleCondition F _
    (rejectExtendable_traceTellTaleCondition F fun i =>
      cofinite_rejectExtendable (F i) (hF ▸ Set.mem_range_self i))

/-- The remark after Proposition 8 (p. 10, citing Angluin 1980): a finite
collection is identifiable without any trace information. -/
theorem finite_identifiable_oneColor (F : Generic.LanguageFamily (List σ))
    (hF : (Set.range F).Finite) (c : ColoringScheme σ Unit) : IdentifiableWithTraces F c :=
  identifiable_of_traceTellTaleCondition F c (traceTellTaleCondition_of_finite_range F hF c)

/-! ## Section 3.1: corrupted traces -/

/-- Observation 11 (p. 18): the quantities of equations (8)–(11) and the color
(13) are monotone in the language. -/
theorem observation_11 [Fintype σ] (ℓ : ℕ) {L L' : Set (List σ)} (h : L ⊆ L') (x : List σ) :
    robustIsAccept ℓ L x ≤ robustIsAccept ℓ L' x ∧ robustNextLive ℓ L x ≤ robustNextLive ℓ L' x ∧
      shortAccept ℓ L ≤ shortAccept ℓ L' ∧ shortPrefix ℓ L ≤ shortPrefix ℓ L' ∧
      robustColorValue ℓ L x ≤ robustColorValue ℓ L' x :=
  ⟨robustIsAccept_mono ℓ h x, robustNextLive_mono ℓ h x, shortAccept_mono ℓ h,
    shortPrefix_mono ℓ h, robustColorValue_mono ℓ h x⟩

/-- Equation (12) and the line after (13) (p. 17): every robust color lies in
`{1, …, max(8ℓ + 4, 8k^{2ℓ+1})}`. -/
theorem robustColorValue_bounds [Fintype σ] (ℓ : ℕ) (hℓ : 0 < ℓ) (L : Set (List σ))
    (x : List σ) :
    1 ≤ robustColorValue ℓ L x ∧
      robustColorValue ℓ L x ≤ robustPaletteSize ℓ (Fintype.card σ) :=
  ⟨one_le_robustColorValue ℓ L x, robustColorValue_le ℓ hℓ L x⟩

/-- Lemma 9, explicit form (pp. 17–18). -/
theorem lemma_9_explicit [Fintype σ] (ℓ : ℕ) (hℓ : 0 < ℓ) {L L' : Set (List σ)}
    (hL : L.Nonempty) (h : L ⊂ L') (hlong : ∃ x ∈ L, 2 * ℓ ≤ x.length) :
    ∃ x ∈ L, 2 * ℓ < traceDist (trace (robustColoring ℓ L) x) (trace (robustColoring ℓ L') x) :=
  robustColoring_distinguishes ℓ hℓ hL h hlong

/-- The sufficient condition of Section 3.1 (p. 10): finite tell-tales plus
trace distance more than `2ℓ` give identification from `ℓ`-corrupted traces. -/
theorem corrupted_sufficient (ℓ : ℕ) (F : Generic.LanguageFamily (List σ))
    (c : ColoringScheme σ P) (h : CorruptedTraceTellTaleCondition ℓ F c) :
    IdentifiableWithCorruptedTraces ℓ F c :=
  corruptedIdentifiable_of_condition ℓ F c h

/-- Section 3.1 (p. 11, "this will guarantee identifiability"): with the
palette of Lemma 9, every countable collection is identifiable from traces with
at most `ℓ` corruptions. Sublanguages without a string of length `2ℓ` are
finite and are excluded by the tell-tale. -/
theorem corrupted_identification [Fintype σ] (ℓ : ℕ) (hℓ : 0 < ℓ)
    (F : Generic.LanguageFamily (List σ)) :
    IdentifiableWithCorruptedTraces ℓ F (robustColoring ℓ) :=
  corrupted_sufficient ℓ F _ (robustColoring_corruptedCondition ℓ hℓ F)

/-! ## Section 4 and Appendix B: state colorings -/

/-- Lemma 4's proof (pp. 11–12): the state coloring (7) at the state reached by
`w` equals the trace coloring (6) of `L(M)` at `w`. -/
theorem paperStateColoring_eval [Fintype σ] (M : FinDFA σ) (w : List σ) :
    paperStateColoring M (M.dfa.eval w) = paperColoring M.language w :=
  paperStateColoring_eval' M w

/-- Section 4 (p. 11): for any DFA recognizing `L`, strings reaching the same
state get the same color under (6). -/
theorem paperColoring_eq_of_eval_eq [Fintype σ] (M : FinDFA σ) {w w' : List σ}
    (h : M.dfa.eval w = M.dfa.eval w') :
    paperColoring M.language w = paperColoring M.language w' := by
  rw [← paperStateColoring_eval, ← paperStateColoring_eval, h]

/-- The state color trace under (7) is the color trace under (6). -/
theorem stateTrace_paperStateColoring [Fintype σ] (M : FinDFA σ) (x : List σ) :
    M.stateTrace (paperStateColoring M) x = trace (paperColoring M.language) x := by
  simp only [FinDFA.stateTrace, dfaStateTrace, trace, paperStateColoring_eval]

/-- Lemma 4, explicit upper bound (pp. 11–12). -/
theorem lemma_4_explicit [Fintype σ] {ι : Type} (M : ι → FinDFA σ)
    (hM : ∀ i, (M i).language.Nonempty) :
    StateDistinguishable M (fun i => paperStateColoring (M i)) := by
  intro i j hij
  obtain ⟨x, hx, hne⟩ := lemma_2_explicit (hM i) hij
  exact ⟨x, hx, by rwa [stateTrace_paperStateColoring, stateTrace_paperStateColoring]⟩

/-- Lemma 4's lower-bound automata accept `{1, …, i}*`. -/
theorem lowerBoundFinDFA_language (k : ℕ) (i : Fin (k + 1)) :
    (lowerBoundFinDFA k i).language = {x | ∀ a ∈ x, a.val < i.val} :=
  lowerBoundFinDFA_language' k i

/-- Each of Lemma 4's lower-bound automata accepts the empty string. -/
theorem lowerBoundFinDFA_nonempty (k : ℕ) (i : Fin (k + 1)) :
    (lowerBoundFinDFA k i).language.Nonempty :=
  ⟨[], rfl⟩

/-- Lemma 4's lower bound for the witness `M₀, …, M_k` (p. 12). -/
theorem lemma_4_lower_witness (k : ℕ) (P : Type) [Fintype P]
    (c : ∀ i, (lowerBoundFinDFA k i).State → P)
    (h : StateDistinguishable (lowerBoundFinDFA k) c) : k + 1 ≤ Fintype.card P :=
  lowerBound_card k P c h

/-- Appendix B.1 (p. 19): the robust state coloring (20) at the state reached by
`w` equals the robust trace coloring (13) of `L(M)` at `w`. -/
theorem robustStateColoring_eval [Fintype σ] (ℓ : ℕ) (M : FinDFA σ) (w : List σ) :
    robustStateColoring ℓ M (M.dfa.eval w) = robustColoring ℓ M.language w :=
  robustStateColoring_eval' ℓ M w

/-- Appendix B.1 (p. 19), corrected: the robust state colorings separate
`L(M) ⊊ L(M')` at distance more than `2ℓ` **provided `L(M)` has a string of
length at least `2ℓ`**, as Lemma 9 requires. The printed claim omits this
hypothesis and is false (`Probes.section_B_1_literal_false`). -/
theorem section_B_1_corrected [Fintype σ] (ℓ : ℕ) (hℓ : 0 < ℓ) {ι : Type}
    (M : ι → FinDFA σ) (i j : ι) (hij : (M i).language ⊂ (M j).language)
    (hlong : ∃ x ∈ (M i).language, 2 * ℓ ≤ x.length) :
    ∃ x ∈ (M i).language, 2 * ℓ < traceDist ((M i).stateTrace (robustStateColoring ℓ (M i)) x)
      ((M j).stateTrace (robustStateColoring ℓ (M j)) x) := by
  have hne : (M i).language.Nonempty := by
    obtain ⟨x, hx, -⟩ := hlong
    exact ⟨x, hx⟩
  obtain ⟨x, hx, hd⟩ := lemma_9_explicit ℓ hℓ hne hij hlong
  refine ⟨x, hx, ?_⟩
  simpa only [FinDFA.stateTrace, dfaStateTrace, trace, robustStateColoring_eval] using hd

/-- Lemma 14 (p. 20): an infinite regular language has DFAs with arbitrarily
many live and reachable states, exactly `n + k` for each `k > 0`. -/
theorem lemma_14 [Finite σ] (M : FinDFA σ) (hinf : M.language.Infinite) (k : ℕ) (hk : 0 < k) :
    ∃ M' : FinDFA σ, M'.language = M.language ∧
      M'.liveReachableCount = M.liveReachableCount + k :=
  exists_finDFA_liveReachableCount_add M hinf k

/-! ## Proposition 8's witness -/

theorem propositionEight_finite : propositionEightCollection.Finite :=
  Set.finite_range _

theorem propositionEight_nonempty : ∀ L ∈ propositionEightCollection, L.Nonempty := by
  rintro L ⟨i, rfl⟩
  fin_cases i <;> exact ⟨[], by simp [propositionEightFamily]⟩

/-- Proposition 8's argument (p. 10) for the collection `{L₁, …, L₅}`. -/
theorem proposition_8_witness (P : Type) [Fintype P] (c : ColoringScheme Bool P)
    (h : DistinguishableColoring propositionEightCollection c) : 3 ≤ Fintype.card P :=
  propositionEight_three_le P c h

/-! ## Cross-paper consequence: Gold's superfinite classes (P00) -/

/-- Over the unary alphabet, Gold's superfinite obstruction holds with one color,
and disappears with the `k + 1 = 2` colors of Theorem 3. -/
theorem gold_superfinite_two_colors (F : GenLimit.LanguageFamily)
    (hF : Gold.Text.IsSuperfinite (Set.range F)) :
    (∀ c : ColoringScheme Unit Unit,
        ¬ IdentifiableWithTraces (fun i => unaryLanguage (F i)) c) ∧
      IdentifiableWithTraces (fun i => unaryLanguage (F i)) paperColoring := by
  refine ⟨fun c h => ?_, theorem_3_uniform _⟩
  have hc : c = fun _ _ => () := funext fun _ => funext fun _ => Subsingleton.elim _ _
  subst hc
  exact Gold.Text.superfinite_not_identifiableWith (Gold.Text.familyNaming F) hF
    ((unary_oneColor_iff_gold F).mp h)

end GenLimit.SuccinctTraces.Results
