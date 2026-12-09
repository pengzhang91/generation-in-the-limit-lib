import GenLimit.Paper34_PolynomialTimeMistakeBounded.Results.Overview
import GenLimit.Support.BinaryWords

/-!
# Paper 34: bridges to P29, Core and Support

* **P29 (Kleinberg–Peale–Reingold).** P34's mistake count is P29's
  `mistakeCount`; a mistake bound on a family is P29's worst-case supremum
  `worstCaseMistakes` over the plays of the family; a play with many mistakes
  bounds that supremum from below. P29's languages are infinite and its plays
  never end, so its algorithms do not transfer directly; its weighted-step
  algebra (`MistakeBounded.updated_active_weight_le`) is what proves the cited
  finite bound `Results.kpr_finite_mistake_bound` in `Proofs/KPR.lean`.
* **Core.** Correctness is `Generic.CorrectAt`; the safe guess of
  Propositions 7–10 is an unseen element of `Generic.commonCore` (see
  `Results.versionSpaceGuess_correctAt`).
* **Support.** A word of length `n` is a list in `Support.binaryWords n`.
-/

namespace GenLimit.PolynomialTimeMistakeBounded.Bridges

open GenLimit.Generic GenLimit.PolynomialTimeMistakeBounded

universe u

variable {α : Type u}

/-- The mistake trace of a play, cut off after the last round `m - 1`. -/
noncomputable def truncatedTrace (G : Generic.Generator α) (L : Generic.Language α)
    (x : Generic.Stream α) (m : ℕ) : MistakeBounded.MistakeTrace := by
  classical
  exact fun i => decide (i < m ∧ ¬ Generic.CorrectAt G L x i)

/-- The mistakes of a play of length `m` are P29's mistake count of the cut-off
trace at any horizon `t ≥ m`. -/
theorem mistakes_eq_mistakeCount_truncated (G : Generic.Generator α) (L : Generic.Language α)
    (x : Generic.Stream α) {m t : ℕ} (ht : m ≤ t) :
    mistakes G L x m = MistakeBounded.mistakeCount (truncatedTrace G L x m) t := by
  classical
  unfold mistakes MistakeBounded.mistakeCount mistakeTrace truncatedTrace
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, h1, h2⟩
  · rintro ⟨-, h1, h2⟩
    exact ⟨h1, h2⟩

/-- A bound on one play is P29's `TotalMistakesAtMost` for the cut-off trace. -/
theorem mistakes_le_iff_totalMistakesAtMost (G : Generic.Generator α) (L : Generic.Language α)
    (x : Generic.Stream α) (m e : ℕ) :
    mistakes G L x m ≤ e ↔ MistakeBounded.TotalMistakesAtMost (truncatedTrace G L x m) e := by
  constructor
  · intro h t
    rcases le_total m t with hmt | htm
    · rw [← mistakes_eq_mistakeCount_truncated G L x hmt]
      exact h
    · refine (MistakeBounded.mistakeCount_mono _ htm).trans ?_
      rw [← mistakes_eq_mistakeCount_truncated G L x le_rfl]
      exact h
  · intro h
    rw [mistakes_eq_mistakeCount_truncated G L x le_rfl]
    exact h m

/-- The plays of a family: a language of the family together with a listing. -/
def Play (F : Generic.LanguageClass α) :=
  {r : Generic.Language α × Generic.Stream α × ℕ // r.1 ∈ F ∧ ListsExactly r.2.1 r.1 r.2.2}

/-- P29's worst-case number of mistakes of `G` over the plays of `F`. -/
noncomputable def worstCase (G : Generic.Generator α) (F : Generic.LanguageClass α) : WithTop ℕ :=
  MistakeBounded.worstCaseMistakes fun r : Play F => truncatedTrace G r.1.1 r.1.2.1 r.1.2.2

/-- Definition 5 is a bound on P29's worst-case supremum. -/
theorem mistakeBoundedOn_iff_worstCase_le (G : Generic.Generator α) (F : Generic.LanguageClass α)
    (e : ℕ) : MistakeBoundedOn G F e ↔ worstCase G F ≤ e := by
  unfold worstCase
  rw [MistakeBounded.worstCaseMistakes_le_iff_totalMistakesAtMost]
  constructor
  · rintro h ⟨⟨L, x, m⟩, hL, hx⟩
    exact (mistakes_le_iff_totalMistakesAtMost G L x m e).1 (h L hL x m hx)
  · intro h L hL x m hx
    exact (mistakes_le_iff_totalMistakesAtMost G L x m e).2 (h ⟨⟨L, x, m⟩, hL, hx⟩)

/-- A play with `k` mistakes bounds P29's worst case from below; this is how the
lower bounds of Section 9 ("the minimal number of mistakes") read in P29's
terms. -/
theorem mistakes_le_worstCase {G : Generic.Generator α} {F : Generic.LanguageClass α}
    {L : Generic.Language α} {x : Generic.Stream α} {m : ℕ} (hL : L ∈ F) (hx : ListsExactly x L m) :
    (mistakes G L x m : WithTop ℕ) ≤ worstCase G F := by
  rw [mistakes_eq_mistakeCount_truncated G L x le_rfl]
  exact MistakeBounded.prefixMistakes_le_worstCase
    (fun r : Play F => truncatedTrace G r.1.1 r.1.2.1 r.1.2.2) ⟨⟨L, x, m⟩, hL, hx⟩ m

/-- Corollary 24 a in P29's terms: the worst case of any generator on conjunctions
of variables is at least `(n - 1)/4`. -/
theorem corollary_24_a_worstCase (n : ℕ) (G : Generic.Generator (Word n)) :
    ∃ k : ℕ, n ≤ 4 * k + 1 ∧ (k : WithTop ℕ) ≤ worstCase G (monotoneConjunctionFamily n) := by
  obtain ⟨L, hL, x, m, hx, hb⟩ := Results.corollary_24_a n G
  exact ⟨_, hb, mistakes_le_worstCase hL hx⟩

/-- A word of length `n` as a list of bits. -/
def wordToList {n : ℕ} (x : Word n) : List Bool := List.ofFn x

/-- Words of length `n` are the lists in Support's `binaryWords n`. -/
theorem wordToList_mem_binaryWords {n : ℕ} (x : Word n) : wordToList x ∈ Support.binaryWords n := by
  rw [Support.mem_binaryWords]
  simp [wordToList]

theorem wordToList_injective {n : ℕ} : Function.Injective (wordToList (n := n)) :=
  List.ofFn_injective

end GenLimit.PolynomialTimeMistakeBounded.Bridges
