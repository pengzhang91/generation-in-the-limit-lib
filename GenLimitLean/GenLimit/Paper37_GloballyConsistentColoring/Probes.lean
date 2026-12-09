import GenLimit.Paper37_GloballyConsistentColoring.Bridges
import Mathlib.Algebra.Group.Nat.Even

/-!
# Paper 37: non-vacuity probes

Small checks, all proved, that the definitions are not vacuous: the
distinguishable coloring condition and Theorem 4's condition can hold and can
fail; a language-dependent coloring overcomes the obstruction of P26's chain;
the empty language breaks the distinguishable coloring condition (footnote 4);
with the infinite palette `ℕ` a finite-prefix coloring is distinguishing (so
Theorems 6 and 7 need a finite palette); constant maps are Borel; and the
conclusion of the Galvin–Prikry statement is satisfiable.
-/

namespace GenLimit.GloballyConsistentColoring.Probes

open GenLimit.GloballyConsistentColoring

/-- A language-independent coloring is never distinguishing on `ℕ ⊋ ℕ ∖ {0}`. -/
theorem not_distinguishable_constScheme {P : Type} (c₀ : TerminalColoring P) :
    ¬ DistinguishableColoring {Set.univ, Set.univ \ {0}} (constScheme c₀) := by
  intro h
  obtain ⟨x, -, hx⟩ := h Set.univ (by simp) (Set.univ \ {0}) (by simp)
    (Set.ssubset_iff_subset_ne.mpr ⟨Set.diff_subset, fun he =>
      (he.symm ▸ Set.mem_univ 0 : (0 : ℕ) ∈ Set.univ \ {0}).2 rfl⟩)
  exact hx rfl

/-- Footnote 4 needs a nonempty language: no scheme is distinguishing on a
collection containing `∅` and a nonempty language. -/
theorem not_distinguishable_with_empty {P : Type} (c : TerminalScheme P) :
    ¬ DistinguishableColoring {∅, Set.univ} c := by
  intro h
  obtain ⟨x, hx, -⟩ := h Set.univ (by simp) ∅ (by simp)
    (Set.ssubset_iff_subset_ne.mpr ⟨Set.empty_subset _, Set.empty_ne_univ⟩)
  exact hx

open Classical in
/-- The condition can hold: coloring by "is the language `ℕ`" distinguishes the
even numbers from `ℕ`. -/
theorem distinguishable_univ_evens :
    DistinguishableColoring {Set.univ, evens} (fun L _ => decide (L = Set.univ)) := by
  intro L hL L' hL' hss
  have hne : L' ≠ L := hss.ne
  rcases hL with rfl | rfl <;> rcases hL' with rfl | rfl
  · exact absurd rfl hne
  · refine ⟨0, ⟨0, rfl⟩, ?_⟩
    have hev : evens ≠ Set.univ := fun he =>
      (Nat.not_even_one : ¬ Even (1 : ℕ)) (show (1 : ℕ) ∈ evens from he ▸ Set.mem_univ 1)
    simp [hev]
  · exact absurd (hss.2 (Set.subset_univ _)) id
  · exact absurd rfl hne

/-- Theorem 4's condition fails for `ℕ, ℕ ∖ {0}, ℕ ∖ {1}, …` with a
language-independent coloring: `ℕ` has no colored tell-tale. -/
theorem not_tellTaleCondition_cofiniteChain {P : Type} (c₀ : TerminalColoring P) :
    ¬ TerminalTellTaleCondition cofiniteChain (constScheme c₀) := by
  intro h
  obtain ⟨T, -, hT⟩ := h 0
  let m := T.sup id + 1
  have hm : m ∉ T := fun hmT => Nat.lt_irrefl _
    (Nat.lt_succ_of_le (Finset.le_sup (f := id) hmT))
  have hss : cofiniteChain (m + 1) ⊂ cofiniteChain 0 :=
    Set.ssubset_iff_subset_ne.mpr ⟨Set.diff_subset, fun he => by
      have hm' : m ∈ cofiniteChain (m + 1) := by rw [he]; exact Set.mem_univ m
      exact hm'.2 rfl⟩
  rcases hT (m + 1) hss with hno | ⟨x, -, hx⟩
  · exact hno fun y hy => ⟨Set.mem_univ y, fun hym => hm (hym ▸ hy)⟩
  · exact hx rfl

/-- A language-dependent two-coloring meets Theorem 4's condition on P26's
chain `ℕ, {0}, {0, 1}, …`, which no language-independent coloring identifies
(`not_identifiable_extentFamily_constScheme`). -/
theorem tellTaleCondition_extentFamily_finiteness :
    TerminalTellTaleCondition extentFamily finitenessScheme := by
  intro i
  cases i with
  | zero =>
    refine ⟨∅, by simp, fun j hj => Or.inr ?_⟩
    cases j with
    | zero => exact absurd rfl hj.ne
    | succ k =>
      refine ⟨0, Nat.zero_le k, ?_⟩
      simp only [finitenessScheme, extentFamily, chainIndex, ComputationalTrace.extent]
      simp [Set.finite_Iic]
      exact Set.infinite_univ
  | succ n =>
    refine ⟨Finset.range (n + 1), ?_, fun j hj => Or.inl ?_⟩
    · intro y hy
      simp only [Finset.coe_range, Set.mem_Iio] at hy
      show y ∈ Set.Iic n
      exact Nat.lt_succ_iff.mp hy
    · intro hT
      cases j with
      | zero =>
        exact hj.2 (Set.subset_univ _)
      | succ k =>
        have hn : n ∈ Set.Iic k := hT (by simp)
        have hsub : Set.Iic n ⊆ Set.Iic k := Set.Iic_subset_Iic.mpr hn
        exact hj.2 hsub

/-- With the infinite palette `ℕ`, a finite-prefix coloring is distinguishing
on all infinite languages: the finite palette in Theorems 6 and 7 is needed. -/
theorem prefixCodeScheme_distinguishable :
    DistinguishableColoring infiniteLanguages prefixCodeScheme := by
  classical
  intro L _ L' hL' hss
  obtain ⟨y, hyL, hyL'⟩ := Set.exists_of_ssubset hss
  obtain ⟨x, hxL', hyx⟩ := (Set.Infinite.exists_gt hL' y)
  refine ⟨x, hxL', fun he => ?_⟩
  have he' : prefixSet L' x = prefixSet L x := Encodable.encode_injective he
  have hy : y ∈ prefixSet L x := by
    simp only [prefixSet, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hyL⟩
  rw [← he'] at hy
  simp only [prefixSet, Finset.mem_filter] at hy
  exact hyL' hy.2

/-- A constant coloring sequence is a Borel map. -/
theorem borelMap_const {P : Type} (p : ℕ → P) : BorelMap (fun _ : InfSet => p) :=
  @measurable_const (ℕ → P) InfSet (seqBorel P) _ p

/-- The basic open sets (9) are Borel. -/
theorem cylinder_measurable (p : List ℕ) : MeasurableSet (InfSet.cylinder p) :=
  MeasurableSpace.measurableSet_generateFrom ⟨p, rfl⟩

/-- A constant `f` makes every finite set `1`-coherent (Definition 2). -/
theorem isCoherent_const {P : Type} (p : P) (G : Finset ℕ) :
    IsCoherent (fun _ : Finset ℕ => p) G 1 :=
  fun _ _ => ⟨{p}, by simp, fun _ _ _ _ => Finset.mem_singleton_self p⟩

/-- The conclusion of `GalvinPrikry` holds for the Borel set `{X | 0 ∈ X}`:
the infinite set of positive numbers has no subset containing `0`. -/
theorem galvinPrikry_conclusion_example :
    ∃ Y : Set ℕ, Y.Infinite ∧
      ((∀ X ⊆ Y, X.Infinite → X ∈ {X : Set ℕ | 0 ∈ X}) ∨
        (∀ X ⊆ Y, X.Infinite → X ∉ {X : Set ℕ | 0 ∈ X})) := by
  refine ⟨{n | 1 ≤ n}, Set.infinite_of_not_bddAbove ?_, Or.inr fun X hX _ h0 => ?_⟩
  · rintro ⟨b, hb⟩
    have := hb (show b + 1 ∈ {n : ℕ | 1 ≤ n} from Nat.succ_pos b)
    omega
  · have := hX h0
    simp at this

/-- `{X | 0 ∈ X}` is Borel in Cantor space, so the previous probe is an
instance of the hypothesis of `GalvinPrikry`. -/
theorem measurableSet_zero_mem : MeasurableSet {X : Set ℕ | 0 ∈ X} :=
  measurableSet_mem 0

end GenLimit.GloballyConsistentColoring.Probes
