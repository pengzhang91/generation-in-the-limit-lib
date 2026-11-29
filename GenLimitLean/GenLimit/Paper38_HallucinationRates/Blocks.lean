import GenLimit.Paper38_HallucinationRates.Rates
import GenLimit.Support.Fresh
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Independent blocks for the rate hierarchy

This is an alternative witness for the existential Theorems 1.1 and 1.2.
At layer `i`, a language selects one block label and `i + 1` tokens. The
first `i + 2 - p i` tokens are mandatory. The remaining tokens are arbitrary.
Infinite choices of block labels replace the paper's branching tree; an
infinite pool of optional tokens replaces its finite pool. The universe is
still countably infinite. Neither change restricts the theorem statements.
-/

namespace GenLimit.HallucinationRates

open GenLimit.Generic GenLimit.Support
open scoped Classical

abbrev BlockWord := ℕ × ℕ × ℕ

/-- Number of potentially incorrect rounds in a fully presented block. -/
structure BlockBudget where
  errors : ℕ → ℕ
  positive : ∀ i, 1 ≤ errors i
  le_size : ∀ i, errors i ≤ i + 1

def BlockBudget.safeSize (P : BlockBudget) (i : ℕ) : ℕ := i + 2 - P.errors i

theorem BlockBudget.safeSize_pos (P : BlockBudget) (i : ℕ) : 0 < P.safeSize i := by
  have := P.le_size i
  simp only [BlockBudget.safeSize]
  omega

theorem BlockBudget.safeSize_add_errors (P : BlockBudget) (i : ℕ) :
    P.safeSize i + P.errors i = i + 2 := by
  have := P.le_size i
  simp only [BlockBudget.safeSize]
  omega

structure BlockData (P : BlockBudget) where
  label : ℕ → ℕ
  tokens : ℕ → Finset ℕ
  card_tokens : ∀ i, (tokens i).card = i + 1
  safe_subset : ∀ i, Finset.range (P.safeSize i) ⊆ tokens i

def BlockData.language {P : BlockBudget} (D : BlockData P) : Set BlockWord :=
  {w | w.2.1 = D.label w.1 ∧ w.2.2 ∈ D.tokens w.1}

theorem BlockData.language_infinite {P : BlockBudget} (D : BlockData P) :
    D.language.Infinite := by
  have hinj : Function.Injective (fun i => (i, D.label i, 0)) := by
    intro a b h
    exact congrArg Prod.fst h
  apply (Set.infinite_range_of_injective hinj).mono
  rintro _ ⟨i, rfl⟩
  exact ⟨rfl, D.safe_subset i (Finset.mem_range.mpr (P.safeSize_pos i))⟩

def blockClass (P : BlockBudget) : LanguageClass BlockWord :=
  Set.range (BlockData.language (P := P))

theorem blockClass_infinite (P : BlockBudget) {K : Set BlockWord} (hK : K ∈ blockClass P) :
    K.Infinite := by
  obtain ⟨D, rfl⟩ := hK
  exact D.language_infinite

def safeBlock (P : BlockBudget) (i label : ℕ) : Finset BlockWord :=
  (Finset.range (P.safeSize i)).image (fun k => (i, label, k))

@[simp] theorem mem_safeBlock (P : BlockBudget) (i label : ℕ) (w : BlockWord) :
    w ∈ safeBlock P i label ↔ w.1 = i ∧ w.2.1 = label ∧ w.2.2 < P.safeSize i := by
  rcases w with ⟨a, b, c⟩
  simp [safeBlock, Prod.ext_iff, eq_comm]
  aesop

@[simp] theorem card_safeBlock (P : BlockBudget) (i label : ℕ) :
    (safeBlock P i label).card = P.safeSize i := by
  rw [safeBlock, Finset.card_image_of_injective]
  · exact Finset.card_range _
  · intro a b h
    exact congrArg (fun w : BlockWord => w.2.2) h

theorem safeBlock_subset_language {P : BlockBudget} (D : BlockData P)
    {w : BlockWord} (hw : w ∈ D.language) :
    (safeBlock P w.1 w.2.1 : Set BlockWord) ⊆ D.language := by
  intro z hz
  obtain ⟨hi, hl, hk⟩ := (mem_safeBlock P _ _ _).mp hz
  exact ⟨by simpa [hi, hl] using hw.1,
    by simpa [hi] using D.safe_subset w.1 (Finset.mem_range.mpr hk)⟩

noncomputable def blockRun (P : BlockBudget) : Generic.Generator BlockWord
  | 0, xs => freshFromInfinite Set.univ Set.infinite_univ (sequenceSample xs)
  | n + 1, xs =>
    let w := xs ⟨n, by omega⟩
    let available := (Finset.range (P.safeSize w.1)).filter
      (fun k => (w.1, w.2.1, k) ∉ sequenceSample xs)
    if h : available.Nonempty then (w.1, w.2.1, available.min' h)
    else freshFromInfinite Set.univ Set.infinite_univ (sequenceSample xs)

noncomputable def blockGenerator (P : BlockBudget) : FreshGenerator BlockWord where
  run := blockRun P
  fresh := by
    intro t xs
    cases t with
    | zero => exact freshFromInfinite_not_mem Set.univ Set.infinite_univ (sequenceSample xs)
    | succ n =>
      simp only [blockRun]
      split
      · rename_i h
        exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
      · exact freshFromInfinite_not_mem _ _ _

/-- An incorrect round can occur only after all mandatory tokens in its
current block have appeared. -/
theorem blockGenerator_wrong_implies_safe_seen {P : BlockBudget} (D : BlockData P)
    (x : Stream BlockWord) (hx : Enumeration x D.language) (n : ℕ)
    (hwrong : n ∈ wrongTimes (blockGenerator P) D.language x) :
    safeBlock P (x n).1 (x n).2.1 ⊆ Generic.sample x (n + 1) := by
  have hxn : x n ∈ D.language := by rw [← hx.2]; exact ⟨n, rfl⟩
  have hn : prediction (blockGenerator P) x n ∉ D.language := hwrong
  change blockRun P (n + 1) (fun i => x i) ∉ D.language at hn
  simp only [blockRun, Generic.sequenceSample_prefix] at hn
  split at hn
  · rename_i h
    apply False.elim
    apply hn
    apply safeBlock_subset_language D hxn
    exact (mem_safeBlock P _ _ _).mpr
      ⟨rfl, rfl, Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem _ h)).1⟩
  · rename_i h
    intro z hz
    obtain ⟨hi, hl, hk⟩ := (mem_safeBlock P _ _ _).mp hz
    by_contra hnot
    apply h
    refine ⟨z.2.2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, ?_⟩⟩
    have heq : ((x n).1, (x n).2.1, z.2.2) = z :=
      Prod.ext hi.symm (Prod.ext hl.symm rfl)
    simpa only [heq] using hnot

/-- The safe choice prioritizes the smallest token. This leaves the rate
proof unchanged and supplies the distinguished-pair guarantee for breadth. -/
theorem blockGenerator_prefers_small (P : BlockBudget) (x : Stream BlockWord) (n k : ℕ)
    (hk : k < P.safeSize (x n).1)
    (hfresh : ((x n).1, (x n).2.1, k) ∉ Generic.sample x (n + 1)) :
    ∃ j ≤ k, prediction (blockGenerator P) x n = ((x n).1, (x n).2.1, j) := by
  change ∃ j ≤ k, blockRun P (n + 1) (fun i => x i) = _
  simp only [blockRun, Generic.sequenceSample_prefix]
  split
  · rename_i h
    exact ⟨_, Finset.min'_le _ k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hfresh⟩), rfl⟩
  · rename_i h
    exact False.elim (h ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hfresh⟩⟩)

end GenLimit.HallucinationRates
