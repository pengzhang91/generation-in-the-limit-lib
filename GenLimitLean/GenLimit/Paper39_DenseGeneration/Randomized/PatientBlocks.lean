import GenLimit.Paper39_DenseGeneration.Blocks.Ownership
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Fixed and variable single-order block algorithms

The fresh part of the focus has a canonical increasing enumeration. A new
block takes its first `m` entries and orders them by the next permutation.
The fixed-size algorithm uses Section 4's parameter. Appendix C uses the
ceiling of the square root of the first available element's focus rank.
-/

namespace GenLimit.DenseGeneration.Randomized

open Blocks Filter
open scoped Classical

private def fresh (F : Language) (banned : Finset ℕ) : Language := F \ (banned : Set ℕ)

private theorem fresh_infinite {F : Language} (hF : F.Infinite) (banned : Finset ℕ) :
    (fresh F banned).Infinite := hF.diff banned.finite_toSet

/-- Elements are ordered by the supplied priority permutation. -/
noncomputable def singleGroup (F : Language) (banned : Finset ℕ) (m : ℕ)
    (π : Equiv.Perm (Fin m)) : List ℕ :=
  List.ofFn (fun i => Nat.nth (· ∈ fresh F banned) (π i).val)

theorem singleGroup_mem {F : Language} (hF : F.Infinite) {banned : Finset ℕ}
    {m x : ℕ} (π : Equiv.Perm (Fin m)) :
    x ∈ singleGroup F banned m π ↔ x ∈ fresh F banned ∧ Nat.count (· ∈ fresh F banned) x < m := by
  rw [singleGroup,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨Nat.nth_mem_of_infinite (fresh_infinite hF banned) _,
      (Nat.count_nth_of_infinite (fresh_infinite hF banned) _).trans_lt (π i).isLt⟩
  · rintro ⟨hx,hr⟩
    refine ⟨π.symm ⟨_,hr⟩,?_⟩
    simp [Nat.nth_count hx]

theorem singleGroup_nodup {F : Language} (hF : F.Infinite) (banned : Finset ℕ)
    (m : ℕ) (π : Equiv.Perm (Fin m)) : (singleGroup F banned m π).Nodup := by
  apply List.nodup_ofFn_ofInjective
  exact (Nat.nth_injective (fresh_infinite hF banned)).comp (Fin.val_injective.comp π.injective)

private noncomputable def reserveSingle {F : Language} (hF : F.Infinite)
    (banned : Finset ℕ) (m : ℕ) (hm : 0 < m) (π : Equiv.Perm (Fin m)) :
    Reservation F banned where
  groups := [singleGroup F banned m π]
  first := Nat.nth (· ∈ fresh F banned) (π ⟨0,hm⟩).val
  first_mem := by simp only [List.flatten_singleton,singleGroup,List.mem_ofFn]; exact ⟨⟨0,hm⟩,rfl⟩
  eligible := by
    intro x hx
    have h : x ∈ singleGroup F banned m π := by simpa using hx
    exact ((singleGroup_mem hF π).mp h).1

noncomputable def singleRule (O : OracleFamily) (width : Language → Finset ℕ → ℕ)
    (hw : ∀ F b, 0 < width F b) (π : (r f : ℕ) → (b : Finset ℕ) → Equiv.Perm (Fin (width (O.language f) b))) :
    Rule O := fun r f b => reserveSingle (O.infinite' f) b _ (hw _ _) (π r f b)

theorem single_block_spec (O : OracleFamily) (width : Language → Finset ℕ → ℕ)
    (hw : ∀ F b, 0 < width F b) (π : (r f : ℕ) → (b : Finset ℕ) → Equiv.Perm (Fin (width (O.language f) b)))
    (a : ℕ → ℕ) (c : ℕ) (hc : tick (singleRule O width hw π) a c = true) :
    let rule := singleRule O width hw π
    let A := eligibleAt rule a c
    let m := width (O.language (decision rule a c).focus) (bannedAt rule a c)
    ∀ x, x ∈ blockSet rule a c ↔ x ∈ A ∧ Nat.count (· ∈ A) x < m := by
  intro rule A m x
  obtain ⟨B,hB⟩ := Option.isSome_iff_exists.mp hc
  change (play rule a c).newBlock = some B at hB
  have he := (created_eq rule a hB).1
  rw [blockSet,hB,he]
  change x ∈ [singleGroup _ _ m _].flatten.toFinset ↔ _
  simp only [List.flatten_singleton,List.mem_toFinset]
  exact singleGroup_mem (O.infinite' _) _

noncomputable def fixedRule (O : OracleFamily) (m : ℕ) (hm : 0 < m)
    (π : ℕ → Equiv.Perm (Fin m)) : Rule O :=
  singleRule O (fun _ _ => m) (fun _ _ => hm) (fun r _ _ => π r)

/-- One-based rank of the smallest eligible element in its original focus. -/
noncomputable def firstRank (F : Language) (banned : Finset ℕ) : ℕ :=
  Nat.count (· ∈ F) (Nat.nth (· ∈ fresh F banned) 0) + 1

noncomputable def variableSize (F : Language) (banned : Finset ℕ) : ℕ :=
  ⌈Real.sqrt (firstRank F banned : ℝ)⌉₊

theorem variableSize_pos (F : Language) (banned : Finset ℕ) :
    0 < variableSize F banned := by
  unfold variableSize
  apply Nat.ceil_pos.mpr
  apply Real.sqrt_pos.2
  exact_mod_cast Nat.succ_pos _

noncomputable def variableRule (O : OracleFamily)
    (π : (r m : ℕ) → Equiv.Perm (Fin m)) : Rule O :=
  singleRule O variableSize variableSize_pos (fun r _ _ => π r _)

/-- Lemma 4.8, including both freshness conclusions, for every realization
of the fixed-size block permutations. -/
theorem lemma_4_8 (O : OracleFamily) {a : ℕ → ℕ} {z : ℕ} (hp : Presents a (O.language z))
    (m : ℕ) (hm : 0 < m) (π : ℕ → Equiv.Perm (Fin m)) :
    let out := Blocks.output (fixedRule O m hm π) a
    (∀ᶠ t in atTop, out t ∈ O.language z) ∧
    ∀ t, (∀ s ≤ t, a s ≠ out t) ∧ (∀ s < t, out s ≠ out t) :=
  validity _ _ hp

/-- Lemma C.1 for the variable-size algorithm, pathwise for all possible
priority permutations at every creation index and block size. -/
theorem lemma_C_1 (O : OracleFamily) {a : ℕ → ℕ} {z : ℕ} (hp : Presents a (O.language z))
    (π : (r m : ℕ) → Equiv.Perm (Fin m)) :
    let out := Blocks.output (variableRule O π) a
    (∀ᶠ t in atTop, out t ∈ O.language z) ∧
    ∀ t, (∀ s ≤ t, a s ≠ out t) ∧ (∀ s < t, out s ≠ out t) :=
  validity _ _ hp

end GenLimit.DenseGeneration.Randomized
