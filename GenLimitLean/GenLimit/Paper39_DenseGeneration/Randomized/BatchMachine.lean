import GenLimit.Paper39_DenseGeneration.Randomized.BatchGame
import GenLimit.Paper39_DenseGeneration.Randomized.MeasurablePlay
import GenLimit.Paper39_DenseGeneration.Blocks.Responses

/-! # A causal batch generator using the variable-width block reservations

Within each round the machine scans the relevant priority list in order,
skipping inputs and earlier batch outputs. When that list is exhausted the
opening list, if present, is used next. Any remaining slots take the least
available unreserved point of the current focus.
-/

namespace GenLimit.DenseGeneration.Randomized.Batch
open Blocks MeasureTheory Filter
open scoped Classical

variable {O : OracleFamily}

noncomputable def fill (O : OracleFamily) (f : ℕ) (ban : Finset ℕ) :=
  Nat.nth (fun x => x ∈ O.language f \ (ban : Set ℕ)) 0

theorem fill_mem (O : OracleFamily) (f : ℕ) (ban : Finset ℕ) :
    fill O f ban ∈ O.language f \ (ban : Set ℕ) :=
  Nat.nth_mem_of_infinite ((O.infinite' f).diff ban.finite_toSet) _

noncomputable def select (O : OracleFamily) (f : ℕ) (old : Book) (input : ℕ)
    (mv : Blocks.Move) (ban : Finset ℕ) : ℕ :=
  match reply old.blocks input ban with
  | some y => y
  | none => ((mv.newBlock.toList.flatten.flatten).find? (fun y => y ∉ ban)).getD (fill O f
      (ban ∪ reserved old.blocks ∪ mv.newBlock.toList.flatten.flatten.toFinset))

theorem select_spec (f : ℕ) (old : Book) (x : ℕ) (mv : Blocks.Move) (ban : Finset ℕ) :
    select O f old x mv ban ∉ ban ∧
    (select O f old x mv ban ∈ reserved old.blocks ∨
      select O f old x mv ban ∈ mv.newBlock.toList.flatten.flatten ∨
      select O f old x mv ban ∈ O.language f) := by
  unfold select
  cases he : reply old.blocks x ban with
  | some y => exact ⟨(reply_spec he).2,Or.inl (reply_spec he).1⟩
  | none =>
    cases hf : mv.newBlock.toList.flatten.flatten.find? (fun y => decide (y ∉ ban)) with
    | some y => exact ⟨by simpa using List.find?_some hf,Or.inr (Or.inl (List.mem_of_find?_eq_some hf))⟩
    | none =>
      let excluded := ban ∪ reserved old.blocks ∪ mv.newBlock.toList.flatten.flatten.toFinset
      have h := fill_mem O f excluded
      exact ⟨fun hb => h.2 (Finset.mem_union_left _ (Finset.mem_union_left _ hb)),Or.inr (Or.inr h.1)⟩

variable (q : ℕ) (rule : Rule O) (a : ℕ → ℕ)

noncomputable def pickSlot (s : ℕ) (used : Finset ℕ) :=
  let t := s/q
  select O (Blocks.decision rule a t).focus (run rule a t) (a t) (play rule a t)
    (sample a (t+1) ∪ used)

noncomputable def used : ℕ → Finset ℕ
  | 0 => ∅
  | s+1 => insert (pickSlot q rule a s (used s)) (used s)

noncomputable def announce (s : ℕ) := pickSlot q rule a s (used q rule a s)

theorem used_eq (s : ℕ) : used q rule a s = (Finset.range s).image (announce q rule a) := by
  induction s with
  | zero => simp [used]
  | succ s ih =>
    change insert (announce q rule a s) (used q rule a s) = _
    rw [ih,Finset.range_add_one,Finset.image_insert]

theorem fresh (s : ℕ) :
    announce q rule a s ∉ sample a (s/q+1) ∪ used q rule a s :=
  (select_spec ..).1

theorem injective_announce : Function.Injective (announce q rule a) := by
  intro s t he
  have distinct {i j : ℕ} (h : i < j) : announce q rule a i ≠ announce q rule a j := by
    intro hval
    apply fresh q rule a j
    apply Finset.mem_union_right
    rw [used_eq]
    exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr h,hval⟩
  exact le_antisymm (le_of_not_gt (fun h => distinct h he.symm)) (le_of_not_gt (fun h => distinct h he))

theorem valid (hq : 0 < q) {z : ℕ} (hp : Presents a (O.language z)) :
    ∀ᶠ s in atTop, announce q rule a s ∈ O.language z := by
  obtain ⟨T,hT⟩ := eventual_reservations rule a hp
  let early := reserved (run rule a T).blocks
  have hf := early.finite_toSet.preimage (injective_announce q rule a).injOn
  obtain ⟨N,hN⟩ := hf.bddAbove
  apply eventually_atTop.mpr
  refine ⟨max (T*q) (N+1), fun s hs => ?_⟩
  let t := s/q
  have ht : T ≤ t := (Nat.le_div_iff_mul_le hq).mpr (le_trans (le_max_left ..) hs)
  have free : announce q rule a s ∉ early := fun he =>
    (by have := hN (show s ∈ announce q rule a ⁻¹' (early : Set ℕ) from he); omega)
  obtain ⟨hfocus,hbooks⟩ := hT t ht
  have spec := (select_spec (O := O) (Blocks.decision rule a t).focus (run rule a t)
    (a t) (play rule a t) (sample a (t+1) ∪ used q rule a s)).2
  change announce q rule a s ∈ reserved (run rule a t).blocks ∨
    announce q rule a s ∈ (play rule a t).newBlock.toList.flatten.flatten ∨
    announce q rule a s ∈ O.language (Blocks.decision rule a t).focus at spec
  rcases spec with h | h | h
  · exact (hbooks h).resolve_left free
  · cases he : (play rule a t).newBlock with
    | none => simp [he] at h
    | some G => exact hfocus (created_eligible rule a he (by simpa [he] using h)).1
  · exact hfocus h

end GenLimit.DenseGeneration.Randomized.Batch
