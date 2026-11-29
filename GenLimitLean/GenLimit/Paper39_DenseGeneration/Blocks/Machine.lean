import GenLimit.Paper39_DenseGeneration.Blocks.Clock
import Mathlib.Data.Nat.Nth
import Mathlib.Order.Filter.Cofinite

/-!
# The patient-scope reservation machine

A block stores one ordered list for each group. After the current input
arrives, the machine responds from its group if a fresh element remains.
Otherwise it creates one block in the newly decided focus, disjoint from all
earlier observations, outputs and reservations. A one-group block implements
Section 4. Two-element and larger groups use the same response rule.
-/

namespace GenLimit.DenseGeneration.Blocks

open PatientMachine Filter
open scoped Classical

abbrev Groups := List (List ℕ)

def reserved (bs : List Groups) : Finset ℕ := bs.flatten.flatten.toFinset

def Complete (G : Groups) (cut : Finset ℕ) : Prop := G.flatten.toFinset ⊆ cut

/-- The ordering inside a group fixes the priority of all future responses. -/
structure Reservation (F : Language) (banned : Finset ℕ) where
  groups : Groups
  first : ℕ
  first_mem : first ∈ groups.flatten
  eligible : ∀ x ∈ groups.flatten, x ∈ F ∧ x ∉ banned

abbrev Rule (O : OracleFamily) :=
  (blockIndex focus : ℕ) → (banned : Finset ℕ) → Reservation (O.language focus) banned

/-- The tags and chronology of created blocks are recovered from `run`. The
latest block is at the front of the list. -/
structure Book where
  scopeState : State
  blocks : List Groups
  used : Finset ℕ

def available (F : Language) (x : ℕ) (b : Book) (observed : Finset ℕ) : Prop :=
  x ∈ F ∧ x ∉ observed ∪ b.used ∪ reserved b.blocks

def candidates (bs : List Groups) (x : ℕ) : List ℕ :=
  (bs.flatten.filter (fun group => x ∈ group)).flatten

def reply (bs : List Groups) (x : ℕ) (banned : Finset ℕ) : Option ℕ :=
  (candidates bs x).find? (fun y => y ∉ banned)

theorem reply_spec {bs : List Groups} {x y : ℕ} {banned : Finset ℕ}
    (h : reply bs x banned = some y) : y ∈ reserved bs ∧ y ∉ banned := by
  have hmem := List.mem_of_find?_eq_some h
  obtain ⟨g,hg,hy⟩ := List.mem_flatten.mp hmem
  have hg' := (List.mem_filter.mp hg).1
  exact ⟨List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨g,hg',hy⟩),by simpa using List.find?_some h⟩

structure Move where
  output : ℕ
  newBlock : Option Groups

def commit (old : Book) (d : Decision) (m : Move) : Book :=
  ⟨advance old.scopeState d m.newBlock.isSome,
    match m.newBlock with
    | none => old.blocks
    | some group => group :: old.blocks,
    insert m.output old.used⟩

variable {O : OracleFamily} (rule : Rule O) (a : ℕ → ℕ)

noncomputable def move (t : ℕ) (old : Book) (d : Decision) : Move :=
  let banned := sample a (t+1) ∪ old.used
  match reply old.blocks (a t) banned with
  | some y => ⟨y,none⟩
  | none =>
    let R := rule old.blocks.length d.focus (banned ∪ reserved old.blocks)
    ⟨R.first,some R.groups⟩

noncomputable def run : ℕ → Book
  | 0 => ⟨initialState,[],∅⟩
  | t+1 =>
    let old := run t
    let d := PatientMachine.decide O.language a t old.scopeState
    commit old d (move rule a t old d)

noncomputable def decision (t : ℕ) := PatientMachine.decide O.language a t (run rule a t).scopeState

noncomputable def play (t : ℕ) := move rule a t (run rule a t) (decision rule a t)

noncomputable def output (t : ℕ) := (play rule a t).output

noncomputable def tick (t : ℕ) := (play rule a t).newBlock.isSome

theorem scopeState_eq (t : ℕ) :
    (run rule a t).scopeState = control O.language a (tick rule a) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change advance (run rule a t).scopeState (decision rule a t) (tick rule a t) = _
    simp only [decision,ih,control]

theorem used_eq (t : ℕ) : (run rule a t).used = (Finset.range t).image (output rule a) := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    change insert (output rule a t) (run rule a t).used = _
    rw [ih, Finset.range_add_one, Finset.image_insert]

theorem step_spec (t : ℕ) :
    let old := run rule a t
    let m := play rule a t
    m.output ∉ sample a (t+1) ∪ old.used ∧
    (match m.newBlock with
    | none => m.output ∈ reserved old.blocks
    | some G => m.output ∈ G.flatten ∧ ∀ x ∈ G.flatten,
        x ∈ O.language (decision rule a t).focus ∧ x ∉ reserved old.blocks) := by
  let old := run rule a t
  let banned := sample a (t+1) ∪ old.used
  cases h : reply old.blocks (a t) banned with
  | some y =>
    dsimp only [old,banned] at h
    simp only [play,move,h]
    exact ⟨(reply_spec h).2,(reply_spec h).1⟩
  | none =>
    dsimp only [old,banned] at h
    simp only [play,move,h]
    let R := rule old.blocks.length (decision rule a t).focus (banned ∪ reserved old.blocks)
    have hf := R.eligible R.first R.first_mem
    exact ⟨fun hx => hf.2 (Finset.mem_union_left _ hx), R.first_mem,
      fun x hx => ⟨(R.eligible x hx).1, fun hmem => (R.eligible x hx).2 (Finset.mem_union_right _ hmem)⟩⟩

theorem output_fresh (t : ℕ) :
    (∀ s ≤ t, a s ≠ output rule a t) ∧ (∀ s < t, output rule a s ≠ output rule a t) := by
  have h := (step_spec rule a t).1
  constructor
  · intro s hs he
    exact h (Finset.mem_union_left _ (mem_sample_iff.mpr ⟨s,by omega,he⟩))
  · intro s hs he
    apply h (Finset.mem_union_right _ ?_)
    rw [used_eq]
    exact Finset.mem_image.mpr ⟨s,Finset.mem_range.mpr hs,he⟩

theorem output_inj : Function.Injective (output rule a) := by
  intro s t he
  rcases lt_trichotomy s t with h | h | h
  · exact ((output_fresh rule a t).2 s h he).elim
  · exact h
  · exact ((output_fresh rule a s).2 t h he.symm).elim

theorem blocks_step (t : ℕ) :
    (run rule a (t+1)).blocks =
      (play rule a t).newBlock.toList ++ (run rule a t).blocks := by
  change (match (play rule a t).newBlock with | none => _ | some G => G :: _) = _
  cases (play rule a t).newBlock <;> rfl

theorem cofinal_creation (T : ℕ) : ∃ t ≥ T, tick rule a t = true := by
  by_contra! h
  have hn (t : ℕ) (ht : T ≤ t) : (play rule a t).newBlock = none := by
    have := h t ht
    simpa [tick] using this
  have hb (t : ℕ) (ht : T ≤ t) : (run rule a t).blocks = (run rule a T).blocks := by
    induction t,ht using Nat.le_induction with
    | base => rfl
    | succ t ht ih => simp [blocks_step,hn t ht,ih]
  let f (n : ℕ) := output rule a (T+n)
  have hi : Function.Injective f := (output_inj rule a).comp (fun _ _ h => Nat.add_left_cancel h)
  have hsub : Set.range f ⊆ (reserved (run rule a T).blocks : Set ℕ) := by
    rintro x ⟨n,rfl⟩
    have hh := (step_spec rule a (T+n)).2
    rw [hn _ (by omega)] at hh
    simpa only [f,output,hb _ (by omega : T ≤ T+n)] using hh
  exact (Set.infinite_range_of_injective hi) ((reserved (run rule a T).blocks).finite_toSet.subset hsub)

theorem reserved_cons (G : Groups) (bs : List Groups) :
    reserved (G::bs) = G.flatten.toFinset ∪ reserved bs := by
  simp [reserved]

/-- After the focus settles, all reservations outside the target belong to one finite book. -/
theorem eventual_reservations {z : ℕ} (hp : Presents a (O.language z)) :
    ∃ T, ∀ t ≥ T, O.language (decision rule a t).focus ⊆ O.language z ∧
      (reserved (run rule a t).blocks : Set ℕ) ⊆
        (reserved (run rule a T).blocks : Set ℕ) ∪ O.language z := by
  obtain ⟨T,hT⟩ := eventual_focus_subset O a (tick rule a) hp (cofinal_creation rule a)
  let early := reserved (run rule a T).blocks
  have hs (t : ℕ) (ht : T ≤ t) :
      O.language (decision rule a t).focus ⊆ O.language z := by
    have h := hT (t+1) (by omega)
    rw [← scopeState_eq rule a] at h
    exact h
  have hb (t : ℕ) (ht : T ≤ t) : (reserved (run rule a t).blocks : Set ℕ) ⊆
      (early : Set ℕ) ∪ O.language z := by
    induction t,ht using Nat.le_induction with
    | base => exact Set.subset_union_left
    | succ t ht ih =>
      rw [blocks_step]
      have hh := (step_spec rule a t).2
      cases he : (play rule a t).newBlock with
      | none => simpa only [he,Option.toList_none,List.nil_append] using ih
      | some G =>
        rw [he] at hh
        simp only [Option.toList_some,List.singleton_append,reserved_cons,Finset.coe_union]
        exact Set.union_subset (fun x hx => Or.inr (hs t ht ((hh.2 x (List.mem_toFinset.mp hx)).1))) ih
  exact ⟨T,fun t ht => ⟨hs t ht,hb t ht⟩⟩

/-- Pathwise validity for any legal finite reservation rule. It applies to
each concrete block construction after its eligibility and first move are proved. -/
theorem validity {z : ℕ} (hp : Presents a (O.language z)) :
    (∀ᶠ t in atTop, output rule a t ∈ O.language z) ∧
    ∀ t, (∀ s ≤ t, a s ≠ output rule a t) ∧ (∀ s < t, output rule a s ≠ output rule a t) := by
  obtain ⟨T,hsettle⟩ := eventual_reservations rule a hp
  let early := reserved (run rule a T).blocks
  have hout (t : ℕ) (ht : T ≤ t) : output rule a t ∈ (early : Set ℕ) ∪ O.language z := by
    have hh := (step_spec rule a t).2
    cases he : (play rule a t).newBlock with
    | none => rw [he] at hh; exact (hsettle t ht).2 hh
    | some G =>
      rw [he] at hh
      exact Or.inr ((hsettle t ht).1 ((hh.2 _ hh.1).1))
  have hf := early.finite_toSet.preimage (output_inj rule a).injOn
  obtain ⟨N,hN⟩ := hf.bddAbove
  refine ⟨eventually_atTop.mpr ⟨max T (N+1),fun t ht => ?_⟩,output_fresh rule a⟩
  rcases hout t (by omega) with h | h
  · have := hN (show t ∈ output rule a ⁻¹' (early : Set ℕ) from h)
    omega
  · exact h

end GenLimit.DenseGeneration.Blocks
