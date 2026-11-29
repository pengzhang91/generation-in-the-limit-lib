import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-!
# Ranking for an online sequence of neighbor sets (Algorithm 1)

The offline vertices have fixed distinct priority scores, drawn once at
initialization. The greedy decisions only read rows that have arrived. The
deletion lemmas compare the very same rows and ranking with one offline
vertex removed. They supply the threshold comparison in the Ranking bound.
-/

namespace GenLimit.DenseGeneration.Matching

variable {V : Type*}

/-- Best available neighbor, with no match when the row is empty. -/
noncomputable def pick (score : V → ℕ) (s : Finset V) : Option V :=
  if h : s.Nonempty then some (s.exists_min_image score h).choose else none

@[simp] theorem pick_eq_none {score : V → ℕ} {s : Finset V} :
    pick score s = none ↔ s = ∅ := by
  classical
  by_cases h : s.Nonempty
  · simp [pick,h,h.ne_empty]
  · simp [pick,Finset.not_nonempty_iff_eq_empty.mp h]

theorem pick_spec {score : V → ℕ} {s : Finset V} {x : V} (h : pick score s = some x) :
    x ∈ s ∧ ∀ y ∈ s, score x ≤ score y := by
  classical
  unfold pick at h
  split at h
  · obtain rfl := Option.some.inj h
    exact (s.exists_min_image score ‹_›).choose_spec
  · contradiction

theorem pick_eq_some_iff {score : V → ℕ} (hinj : Function.Injective score) (s : Finset V) (x : V) :
    pick score s = some x ↔ x ∈ s ∧ ∀ y ∈ s, score x ≤ score y := by
  refine ⟨pick_spec, ?_⟩
  rintro ⟨hx,hmin⟩
  cases hp : pick score s with
  | none => simp [pick_eq_none.mp hp] at hx
  | some y =>
    obtain ⟨hy,hymin⟩ := pick_spec hp
    exact congrArg some (hinj (le_antisymm (hymin x hx) (hmin y hy)))

variable [DecidableEq V]

/-- The next pool of unmatched offline vertices. -/
noncomputable def afterRow (score : V → ℕ) (s N : Finset V) : Finset V :=
  s.filter fun x => pick score (s ∩ N) ≠ some x

@[simp] theorem mem_afterRow {score : V → ℕ} {s N : Finset V} {x : V} :
    x ∈ afterRow score s N ↔ x ∈ s ∧ pick score (s ∩ N) ≠ some x := Finset.mem_filter

/-- Enlarging the starting pool can only enlarge the surviving pool. -/
theorem afterRow_mono {score : V → ℕ} (hinj : Function.Injective score)
    {s S : Finset V} (h : s ⊆ S) (N : Finset V) : afterRow score s N ⊆ afterRow score S N := by
  intro x hx
  obtain ⟨hxs,hnot⟩ := mem_afterRow.mp hx
  refine mem_afterRow.mpr ⟨h hxs, fun heq => hnot ?_⟩
  obtain ⟨hxS,hmin⟩ := pick_spec heq
  exact (pick_eq_some_iff hinj _ x).2 ⟨Finset.mem_inter.mpr ⟨hxs,(Finset.mem_inter.mp hxS).2⟩,
    fun y hy => hmin y (Finset.inter_subset_inter_right h hy)⟩

/-- Pool immediately before row `t` arrives. -/
noncomputable def free (score : V → ℕ) (rows : ℕ → Finset V) (start : Finset V) : ℕ → Finset V
  | 0 => start
  | t+1 => afterRow score (free score rows start t) (rows t)

/-- Ranking's matching decision on row `t`. -/
noncomputable def decision (score : V → ℕ) (rows : ℕ → Finset V) (start : Finset V) (t : ℕ) :
    Option V := pick score (free score rows start t ∩ rows t)

theorem free_antitone (score : V → ℕ) (rows : ℕ → Finset V) (start : Finset V) :
    Antitone (free score rows start) :=
  antitone_nat_of_succ_le fun _ => Finset.filter_subset ..

theorem free_mono {score : V → ℕ} (hinj : Function.Injective score) (rows : ℕ → Finset V)
    {s S : Finset V} (h : s ⊆ S) (t : ℕ) : free score rows s t ⊆ free score rows S t := by
  induction t with
  | zero => exact h
  | succ t ih => exact afterRow_mono hinj ih _

theorem mem_free_succ {score : V → ℕ} {rows : ℕ → Finset V} {start : Finset V} {t : ℕ} {x : V} :
    x ∈ free score rows start (t+1) ↔ x ∈ free score rows start t ∧ decision score rows start t ≠ some x :=
  mem_afterRow

theorem decision_injective {score : V → ℕ} {rows : ℕ → Finset V} {start : Finset V}
    {s t : ℕ} {x : V} (hs : decision score rows start s = some x)
    (ht : decision score rows start t = some x) : s = t := by
  have impossible (u v : ℕ) (huv : u < v) (hu : decision score rows start u = some x)
      (hv : decision score rows start v = some x) : False := by
    have hx := (Finset.mem_inter.mp (pick_spec hv).1).1
    exact (mem_free_succ.mp (free_antitone score rows start huv hx)).2 hu
  rcases lt_trichotomy s t with h | h | h
  · exact (impossible _ _ h hs ht).elim
  · exact h
  · exact (impossible _ _ h ht hs).elim

private theorem pick_erase {score : V → ℕ} (hinj : Function.Injective score)
    {s N : Finset V} {v : V} (h : pick score (s ∩ N) ≠ some v) :
    pick score (s.erase v ∩ N) = pick score (s ∩ N) := by
  cases hp : pick score (s ∩ N) with
  | none =>
    apply pick_eq_none.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hx' := Finset.inter_subset_inter_right (Finset.erase_subset v s) hx
    simp [pick_eq_none.mp hp] at hx'
  | some x =>
    obtain ⟨hx,hmin⟩ := pick_spec hp
    obtain ⟨hxs,hxN⟩ := Finset.mem_inter.mp hx
    have hxv : x ≠ v := fun heq => h (heq ▸ hp)
    exact (pick_eq_some_iff hinj _ _).2 ⟨Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hxv,hxs⟩,hxN⟩,
      fun _ hy => hmin _ (Finset.inter_subset_inter_right (Finset.erase_subset v s) hy)⟩

/-- Until the full run matches `v`, the deleted run makes exactly the same
choices. This is stronger than pool containment. -/
theorem free_erase_of_unmatched {score : V → ℕ} (hinj : Function.Injective score)
    (rows : ℕ → Finset V) (start : Finset V) (v : V) (t : ℕ)
    (hv : v ∈ free score rows start t) :
    free score rows (start.erase v) t = (free score rows start t).erase v := by
  induction t with
  | zero => rfl
  | succ t ih =>
    obtain ⟨hv,hskip⟩ := mem_free_succ.mp hv
    have heq := pick_erase hinj (show pick score (free score rows start t ∩ rows t) ≠ some v from hskip)
    ext x
    simp only [mem_free_succ, decision, ih hv, heq, Finset.mem_erase]
    tauto

omit [DecidableEq V] in
/-- Decisions on a pool depend only on the order of that pool's elements. -/
theorem pick_congr_order {p q : V → ℕ} (hp : Function.Injective p) (hq : Function.Injective q)
    (s : Finset V) (h : ∀ x ∈ s, ∀ y ∈ s, p x ≤ p y ↔ q x ≤ q y) :
    pick p s = pick q s := by
  cases hx : pick p s with
  | none => exact (pick_eq_none.mpr (pick_eq_none.mp hx)).symm
  | some x =>
    obtain ⟨hxs,hmin⟩ := (pick_eq_some_iff hp _ _).1 hx
    exact ((pick_eq_some_iff hq s x).2 ⟨hxs,fun y hy => (h x hxs y hy).1 (hmin y hy)⟩).symm

theorem free_congr_order {p q : V → ℕ} (hp : Function.Injective p) (hq : Function.Injective q)
    (rows : ℕ → Finset V) (s : Finset V) (h : ∀ x ∈ s, ∀ y ∈ s, p x ≤ p y ↔ q x ≤ q y) (t : ℕ) :
    free p rows s t = free q rows s t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hsub : free q rows s t ⊆ s := free_antitone q rows s (Nat.zero_le t)
    have heq := pick_congr_order hp hq (free q rows s t ∩ rows t)
      (fun x hx y hy => h x (hsub (Finset.mem_inter.mp hx).1) y (hsub (Finset.mem_inter.mp hy).1))
    simp only [free, afterRow, ih, heq]

theorem decision_congr_order {p q : V → ℕ} (hp : Function.Injective p) (hq : Function.Injective q)
    (rows : ℕ → Finset V) (s : Finset V) (h : ∀ x ∈ s, ∀ y ∈ s, p x ≤ p y ↔ q x ≤ q y) (t : ℕ) :
    decision p rows s t = decision q rows s t := by
  unfold decision
  rw [free_congr_order hp hq rows s h t]
  have hsub : free q rows s t ⊆ s := free_antitone q rows s (Nat.zero_le t)
  exact pick_congr_order hp hq _ (fun x hx y hy =>
    h x (hsub (Finset.mem_inter.mp hx).1) y (hsub (Finset.mem_inter.mp hy).1))

/-- If the deleted run matches a row, the full run matches it at a priority
at least as good. -/
theorem match_le_deleted {score : V → ℕ} (hinj : Function.Injective score)
    (rows : ℕ → Finset V) (start : Finset V) (v : V) {t : ℕ} {w : V}
    (h : decision score rows (start.erase v) t = some w) :
    ∃ x, decision score rows start t = some x ∧ score x ≤ score w := by
  have hw := (pick_spec h).1
  have hw' : w ∈ free score rows start t ∩ rows t :=
    Finset.inter_subset_inter_right (free_mono hinj rows (Finset.erase_subset v start) t) hw
  cases hp : decision score rows start t with
  | none => simp [pick_eq_none.mp hp] at hw'
  | some x => exact ⟨x,rfl,(pick_spec hp).2 w hw'⟩

/-- Critical-rank implication. If `v` beats the deleted run's choice (or
the deleted run skips), an edge to this row guarantees that `v` has been
matched by the end of the row. -/
theorem matched_above_threshold {score : V → ℕ} (hinj : Function.Injective score)
    (rows : ℕ → Finset V) (start : Finset V) {v : V} {t : ℕ} (hedge : v ∈ rows t)
    (hbetter : ∀ w, decision score rows (start.erase v) t = some w → score v < score w) :
    v ∉ free score rows start (t+1) := by
  intro hv
  obtain ⟨hv,hskip⟩ := mem_free_succ.mp hv
  have heq : decision score rows (start.erase v) t = decision score rows start t := by
    unfold decision
    rw [free_erase_of_unmatched hinj rows start v t hv]
    exact pick_erase hinj hskip
  have hvN := Finset.mem_inter.mpr ⟨hv,hedge⟩
  cases hp : decision score rows start t with
  | none => simp [pick_eq_none.mp hp] at hvN
  | some w => exact (hbetter w (heq.trans hp)).not_ge ((pick_spec hp).2 v hvN)

end GenLimit.DenseGeneration.Matching
