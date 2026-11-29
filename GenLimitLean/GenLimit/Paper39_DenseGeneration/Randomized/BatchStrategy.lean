import GenLimit.Paper39_DenseGeneration.Randomized.BatchMachine

/-! # Measurability and finite-history implementation of the batch scan -/

namespace GenLimit.DenseGeneration.Randomized.Batch
open Blocks MeasureTheory
open scoped Classical
variable {O : OracleFamily} {Ω : Type*} [MeasurableSpace Ω]

theorem pick_prefix (q : ℕ) (rule : Rule O) {a a' : ℕ → ℕ} (s : ℕ) (u : Finset ℕ)
    (h : ∀ i ≤ s/q, a i = a' i) : pickSlot q rule a s u = pickSlot q rule a' s u := by
  have hb := run_eq_of_input_prefix rule (s/q) (fun i hi => h i hi.le)
  simp only [pickSlot,play,Blocks.decision,hb,decision_prefix O.language _ h,
    move_prefix rule (s/q) _ _ h,h _ le_rfl,
    sample_eq_of_eq_on_prefix (t := s/q+1) (fun i hi => h i (by omega))]

theorem used_prefix (q : ℕ) (rule : Rule O) {a a' : ℕ → ℕ} (s : ℕ)
    (h : ∀ i ≤ s/q, a i = a' i) : used q rule a s = used q rule a' s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have h' (i : ℕ) (hi : i ≤ s/q) := h i (hi.trans (Nat.div_le_div_right (Nat.le_succ _)))
    simp only [used,ih h',pick_prefix q rule s _ h']

theorem announce_prefix (q : ℕ) (rule : Rule O) {a a' : ℕ → ℕ} (s : ℕ)
    (h : ∀ i ≤ s/q, a i = a' i) : announce q rule a s = announce q rule a' s := by
  unfold announce
  rw [used_prefix q rule s h,pick_prefix q rule s _ h]

local instance : MeasurableSpace (Finset ℕ) := ⊤
local instance : MeasurableSingletonClass (Finset ℕ) := ⟨fun _ => trivial⟩

variable (q : ℕ) (rules : Ω → Rule O) (hr : MeasurableRule rules)
include hr

private theorem measurable_pick (a : ℕ → ℕ) (s : ℕ) (u : Ω → Finset ℕ) (hu : Measurable u) :
    Measurable (fun ω => pickSlot q (rules ω) a s (u ω)) := by
  let t := s/q
  let f (p : (Book × Blocks.Move) × Finset ℕ) := select O
    (PatientMachine.decide O.language a t p.1.1.scopeState).focus p.1.1 (a t) p.1.2 (sample a (t+1) ∪ p.2)
  exact (measurable_of_countable f).comp
    (((measurable_run rules hr a t).prodMk (measurable_play rules hr a t)).prodMk hu)

private theorem measurable_used (a : ℕ → ℕ) (s : ℕ) : Measurable (fun ω => used q (rules ω) a s) := by
  induction s with
  | zero => exact measurable_const
  | succ s ih =>
    exact (measurable_of_countable (fun p : ℕ × Finset ℕ => insert p.1 p.2)).comp
      ((measurable_pick q rules hr a s _ ih).prodMk ih)

theorem measurable_announce (a : ℕ → ℕ) (s : ℕ) : Measurable (fun ω => announce q (rules ω) a s) :=
  measurable_pick q rules hr a s _ (measurable_used q rules hr a s)

noncomputable def machine : Strategy q Ω := fun j => {
  play := fun n hist ω => match n with
    | 0 => 0
    | t+1 => announce q (rules ω) (fun i => if h : i < t+1 then hist ⟨i,h⟩ else 0) (j.val+q*t)
  measurable_play := fun n hist => by
    cases n with
    | zero => exact measurable_const
    | succ t => exact measurable_announce q rules hr _ _ }

theorem machine_output (hq : 0 < q) (a : ℕ → ℕ) (s : ℕ) (ω : Ω) :
    output hq (machine q rules hr) a s ω = announce q (rules ω) a s := by
  change announce q (rules ω) (fun i => if _ : i < s/q+1 then a i else 0) (s%q+q*(s/q)) = _
  rw [Nat.add_comm (s%q), Nat.div_add_mod]
  apply announce_prefix
  intro i hi
  simp [Nat.lt_succ_of_le hi]

end GenLimit.DenseGeneration.Randomized.Batch
