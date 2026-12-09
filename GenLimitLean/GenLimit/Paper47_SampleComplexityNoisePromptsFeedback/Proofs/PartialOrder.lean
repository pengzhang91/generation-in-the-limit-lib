import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Proofs.Common

/-!
# Paper 47 proofs: partially-ordered automata (Theorem 2)

Blueprint ids PO0–PO2: runs of an NFA, the change count of a PONFA run, and
the length bound for words in a finite intersection of PO languages.
-/

namespace GenLimit.SampleComplexityNPF.Proofs

open GenLimit.Generic GenLimit.ComplexityBarriers GenLimit.SampleComplexityNPF
open scoped Classical

variable {σ : Type*}

/-- PO0: membership in `evalFrom` is the existence of a run. -/
theorem mem_evalFrom_iff_run {Q : Type*} (M : NFA σ Q) (w : List σ) :
    ∀ (S : Set Q) (q : Q), q ∈ M.evalFrom S w ↔
      ∃ run : ℕ → Q, run 0 ∈ S ∧
        (∀ i (h : i < w.length), run (i + 1) ∈ M.step (run i) w[i]) ∧ run w.length = q := by
  induction w with
  | nil =>
    intro S q
    simp only [NFA.evalFrom_nil, List.length_nil, Nat.not_lt_zero, IsEmpty.forall_iff,
      implies_true, true_and]
    constructor
    · intro h
      exact ⟨fun _ => q, h, rfl⟩
    · rintro ⟨run, h0, rfl⟩
      exact h0
  | cons a w ih =>
    intro S q
    rw [NFA.evalFrom_cons, ih]
    constructor
    · rintro ⟨run, h0, hstep, hend⟩
      obtain ⟨p, hp, hpa⟩ := NFA.mem_stepSet.mp h0
      refine ⟨fun i => Nat.casesOn i p run, hp, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero => exact hpa
        | succ i => exact hstep i (by simp at hi; omega)
      · exact hend
    · rintro ⟨run, h0, hstep, hend⟩
      refine ⟨fun i => run (i + 1), NFA.mem_stepSet.mpr ⟨run 0, h0, hstep 0 (by simp)⟩, ?_,
        hend⟩
      intro i hi
      exact hstep (i + 1) (by simp; omega)

/-- PO0': composing runs. -/
theorem mem_evalFrom_append {Q : Type*} (M : NFA σ Q) {S : Set Q} {q r : Q} {u v : List σ}
    (hq : q ∈ M.evalFrom S u) (hr : r ∈ M.evalFrom {q} v) : r ∈ M.evalFrom S (u ++ v) := by
  have e : M.evalFrom S (u ++ v) = M.evalFrom (M.evalFrom S u) v := by
    simp only [NFA.evalFrom, List.foldl_append]
  rw [e]
  obtain ⟨run, h0, hstep, hend⟩ := (mem_evalFrom_iff_run M v {q} r).mp hr
  rw [Set.mem_singleton_iff] at h0
  exact (mem_evalFrom_iff_run M v _ r).mpr ⟨run, h0 ▸ hq, hstep, hend⟩

/-- PO1: a run of a PONFA with `q` states changes state at most `q - 1`
times (it never returns to a state it has left). -/
theorem po_run_change_count {q : ℕ} (M : NFA σ (Fin q)) (hM : IsPartiallyOrdered M)
    (w : List σ) (run : ℕ → Fin q)
    (hrun : ∀ i (h : i < w.length), run (i + 1) ∈ M.step (run i) w[i]) :
    ((Finset.range w.length).filter fun i => run (i + 1) ≠ run i).card ≤ q - 1 := by
  have hreach : ∀ i j, i ≤ j → j ≤ w.length → Reaches M (run i) (run j) := by
    intro i j hij hj
    induction j with
    | zero =>
      obtain rfl : i = 0 := by omega
      exact ⟨[], by simp⟩
    | succ j ih =>
      rcases Nat.lt_or_ge i (j + 1) with h | h
      · obtain ⟨u, hu⟩ := ih (by omega) (by omega)
        refine ⟨u ++ [w[j]], ?_⟩
        rw [NFA.evalFrom_append_singleton, NFA.mem_stepSet]
        exact ⟨run j, hu, hrun j (by omega)⟩
      · obtain rfl : i = j + 1 := by omega
        exact ⟨[], by simp⟩
  have hsub : ((Finset.range w.length).filter fun i => run (i + 1) ≠ run i).image
      (fun i => run (i + 1)) ⊆ Finset.univ.erase (run 0) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_filter, Finset.mem_range] at hi
    refine Finset.mem_erase.mpr ⟨fun h0 => hi.2 ?_, Finset.mem_univ _⟩
    have h1 := hreach 0 i (Nat.zero_le _) (by omega)
    have h2 := hreach i (i + 1) (by omega) (by omega)
    rw [h0] at h2
    have := hM _ _ h1 h2
    rw [h0, this]
  have hinj : Set.InjOn (fun i => run (i + 1))
      ↑((Finset.range w.length).filter fun i => run (i + 1) ≠ run i) := by
    intro i hi j hj hij
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hi hj hij
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have h1 := hreach (i + 1) j (by omega) (by omega)
      have h2 := hreach j (j + 1) (by omega) (by omega)
      rw [hij] at h1
      rw [← hij] at h2
      have := hM _ _ h2 (by rw [hij]; exact h1)
      exact hj.2 (by rw [this, hij])
    · have h1 := hreach (j + 1) i (by omega) (by omega)
      have h2 := hreach i (i + 1) (by omega) (by omega)
      rw [← hij] at h1
      rw [hij] at h2
      have := hM _ _ h2 (by rw [← hij]; exact h1)
      exact hi.2 (by rw [this, ← hij])
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin] at this
  exact this

/-- PO2: in a finite intersection of PO languages, each recognized by a
PONFA with at most `s` states, every word has length at most `|F|(s-1)`
(otherwise a letter read in a common self-loop can be pumped). -/
theorem po_finite_intersection_short (F : Finset (Set (List σ))) (s : ℕ)
    (hpo : ∀ L ∈ F, POAtMost s L) (S : Set (Set (List σ))) (hS : S ⊆ ↑F)
    (hfin : (Support.classIntersection S).Finite) :
    ∀ w ∈ Support.classIntersection S, w.length ≤ F.card * (s - 1) := by
  intro w hw
  by_contra hlong
  push_neg at hlong
  have hrun : ∀ L ∈ S, ∃ q : ℕ, q ≤ s ∧ ∃ M : NFA σ (Fin q), IsPartiallyOrdered M ∧
      M.accepts = L ∧ ∃ run : ℕ → Fin q, run 0 ∈ M.start ∧
        (∀ i (h : i < w.length), run (i + 1) ∈ M.step (run i) w[i]) ∧
          run w.length ∈ M.accept := by
    intro L hL
    obtain ⟨q, hq, M, hPO, hM⟩ := hpo L (hS hL)
    have hwL : w ∈ M.accepts := hM ▸ hw L hL
    obtain ⟨S0, hS0, hS0e⟩ := NFA.mem_accepts.mp hwL
    obtain ⟨run, h0, hstep, hend⟩ := (mem_evalFrom_iff_run M w M.start S0).mp hS0e
    exact ⟨q, hq, M, hPO, hM, run, h0, hstep, hend ▸ hS0⟩
  choose q hq M hPO hM run h0 hstep hend using hrun
  set S' : Finset (Set (List σ)) := F.filter (· ∈ S)
  let C : Set (List σ) → Finset ℕ := fun L =>
    if hL : L ∈ S then
      (Finset.range w.length).filter (fun i => run L hL (i + 1) ≠ run L hL i)
    else ∅
  have hC : ∀ L, (C L).card ≤ s - 1 := by
    intro L
    by_cases hL : L ∈ S
    · simp only [C, dif_pos hL]
      exact (po_run_change_count (M L hL) (hPO L hL) w (run L hL) (hstep L hL)).trans
        (by have := hq L hL; omega)
    · simp [C, hL]
  have hbad : (S'.biUnion C).card < w.length := by
    have h1 := Finset.card_biUnion_le (s := S') (t := C)
    have h2 : ∑ L ∈ S', (C L).card ≤ S'.card * (s - 1) := by
      have := Finset.sum_le_sum (fun L (_ : L ∈ S') => hC L)
      simpa [Finset.sum_const, smul_eq_mul] using this
    have h3 : S'.card ≤ F.card := Finset.card_filter_le _ _
    have h4 := Nat.mul_le_mul_right (s - 1) h3
    omega
  obtain ⟨i, hi, hgood⟩ : ∃ i, i < w.length ∧ i ∉ S'.biUnion C := by
    by_contra hcon
    push_neg at hcon
    have hsub : Finset.range w.length ⊆ S'.biUnion C :=
      fun i hi => hcon i (Finset.mem_range.mp hi)
    have := Finset.card_le_card hsub
    simp only [Finset.card_range] at this
    omega
  have hstay : ∀ L (hL : L ∈ S), run L hL (i + 1) = run L hL i := by
    intro L hL
    by_contra hne
    apply hgood
    rw [Finset.mem_biUnion]
    refine ⟨L, Finset.mem_filter.mpr ⟨hS hL, hL⟩, ?_⟩
    simp only [C, dif_pos hL, Finset.mem_filter, Finset.mem_range]
    exact ⟨hi, hne⟩
  let pump : ℕ → List σ := fun j => w.take i ++ (List.replicate j w[i] ++ w.drop i)
  have hpump : ∀ j, pump j ∈ Support.classIntersection S := by
    intro j L hL
    rw [← hM L hL]
    apply NFA.mem_accepts.mpr
    refine ⟨run L hL w.length, hend L hL, ?_⟩
    have p1 : run L hL i ∈ (M L hL).evalFrom (M L hL).start (w.take i) := by
      refine (mem_evalFrom_iff_run _ _ _ _).mpr ⟨run L hL, h0 L hL, fun k hk => ?_, ?_⟩
      · have hk' : k < i := by simp at hk; omega
        simpa [List.getElem_take] using hstep L hL k (by omega)
      · rw [List.length_take, Nat.min_eq_left hi.le]
    have p2 : run L hL i ∈ (M L hL).evalFrom {run L hL i} (List.replicate j w[i]) := by
      refine (mem_evalFrom_iff_run _ _ _ _).mpr ⟨fun _ => run L hL i, rfl, fun k hk => ?_, rfl⟩
      have := hstep L hL i hi
      rw [hstay L hL] at this
      simpa using this
    have p3 : run L hL w.length ∈ (M L hL).evalFrom {run L hL i} (w.drop i) := by
      refine (mem_evalFrom_iff_run _ _ _ _).mpr
        ⟨fun k => run L hL (i + k), by simp, fun k hk => ?_, ?_⟩
      · have hk' : i + k < w.length := by simp at hk; omega
        have := hstep L hL (i + k) hk'
        simpa [List.getElem_drop, Nat.add_assoc] using this
      · simp only [List.length_drop]
        rw [Nat.add_sub_cancel' hi.le]
    exact mem_evalFrom_append _ p1 (mem_evalFrom_append _ p2 p3)
  have hinj : Function.Injective pump := by
    intro j j' h
    have := congrArg List.length h
    simp [pump] at this
    omega
  exact Set.infinite_of_injective_forall_mem hinj hpump hfin

end GenLimit.SampleComplexityNPF.Proofs
