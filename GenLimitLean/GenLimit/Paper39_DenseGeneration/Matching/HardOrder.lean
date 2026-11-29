import GenLimit.Paper39_DenseGeneration.Matching.BatchPotential
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# An oblivious hard order for a finite block

A seeded policy reads the deletion history including the current deletion.
It may output any natural number. Repetitions and outputs outside the block
earn no new credit. We choose an order using only probabilities on the seed
space. The resulting list is fixed before a seed is sampled.
-/

namespace GenLimit.DenseGeneration.Matching.Triangular

open MeasureTheory
open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A policy on a triangular graph can reconstruct the revealed rows from
the labels deleted so far. A single seed may influence all its decisions. -/
structure Policy (Ω : Type*) [MeasurableSpace Ω] where
  action : List ℕ → Ω → ℕ
  measurable_action : ∀ h, Measurable (action h)

variable (P : Policy Ω)

/-- Seed event of outputting a particular column at this history. -/
def hit (h : List ℕ) (x : ℕ) : Set Ω := P.action h ⁻¹' {x}

theorem measurable_hit (h : List ℕ) (x : ℕ) : MeasurableSet (hit P h x) :=
  P.measurable_action h (measurableSet_singleton x)

/-- The policy wins `y` during the indicated continuation, stopping at its
first deletion. Earlier actions are accounted for separately. -/
def winsDuring (h : List ℕ) (order : List ℕ) (y : ℕ) : Set Ω :=
  match order with
  | [] => ∅
  | x :: xs => if x = y then ∅ else hit P (h ++ [x]) y ∪ winsDuring (h ++ [x]) xs y

theorem measurable_winsDuring (h order : List ℕ) (y : ℕ) :
    MeasurableSet (winsDuring P h order y) := by
  induction order generalizing h with
  | nil => exact MeasurableSet.empty
  | cons x xs ih =>
    simp only [winsDuring]
    split
    · exact MeasurableSet.empty
    · exact (measurable_hit P _ _).union (ih _)

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- All slots share the same seed and the same finite history. -/
def hits {q : ℕ} (slots : Fin q → Policy Ω) (h : List ℕ) (x : ℕ) : Set Ω :=
  ⋃ j, hit (slots j) h x

def wins {q : ℕ} (slots : Fin q → Policy Ω) (h L : List ℕ) (x : ℕ) : Set Ω :=
  ⋃ j, winsDuring (slots j) h L x

theorem wins_cons {q : ℕ} (slots : Fin q → Policy Ω) (h L : List ℕ) (x y : ℕ) :
    wins slots h (x::L) y = if x = y then ∅ else hits slots (h++[x]) y ∪ wins slots (h++[x]) L y := by
  ext ω
  by_cases heq : x = y <;> simp [wins,hits,winsDuring,heq,exists_or]

theorem hit_budget {q : ℕ} (slots : Fin q → Policy Ω) (h : List ℕ) (R : Finset ℕ) :
    ∑ y ∈ R, μ.real (hits slots h y) ≤ q := by
  calc
    _ ≤ ∑ y ∈ R, ∑ j, μ.real (hit (slots j) h y) :=
      Finset.sum_le_sum fun y _ => measureReal_iUnion_fintype_le _
    _ = ∑ j, ∑ y ∈ R, μ.real (hit (slots j) h y) := Finset.sum_comm
    _ ≤ ∑ _j : Fin q, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      unfold hit
      rw [sum_measureReal_preimage_singleton R (fun y _ => measurable_hit (slots j) h y)]
      exact measureReal_le_one
    _ = _ := by simp

private theorem hard_order_aux {q : ℕ} (slots : Fin q → Policy Ω) (hq : 0 < q) (k : ℕ) (hk : 0 < k) (S : Finset ℕ) (h : List ℕ)
    (F : ℕ → Set Ω) (hF : ∀ y, MeasurableSet (F y)) :
    ∃ L : List ℕ, L.Nodup ∧ L.toFinset = S ∧
      ∑ y ∈ S, μ.real (F y ∩ wins slots h L y) ≤
        Batch.potential q k S.card (∑ y ∈ S, μ.real (F y)) := by
  classical
  induction S using Finset.strongInductionOn generalizing h F with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · exact ⟨[],by simp,by simp,by simp [Batch.potential_zero]⟩
    obtain ⟨x,hx,hmax⟩ := S.exists_max_image (fun y => μ.real (F y)) hS
    let R := S.erase x
    let h' := h ++ [x]
    let H (y : ℕ) := hits slots h' y
    let F' (y : ℕ) := F y \ H y
    have hmH (y : ℕ) : MeasurableSet (H y) := MeasurableSet.iUnion fun j => measurable_hit (slots j) _ _
    have hmF (y : ℕ) : MeasurableSet (F' y) := (hF y).diff (hmH y)
    obtain ⟨L,hn,he,hr⟩ := ih R (Finset.erase_ssubset hx) h' F' hmF
    have hxR : x ∉ R := Finset.notMem_erase x S
    have hxn : x ∉ L := by simpa [← he] using hxR
    refine ⟨x::L,List.nodup_cons.mpr ⟨hxn,hn⟩,by simp [he,R,Finset.insert_erase hx],?_⟩
    let w := ∑ y ∈ R, μ.real (F y ∩ H y)
    let old := ∑ y ∈ S, μ.real (F y)
    let rest := ∑ y ∈ R, μ.real (F y)
    let next := ∑ y ∈ R, μ.real (F' y)
    have hw : w ≤ q := by
      calc
        _ ≤ ∑ y ∈ R, μ.real (H y) := Finset.sum_le_sum fun _ _ => measureReal_mono Set.inter_subset_right
        _ ≤ _ := hit_budget μ slots h' R
    have hcard : R.card + 1 = S.card := Finset.card_erase_add_one hx
    have htotal : rest + μ.real (F x) = old := Finset.sum_erase_add S _ hx
    have hsum : next + w = rest := by
      dsimp only [next,w,rest,F']
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => measureReal_diff_add_inter (hmH y)
    have havg : old ≤ (R.card + 1 : ℝ) * μ.real (F x) := by
      have ha := Finset.sum_le_sum (s := S) hmax
      simpa only [Finset.sum_const,nsmul_eq_mul,← hcard,Nat.cast_add,Nat.cast_one] using ha
    have hdel : next+w ≤ (R.card : ℝ)/((R.card : ℝ)+1)*old := by
      rw [hsum, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith [congrArg (fun a : ℝ => (R.card : ℝ)*a) htotal]
    have hpot := Batch.potential_step hq hk (before := old) (after := next) (w := w)
      (Finset.sum_nonneg fun _ _ => measureReal_nonneg) hw hdel
    rw [hcard] at hpot
    have hdecomp (y : ℕ) (hy : y ∈ R) :
        μ.real (F y ∩ wins slots h (x::L) y) =
          μ.real (F y ∩ H y) + μ.real (F' y ∩ wins slots h' L y) := by
      have hxy := (Finset.mem_erase.mp hy).1.symm
      have sets : F y ∩ wins slots h (x::L) y =
          (F y ∩ H y) ∪ (F' y ∩ wins slots h' L y) := by
        ext ω
        simp only [wins_cons, if_neg hxy, Set.mem_inter_iff,Set.mem_union,Set.mem_diff,F',H,h']
        tauto
      rw [sets,measureReal_union]
      · exact Set.disjoint_left.mpr fun _ ha hb => hb.1.2 ha.2
      · exact (hmF y).inter (MeasurableSet.iUnion fun j => measurable_winsDuring (slots j) h' L y)
    have hfirst : μ.real (F x ∩ wins slots h (x::L) x) = 0 := by simp [wins_cons]
    calc
      _ = ∑ y ∈ R, μ.real (F y ∩ wins slots h (x::L) y) := by
        simpa only [hfirst,add_zero] using
          (Finset.sum_erase_add S (fun y => μ.real (F y ∩ wins slots h (x::L) y)) hx).symm
      _ = w + ∑ y ∈ R, μ.real (F' y ∩ wins slots h' L y) := by
        rw [Finset.sum_congr rfl hdecomp, Finset.sum_add_distrib]
      _ ≤ _ := (add_le_add_left hr w).trans hpot

/-- A seed-independent permutation of the block with bounded expected wins.
The preceding history may be fixed arbitrarily. -/
theorem hard_batch_order {q : ℕ} (slots : Fin q → Policy Ω) (hq : 0 < q) (S : Finset ℕ) (h : List ℕ) :
    ∃ L : List ℕ, L.Nodup ∧ L.toFinset = S ∧
      ∑ y ∈ S, μ.real (wins slots h L y) ≤ Batch.cap q S.card := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨[],by simp,by simp,by simp [Batch.cap]⟩
  obtain ⟨L,hn,he,hc⟩ := hard_order_aux μ slots hq (Batch.cutoff q S.card) (Batch.cutoff_pos q (Finset.card_pos.mpr hS))
    S h (fun _ => Set.univ) (fun _ => MeasurableSet.univ)
  exact ⟨L,hn,he,by simpa [Batch.cap] using hc⟩

/-- A seed-independent permutation of the block with bounded expected wins.
The preceding history may be fixed arbitrarily. -/
theorem hard_order (S : Finset ℕ) (h : List ℕ) :
    ∃ L : List ℕ, L.Nodup ∧ L.toFinset = S ∧
      ∑ y ∈ S, μ.real (winsDuring P h L y) ≤ cap S.card := by
  simpa [wins,Set.iUnion_const,Batch.cap,Batch.potential,Batch.cutoff,cap,cutoff] using
    hard_batch_order μ (fun _ : Fin 1 => P) (by decide) S h

end GenLimit.DenseGeneration.Matching.Triangular
