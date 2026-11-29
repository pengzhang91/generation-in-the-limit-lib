import GenLimit.Paper39_DenseGeneration.Randomized.HardBlock

/-! # Several announcements after each observation

A vector of finite-history operators reads one common random seed. Slot
`s % q` of the current round reads the same prefix as its other slots.
Repeating each observation in the slot clock preserves strict ownership.
-/

namespace GenLimit.DenseGeneration.Randomized.Batch

open MeasureTheory Matching.Triangular
open scoped Classical

variable {q : ℕ} {Ω : Type*} [MeasurableSpace Ω]

abbrev Strategy (q : ℕ) (Ω : Type*) [MeasurableSpace Ω] := Fin q → Randomized.Strategy Ω

def presentation (q : ℕ) (a : ℕ → ℕ) (s : ℕ) := a (s/q)

def output (hq : 0 < q) (G : Strategy q Ω) (a : ℕ → ℕ) (s : ℕ) : Ω → ℕ :=
  (G ⟨s%q,Nat.mod_lt _ hq⟩).output a (s/q)

theorem measurable_output (hq : 0 < q) (G : Strategy q Ω) (a : ℕ → ℕ) (s : ℕ) :
    Measurable (output hq G a s) := (G _).measurable_output a _

theorem win_slots (hq : 0 < q) (G : Strategy q Ω) (a : ℕ → ℕ) (y : ℕ) :
    winEvent (presentation q a) (output hq G a) y = ⋃ j, winEvent a ((G j).output a) y := by
  ext ω
  simp only [winEvent,Set.mem_iUnion,Set.mem_setOf_eq,GeneratorFirst,output,presentation]
  constructor
  · rintro ⟨s,hout,hfree⟩
    refine ⟨_,s/q,hout,fun u hu => ?_⟩
    have he : u*q ≤ s := Nat.le_trans (Nat.mul_le_mul_right q hu) (Nat.div_mul_le_self s q)
    simpa [Nat.mul_div_cancel _ hq] using hfree (u*q) he
  · rintro ⟨j,t,hout,hfree⟩
    have hd : (j.val + q*t)/q = t := by rw [Nat.add_mul_div_left _ _ hq,Nat.div_eq_of_lt j.isLt,zero_add]
    have hm : (j.val + q*t)%q = j.val := by simp [Nat.mod_eq_of_lt j.isLt]
    refine ⟨j.val+q*t,?_,fun u hu => hfree (u/q) ((Nat.div_le_div_right hu).trans_eq hd)⟩
    simpa only [hd,show (⟨(j.val+q*t)%q,Nat.mod_lt _ hq⟩ : Fin q) = j from Fin.ext hm] using hout

theorem hard_block (hq : 0 < q) (G : Strategy q Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h : List ℕ) (S : Finset ℕ) :
    ∃ L : List ℕ, L.Nodup ∧ L.toFinset = S ∧
      ∀ a : ℕ → ℕ, inputPrefix a (h.length+L.length) = h++L →
        expectedCount (presentation q a) (output hq G a) μ S ≤
          q * (h.length : ℝ) + Matching.Batch.cap q S.card := by
  let P (j : Fin q) := (G j).policy
  obtain ⟨L,hn,he,hb⟩ := hard_batch_order μ P hq S h
  refine ⟨L,hn,he,fun a ha => ?_⟩
  have early : ∑ y ∈ S, μ.real (wins P [] h y) ≤ q*(h.length : ℝ) := by
    calc
      _ ≤ ∑ y ∈ S, ∑ j, μ.real (winsDuring (P j) [] h y) :=
        Finset.sum_le_sum fun _ _ => measureReal_iUnion_fintype_le _
      _ = ∑ j, ∑ y ∈ S, μ.real (winsDuring (P j) [] h y) := Finset.sum_comm
      _ ≤ ∑ _j : Fin q, (h.length : ℝ) := Finset.sum_le_sum fun j _ => expected_wins_le_rounds (P j) μ S [] h
      _ = _ := by simp
  calc
    _ ≤ ∑ y ∈ S, (μ.real (wins P [] h y) + μ.real (wins P h L y)) := by
      apply Finset.sum_le_sum
      intro y hy
      have hym : y ∈ L := List.mem_toFinset.mp (he ▸ hy)
      have hh : y ∈ inputPrefix a (h.length+L.length) := ha ▸ List.mem_append_right _ hym
      rw [win_slots hq]
      apply (measureReal_mono ?_).trans (measureReal_union_le _ _)
      intro ω hw
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hw
      rw [winEvent_eq_prefix (G j) a _ _ hh,ha] at hj
      rcases winsDuring_append_subset (P j) [] h L y hj with h₁ | h₂
      · exact Or.inl (Set.mem_iUnion.mpr ⟨j,h₁⟩)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨j,h₂⟩)
    _ ≤ _ := by rw [Finset.sum_add_distrib]; exact add_le_add early hb

end GenLimit.DenseGeneration.Randomized.Batch
