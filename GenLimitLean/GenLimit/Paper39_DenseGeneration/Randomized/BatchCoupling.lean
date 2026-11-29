import GenLimit.Paper39_DenseGeneration.Randomized.BatchMachine
import GenLimit.Paper39_DenseGeneration.Randomized.BatchBlock

/-! # Coupling the finite repeated-row Ranking game to the full play -/

namespace GenLimit.DenseGeneration.Randomized.Batch
open Blocks
open scoped Classical

variable {m q : ℕ}

private def index (hq : 0 < q) (s : Fin (m*q)) : Fin m :=
  ⟨s.val/q,(Nat.div_lt_iff_lt_mul hq).2 s.isLt⟩

private def clock (hq : 0 < q) (d : Fin m → ℕ) (s : Fin (m*q)) :=
  s.val%q + q*d (index hq s)

private theorem clock_round (hq : 0 < q) (d : Fin m → ℕ) (s : Fin (m*q)) :
    clock hq d s / q = d (index hq s) := by
  simp [clock,Nat.add_mul_div_left _ _ hq,Nat.div_eq_of_lt (Nat.mod_lt _ hq)]

private theorem clock_strict (hq : 0 < q) (d : Fin m → ℕ) (hd : StrictMono d) :
    StrictMono (clock hq d) := by
  intro s t h
  have hle : index hq s ≤ index hq t := Nat.div_le_div_right h.le
  rcases eq_or_lt_of_le hle with he | hl
  · have he' := congrArg Fin.val he
    change s.val/q = t.val/q at he'
    have hs := Nat.div_add_mod s.val q
    rw [he'] at hs
    have ht := Nat.div_add_mod t.val q
    simp only [clock,he,add_lt_add_iff_right]
    change s.val < t.val at h
    omega
  · have hh := Nat.mul_le_mul_left q (Nat.succ_le_of_lt (hd hl))
    rw [Nat.mul_succ] at hh
    exact (Nat.add_lt_add_right (Nat.mod_lt _ hq) _).trans_le
      (by dsimp [clock]; omega)

theorem local_in_play {O : OracleFamily} (hq : 0 < q) (rule : Rule O) (a : ℕ → ℕ)
    {c : ℕ} (point : Fin m ↪ ℕ) (π arr : Equiv.Perm (Fin m)) (date : Fin m → ℕ)
    (hd : ∀ x, a (date x) = point x) (hfirst : ∀ x t, a t = point x → date x ≤ t)
    (ha : ∀ x y, date x ≤ date y ↔ arr.symm x ≤ arr.symm y)
    (hc : (play rule a c).newBlock = some [List.ofFn (fun i => point (π.symm i))]) :
    (localWins q π arr).map point ⊆ (Finset.univ.map point).filter
      (· ∈ GeneratorFirst (presentation q a) (announce q rule a)) := by
  let g := announce q rule a
  let ban (s : ℕ) := sample a (s/q+1) ∪ used q rule a s
  let d (i : Fin m) := date (arr i)
  let τ := clock hq d
  have hlt (x y : Fin m) : date x < date y ↔ arr.symm x < arr.symm y := by
    simpa only [not_le] using not_congr (ha y x)
  have inc : StrictMono d := fun i j hij => (hlt _ _).2 (by simpa using hij)
  have strict := clock_strict hq d inc
  have avail (j : Fin (m*q)) (x : Fin m) : x ∈ rows q arr j ↔ τ j / q < date x := by
    rw [clock_round]
    simp [rows,blockRow,d,hlt,index,Fin.lt_def]
  have banned (t : ℕ) (x : Fin m) : point x ∈ ban t ↔ date x ≤ t/q ∨ ∃ u < t, g u = point x := by
    simp only [ban,Finset.mem_union,mem_sample_iff,used_eq,Finset.mem_image,Finset.mem_range]
    constructor
    · rintro (⟨u,hu,he⟩ | h)
      · exact Or.inl ((hfirst x u he).trans (by omega))
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl ⟨_,by omega,hd x⟩
      · exact Or.inr h
  have realized (j : ℕ) (hj : j < m*q) (x : Fin m) (hx : choice q π arr j = some x) :
      ∃ u ≤ τ ⟨j,hj⟩, g u = point x := by
    induction j using Nat.strong_induction_on generalizing x with
    | h j ih =>
      let J : Fin (m*q) := ⟨j,hj⟩
      let t := τ J
      obtain ⟨hrow,_,hmin⟩ := (ranked_choice π _ j x).mp hx
      have htx : t/q < date x := (avail J x).mp hrow
      by_cases usedBefore : ∃ u < t, g u = point x
      · obtain ⟨u,hu,he⟩ := usedBefore
        exact ⟨u,hu.le,he⟩
      have free : point x ∉ ban t := fun h => ((banned t x).mp h).elim htx.not_ge usedBefore
      have prior (y : Fin m) (hy : π y < π x) : point y ∈ ban t := by
        by_contra hn
        have hty : t/q < date y := lt_of_not_ge fun h => hn ((banned t y).2 (Or.inl h))
        apply hy.not_ge (hmin y ((avail J y).2 hty) _)
        intro u hu he
        obtain ⟨v,hv,he⟩ := ih u hu (hu.trans hj) y he
        exact hn ((banned t y).2 (Or.inr ⟨v,hv.trans_lt (strict (show (⟨u,hu.trans hj⟩ : Fin (m*q)) < J from hu)),he⟩))
      refine ⟨t,le_rfl,?_⟩
      let L := List.ofFn (fun i => point (π.symm i))
      have hinput : a (t/q) = point (arr (index hq J)) := by rw [clock_round]; exact hd _
      have hmem : a (t/q) ∈ L := by rw [hinput]; exact List.mem_ofFn.mpr ⟨π (arr (index hq J)),by simp⟩
      have hreply : reply (run rule a (t/q)).blocks (a (t/q)) (ban t) = some (point x) := by
        rw [reply_in_group_banned rule a (ban t) hc (List.mem_singleton_self _) hmem (fun _ hh _ => List.mem_singleton.mp hh)]
        apply List.find?_ofFn_eq_some.mpr
        refine ⟨by simpa only [decide_eq_true_eq] using free,π x,by simp,?_⟩
        intro i hi
        simpa only [decide_eq_true_eq,not_not] using prior (π.symm i) (by simpa using hi)
      change select O _ _ _ _ (ban t) = _
      simp [select,hreply]
  intro p hp
  obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hp
  obtain ⟨j,hj,hx⟩ := (Finset.mem_filter.mp hx).2
  obtain ⟨u,hu,he⟩ := realized j hj x hx
  have ht := (avail ⟨j,hj⟩ x).mp ((ranked_choice π _ j x).mp hx).1
  exact Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨x,Finset.mem_univ _,rfl⟩,u,he,
    fun s hs h => ht.not_ge ((hfirst x (s/q) h).trans (Nat.div_le_div_right (hs.trans hu)))⟩

end GenLimit.DenseGeneration.Randomized.Batch
