import GenLimit.Paper39_DenseGeneration.Randomized.BlockMatching
import GenLimit.Paper39_DenseGeneration.Blocks.Responses
import GenLimit.Support.TurnTaking.Announcements
import Mathlib.Data.List.OfFn

/-! # Coupling a reserved group to its finite Ranking game

The full process can interleave other reservations between arrivals from the
group. By the time the finite game wins a string, the actual run has already
output that string or must output it on that round. This comparison also
covers the extra opening move of a newly created block.
-/

namespace GenLimit.DenseGeneration.Randomized

open Blocks
open scoped Classical

variable {m : ℕ}

structure GroupSchedule (arrival : Equiv.Perm (Fin m)) (opening : Bool) (date : Fin m → ℕ) (c : ℕ) where
  time : Fin (rounds m opening) → ℕ
  strict : StrictMono time
  available : ∀ t x, x ∈ blockRow arrival opening t.val ↔ time t < date x
  event : ∀ t, (opening = true ∧ time t = c) ∨ ∃ x, time t = date x

noncomputable def groupSchedule (date : Fin m → ℕ) (c : ℕ) (hc : ∀ x, c < date x)
    (arrival : Equiv.Perm (Fin m)) (ha : ∀ x y, date x ≤ date y ↔ arrival.symm x ≤ arrival.symm y)
    (opening : Bool) : GroupSchedule arrival opening date c := by
  have hlt (x y : Fin m) : date x < date y ↔ arrival.symm x < arrival.symm y := by
    simpa only [not_le] using not_congr (ha y x)
  have inc : StrictMono (fun i => date (arrival i)) := fun i j h =>
    (hlt _ _).mpr (by simpa using h)
  cases opening with
  | false =>
    refine ⟨fun i => date (arrival i),inc,?_,fun i => Or.inr ⟨_,rfl⟩⟩
    intro t x
    simp only [blockRow,Finset.mem_filter,Finset.mem_univ,true_and,Bool.false_eq_true,if_false]
    simpa using (hlt (arrival t) x).symm
  | true =>
    let times : Fin (m+1) → ℕ := Fin.cases c (fun i => date (arrival i))
    refine ⟨times,?_,?_,?_⟩
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · exact fun h => (lt_irrefl _ h).elim
      · intro _; exact hc _
      · intro h; exact (Fin.not_lt_zero _ h).elim
      · intro h; exact inc (Fin.succ_lt_succ_iff.mp h)
    · intro t x
      refine Fin.cases ?_ (fun i => ?_) t
      · simp [blockRow,times,hc]
      · simp only [blockRow,Finset.mem_filter,Finset.mem_univ,true_and,if_true,Fin.val_succ,times,Fin.cases_succ]
        rw [hlt,Equiv.symm_apply_apply]
        exact Nat.succ_le_iff
    · intro t
      exact Fin.cases (Or.inl ⟨rfl,rfl⟩) (fun i => Or.inr ⟨arrival i,rfl⟩) t

/-- The point map lists distinct strings. `π` maps each point index to its
priority rank, so the recorded list is ordered by `π.symm`. -/
theorem group_wins_in_run {O : OracleFamily} (rule : Rule O) (a : ℕ → ℕ) (c : ℕ) {B : Groups}
    (hc : (play rule a c).newBlock = some B) (point : Fin m ↪ ℕ) (π arrival : Equiv.Perm (Fin m))
    (opening : Bool) (date : Fin m → ℕ) (hd : ∀ x, a (date x) = point x)
    (hfirst : ∀ x t, a t = point x → date x ≤ t)
    (sched : GroupSchedule arrival opening date c)
    (L : List ℕ) (hL : L ∈ B) (hlist : L = List.ofFn (fun i => point (π.symm i)))
    (huniq : ∀ x H, H ∈ B → point x ∈ H → H = L)
    (hopen : opening = true → ∀ i : Fin m, (π i).val = 0 → output rule a c = point i) :
    (blockWins π arrival opening).map point ⊆
      (Finset.univ.map point).filter (· ∈ GeneratorFirst a (output rule a)) := by
  let g := output rule a
  let ban (t : ℕ) := sample a (t+1) ∪ (run rule a t).used
  have hban (t : ℕ) (x : Fin m) : point x ∈ ban t ↔ date x ≤ t ∨ ∃ u < t, g u = point x := by
    change point x ∈ sample a (t+1) ∪ (run rule a t).used ↔ _
    rw [Finset.mem_union,mem_sample_iff,used_eq,Finset.mem_image]
    constructor
    · rintro (⟨u,hu,he⟩ | ⟨u,hu,he⟩)
      · exact Or.inl ((hfirst x u he).trans (by omega))
      · exact Or.inr ⟨u,Finset.mem_range.mp hu,he⟩
    · rintro (h | ⟨u,hu,he⟩)
      · exact Or.inl ⟨_,by omega,hd x⟩
      · exact Or.inr ⟨_,Finset.mem_range.mpr hu,he⟩
  have hreal (j : ℕ) (hj : j < rounds m opening) (x : Fin m)
      (hx : blockMove π arrival opening j = some x) :
      ∃ u ≤ sched.time ⟨j,hj⟩, g u = point x := by
    induction j using Nat.strong_induction_on generalizing x with
    | h j ih =>
      let t := sched.time ⟨j,hj⟩
      obtain ⟨hrow,_,hmin⟩ := (blockMove_eq_some_iff ..).mp hx
      have htx : t < date x := (sched.available _ _).mp hrow
      by_cases hused : ∃ u < t, g u = point x
      · obtain ⟨u,hu,he⟩ := hused
        exact ⟨u,hu.le,he⟩
      have hfree : point x ∉ ban t := fun h => ((hban t x).mp h).elim htx.not_ge hused
      have prior (y : Fin m) (hy : π y < π x) : point y ∈ ban t := by
        by_contra hn
        have hty : t < date y := lt_of_not_ge (fun h => hn ((hban t y).mpr (Or.inl h)))
        have hs := hmin y ((sched.available _ _).mpr hty) (fun u hu he => by
          obtain ⟨v,hv,he⟩ := ih u hu (hu.trans hj) y he
          have hh : sched.time ⟨u,hu.trans hj⟩ < t := sched.strict hu
          exact hn ((hban t y).mpr (Or.inr ⟨v,hv.trans_lt hh,he⟩)))
        exact hy.not_ge hs
      refine ⟨t,le_rfl,?_⟩
      rcases sched.event ⟨j,hj⟩ with ⟨hop,he⟩ | ⟨v,he⟩
      · have h0 : (π x).val = 0 := by
          by_contra! hpos
          let zero : Fin m := ⟨0,(Nat.zero_le _).trans_lt x.isLt⟩
          have h := prior (π.symm zero) (by simpa [zero,Fin.lt_def] using Nat.pos_of_ne_zero hpos)
          have hmem : point (π.symm zero) ∈ B.flatten := List.mem_flatten.mpr
            ⟨L,hL,hlist ▸ List.mem_ofFn.mpr ⟨zero,rfl⟩⟩
          have hh := (created_eligible rule a hc hmem).2
          exact hh (Finset.mem_union_left _ (he ▸ h))
        change t = c at he
        rw [he]
        exact hopen hop x h0
      · change t = date v at he
        have hav : a t = point v := he.symm ▸ hd v
        have hax : a t ∈ L := by rw [hav,hlist]; exact List.mem_ofFn.mpr ⟨π v,by simp⟩
        apply output_of_reply
        rw [reply_in_group rule a hc hL hax (fun H hh hm => huniq v H hh (hav ▸ hm)),hlist]
        apply List.find?_ofFn_eq_some.mpr
        refine ⟨by simpa only [decide_eq_true_eq] using hfree,π x,by simp,?_⟩
        intro i hi
        have h := prior (π.symm i) (by simpa using hi)
        simpa only [decide_eq_true_eq,not_not] using h
  intro p hp
  obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hp
  obtain ⟨j,hj,hx,_⟩ := (Finset.mem_filter.mp hx).2
  obtain ⟨u,hu,he⟩ := hreal j hj x hx
  have hdate := (sched.available ⟨j,hj⟩ x).mp ((blockMove_eq_some_iff ..).mp hx).1
  exact Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨x,Finset.mem_univ _,rfl⟩,
    u,he,fun s hs h => (hu.trans_lt hdate).not_ge ((hfirst x s h).trans hs)⟩

end GenLimit.DenseGeneration.Randomized
