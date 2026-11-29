import GenLimit.Paper39_DenseGeneration.Abstract.TargetDensity
import GenLimit.Support.TurnTaking.Pairing
import GenLimit.Support.TurnTaking.Announcements

/-!
# The deterministic half-density upper bound (Section 2)

The adversary announces the least point unused by either party, except at
rounds `2^(k+1)`, when it announces the least point it has not itself presented.
The latter rounds make the presentation bijective. The joint recurrence uses
only the preceding history, then the current observation, so the adversary
does not inspect the current generator output.

The generator is an arbitrary deterministic function of both finite histories
and the current observation. No validity or freshness assumption is needed
for the upper bound. The hard target is `ℕ`, already an infinite language.
-/

namespace GenLimit.DenseGeneration.Optimality

open Filter
open scoped Topology

/-- All deterministic history-based generators, with their family fixed. -/
abbrev Generator := List ℕ → List ℕ → ℕ → ℕ

structure History where
  observations : List ℕ
  outputs : List ℕ

noncomputable def leastMissing (s : Finset ℕ) : ℕ :=
  Nat.find (Set.infinite_univ.exists_notMem_finset s)

theorem leastMissing_not_mem (s : Finset ℕ) : leastMissing s ∉ s :=
  (Nat.find_spec (Set.infinite_univ.exists_notMem_finset s)).2

theorem leastMissing_le {s : Finset ℕ} {x : ℕ} (hx : x ∉ s) : leastMissing s ≤ x :=
  Nat.find_min' (Set.infinite_univ.exists_notMem_finset s) ⟨Set.mem_univ x, hx⟩

def Catchup (t : ℕ) : Prop := ∃ k, t = 2 ^ (k + 1)

noncomputable def announcement (h : History) (t : ℕ) : ℕ := by
  classical
  exact if Catchup t then leastMissing h.observations.toFinset
    else leastMissing (h.observations.toFinset ∪ h.outputs.toFinset)

noncomputable def run (g : Generator) : ℕ → History
  | 0 => ⟨[], []⟩
  | t + 1 =>
    let h := run g t
    let a := announcement h t
    ⟨h.observations ++ [a], h.outputs ++ [g h.observations h.outputs a]⟩

noncomputable def adversary (g : Generator) (t : ℕ) : ℕ := announcement (run g t) t

noncomputable def output (g : Generator) (t : ℕ) : ℕ :=
  g (run g t).observations (run g t).outputs (adversary g t)

theorem observations_eq (g : Generator) (t : ℕ) :
    (run g t).observations = (List.range t).map (adversary g) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (run g t).observations ++ [adversary g t] = _
    rw [ih, List.range_succ, List.map_append, List.map_singleton]

theorem outputs_eq (g : Generator) (t : ℕ) :
    (run g t).outputs = (List.range t).map (output g) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (run g t).outputs ++ [output g t] = _
    rw [ih, List.range_succ, List.map_append, List.map_singleton]

theorem mem_observations {g : Generator} {t x : ℕ} :
    x ∈ (run g t).observations.toFinset ↔ ∃ s < t, adversary g s = x := by
  simp [observations_eq]

theorem mem_outputs {g : Generator} {t x : ℕ} :
    x ∈ (run g t).outputs.toFinset ↔ ∃ s < t, output g s = x := by
  simp [outputs_eq]

theorem adversary_fresh (g : Generator) (t : ℕ) :
    adversary g t ∉ (run g t).observations.toFinset := by
  classical
  unfold adversary announcement
  split_ifs
  · exact leastMissing_not_mem _
  · exact fun hx => leastMissing_not_mem _ (Finset.mem_union_left _ hx)

theorem adversary_injective (g : Generator) : Function.Injective (adversary g) := by
  intro s t heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hst | hts
  · exact adversary_fresh g t (mem_observations.mpr ⟨s, hst, heq⟩)
  · exact adversary_fresh g s (mem_observations.mpr ⟨t, hts, heq.symm⟩)

theorem catchup_le {g : Generator} {t x : ℕ} (ht : Catchup t)
    (hx : x ∉ (run g t).observations.toFinset) : adversary g t ≤ x := by
  classical
  simpa only [adversary, announcement, if_pos ht] using leastMissing_le hx

/-- Sparse catch-up rounds enumerate every natural number, without repeats. -/
theorem presents (g : Generator) : Presents (adversary g) Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  by_contra hx
  have hmissing (t : ℕ) : x ∉ (run g t).observations.toFinset := by
    rintro hmem
    obtain ⟨s, _, hs⟩ := mem_observations.mp hmem
    exact hx ⟨s, hs⟩
  have hmap : Set.MapsTo (fun k => adversary g (2 ^ (k + 1)))
      (Finset.range (x + 2)) (Finset.range (x + 1)) := by
    intro k _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (catchup_le ⟨k, rfl⟩ (hmissing _)))
  have hinj : Set.InjOn (fun k => adversary g (2 ^ (k + 1)))
      (Finset.range (x + 2)) := by
    intro a _ b _ hab
    exact Nat.succ.inj (Nat.pow_right_injective (by omega : 1 < (2 : ℕ))
      (adversary_injective g hab))
  have hc := Finset.card_le_card_of_injOn _ hmap hinj
  simp only [Finset.card_range] at hc
  omega

theorem odd_not_catchup (j : ℕ) : ¬ Catchup (2 * j + 1) := by
  rintro ⟨k, hk⟩
  rw [pow_succ] at hk
  omega

/-- A generator-owned point is unused before the round in which it is
first generated. -/
theorem owned_unused {g : Generator} {x q : ℕ}
    (hmin : ∀ s, s < q → output g s ≠ x)
    (hfirst : ∀ s, s ≤ q → adversary g s ≠ x) {t : ℕ} (ht : t ≤ q) :
    x ∉ (run g t).observations.toFinset ∪ (run g t).outputs.toFinset := by
  classical
  rintro hx
  rcases Finset.mem_union.mp hx with ha | hd
  · obtain ⟨s, hs, hsx⟩ := mem_observations.mp ha
    exact hfirst s (by omega) hsx
  · obtain ⟨s, hs, hsx⟩ := mem_outputs.mp hd
    exact hmin s (by omega) hsx

theorem ordinary_le_owned {g : Generator} {x q t : ℕ}
    (hmin : ∀ s, s < q → output g s ≠ x)
    (hfirst : ∀ s, s ≤ q → adversary g s ≠ x) (ht : t ≤ q)
    (hordinary : ¬ Catchup t) : adversary g t < x := by
  have hle : adversary g t ≤ x := by
    classical
    simpa only [adversary, announcement, if_neg hordinary] using
      leastMissing_le (owned_unused hmin hfirst ht)
  exact lt_of_le_of_ne hle (hfirst t ht)

noncomputable def firstOutput (g : Generator) (x : ℕ) : ℕ :=
  firstAnnouncementTime (output g) x

theorem firstOutput_data {g : Generator} {x : ℕ}
    (hx : x ∈ GeneratorFirst (adversary g) (output g)) :
    output g (firstOutput g x) = x ∧
    (∀ s, s < firstOutput g x → output g s ≠ x) ∧
    (∀ s, s ≤ firstOutput g x → adversary g s ≠ x) := by
  obtain ⟨q, hq, hfirst⟩ := hx
  have hrange : x ∈ Set.range (output g) := ⟨q, hq⟩
  have hmin := firstAnnouncementTime_min hrange hq
  refine ⟨firstAnnouncementTime_spec hrange, ?_, fun s hs => hfirst s (le_trans hs hmin)⟩
  intro s hs heq
  exact (Nat.not_lt_of_ge (firstAnnouncementTime_min hrange heq)) hs

/-- Catch-up outputs below `n` can occur at only logarithmically many
different catch-up indices. Odd ordinary rounds supply the counting bound. -/
theorem catchup_index_le_owned {g : Generator} {x k : ℕ}
    (hx : x ∈ GeneratorFirst (adversary g) (output g))
    (hk : firstOutput g x = 2 ^ (k + 1)) : 2 ^ k ≤ x := by
  classical
  obtain ⟨_, hmin, hfirst⟩ := firstOutput_data hx
  have hmap : Set.MapsTo (fun j => adversary g (2 * j + 1))
      (Finset.range (2 ^ k)) (Finset.range x) := by
    intro j hj
    apply Finset.mem_range.mpr
    apply ordinary_le_owned hmin hfirst ?_ (odd_not_catchup j)
    rw [hk, pow_succ]
    have := Finset.mem_range.mp hj
    omega
  have hinj : Set.InjOn (fun j => adversary g (2 * j + 1))
      (Finset.range (2 ^ k)) := by
    intro a _ b _ hab
    have := adversary_injective g hab
    omega
  simpa only [Finset.card_range] using Finset.card_le_card_of_injOn _ hmap hinj

end GenLimit.DenseGeneration.Optimality
