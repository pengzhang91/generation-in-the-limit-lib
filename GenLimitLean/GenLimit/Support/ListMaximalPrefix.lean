import Mathlib.Data.List.Infix
import Mathlib.Data.Nat.Find

/-!
# The longest prefix shared with a set of lists

For a nonempty set `L'` of lists and a list `w`, some prefix `y` of `w` is a
prefix of a member of `L'`, and no one-letter extension of `y` inside `w` is a
prefix of any member of `L'`. This is the longest common-prefix step of
trace-coloring arguments.
-/

namespace GenLimit.Support.ListPrefix

/-- The longest prefix of `w` that is a prefix of a member of `L'`. -/
theorem exists_maximal_prefix {α : Type*} {L' : Set (List α)} (hL' : L'.Nonempty)
    (w : List α) :
    ∃ y, y <+: w ∧ (∃ x ∈ L', y <+: x) ∧
      ∀ a : α, y ++ [a] <+: w → ∀ x ∈ L', ¬ y ++ [a] <+: x := by
  classical
  let Q : ℕ → Prop := fun k => ∃ x ∈ L', w.take k <+: x
  have hQ0 : Q 0 := by
    obtain ⟨x, hx⟩ := hL'
    exact ⟨x, hx, by simp⟩
  have hk : Q (Nat.findGreatest Q w.length) := Nat.findGreatest_spec (Nat.zero_le _) hQ0
  refine ⟨w.take (Nat.findGreatest Q w.length), List.take_prefix _ _, hk,
    fun a ha x hx hax => ?_⟩
  have hkle : Nat.findGreatest Q w.length ≤ w.length := Nat.findGreatest_le _
  have hlen : Nat.findGreatest Q w.length + 1 ≤ w.length := by
    have := ha.length_le
    simp only [List.length_append, List.length_take, List.length_singleton] at this
    omega
  have heq : w.take (Nat.findGreatest Q w.length + 1) =
      w.take (Nat.findGreatest Q w.length) ++ [a] := by
    have h' := List.prefix_iff_eq_take.1 ha
    rw [h']
    congr 1
    simp only [List.length_append, List.length_take, List.length_singleton]
    omega
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hlen ⟨x, hx, heq ▸ hax⟩

end GenLimit.Support.ListPrefix
