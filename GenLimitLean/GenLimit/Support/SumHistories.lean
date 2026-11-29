import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Basic

/-! # Finite histories in disjoint universes -/

namespace GenLimit.Support

def leftHistory (h : List (α ⊕ β)) : List α := h.filterMap Sum.getLeft?
def rightHistory (h : List (α ⊕ β)) : List β := h.filterMap Sum.getRight?

@[simp] theorem mem_leftHistory (h : List (α ⊕ β)) (a : α) :
    a ∈ leftHistory h ↔ Sum.inl a ∈ h := by
  simp [leftHistory, List.mem_filterMap]

@[simp] theorem mem_rightHistory (h : List (α ⊕ β)) (b : β) :
    b ∈ rightHistory h ↔ Sum.inr b ∈ h := by
  simp [rightHistory, List.mem_filterMap]

@[simp] theorem leftHistory_nil : leftHistory ([] : List (α ⊕ β)) = [] := rfl
@[simp] theorem rightHistory_nil : rightHistory ([] : List (α ⊕ β)) = [] := rfl

@[simp] theorem leftHistory_append (h z : List (α ⊕ β)) :
    leftHistory (h ++ z) = leftHistory h ++ leftHistory z := List.filterMap_append

@[simp] theorem rightHistory_append (h z : List (α ⊕ β)) :
    rightHistory (h ++ z) = rightHistory h ++ rightHistory z := List.filterMap_append

@[simp] theorem leftHistory_singleton_inl (a : α) : leftHistory ([Sum.inl a] : List (α ⊕ β)) = [a] := rfl
@[simp] theorem leftHistory_singleton_inr (b : β) : leftHistory ([Sum.inr b] : List (α ⊕ β)) = [] := rfl
@[simp] theorem rightHistory_singleton_inl (a : α) : rightHistory ([Sum.inl a] : List (α ⊕ β)) = [] := rfl
@[simp] theorem rightHistory_singleton_inr (b : β) : rightHistory ([Sum.inr b] : List (α ⊕ β)) = [b] := rfl

theorem leftHistory_length_le (h : List (α ⊕ β)) : (leftHistory h).length ≤ h.length :=
  List.length_filterMap_le _ _

theorem rightHistory_length_le (h : List (α ⊕ β)) : (rightHistory h).length ≤ h.length :=
  List.length_filterMap_le _ _

theorem leftHistory_nodup {h : List (α ⊕ β)} (hh : h.Nodup) : (leftHistory h).Nodup := by
  apply List.Nodup.filterMap _ hh
  intro x y a hx hy
  have hx' : x = Sum.inl a := Sum.getLeft?_eq_some_iff.mp hx
  have hy' : y = Sum.inl a := Sum.getLeft?_eq_some_iff.mp hy
  exact hx'.trans hy'.symm

theorem rightHistory_nodup {h : List (α ⊕ β)} (hh : h.Nodup) : (rightHistory h).Nodup := by
  apply List.Nodup.filterMap _ hh
  intro x y a hx hy
  have hx' : x = Sum.inr a := Sum.getRight?_eq_some_iff.mp hx
  have hy' : y = Sum.inr a := Sum.getRight?_eq_some_iff.mp hy
  exact hx'.trans hy'.symm

theorem leftHistory_prefix {h z : List (α ⊕ β)} (hz : h <+: z) : leftHistory h <+: leftHistory z := by
  obtain ⟨tail, rfl⟩ := hz
  rw [leftHistory_append]
  exact List.prefix_append _ _

theorem rightHistory_prefix {h z : List (α ⊕ β)} (hz : h <+: z) : rightHistory h <+: rightHistory z := by
  obtain ⟨tail, rfl⟩ := hz
  rw [rightHistory_append]
  exact List.prefix_append _ _

end GenLimit.Support
