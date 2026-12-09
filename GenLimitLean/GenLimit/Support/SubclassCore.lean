import GenLimit.Core.VersionSpace

/-!
# Monotonicity of the common intersection of a subclass

`Generic.subclassCore V` is the intersection of the languages in `V`; it
shrinks as `V` grows.
-/

namespace GenLimit.Support

/-- The common intersection is antitone in the subclass. -/
theorem subclassCore_anti {α : Type*} {V W : Set (Set α)} (h : V ⊆ W) :
    Generic.subclassCore W ⊆ Generic.subclassCore V :=
  fun _ hx L hL => hx L (h hL)

end GenLimit.Support
