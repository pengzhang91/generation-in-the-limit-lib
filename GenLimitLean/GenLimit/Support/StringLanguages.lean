import Mathlib.Computability.MyhillNerode
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.List

/-!
# Languages of strings over a finite alphabet

Paper-independent facts about languages `L ⊆ σ*`, written `Set (List σ)`:

* `inits_eq_map_take`: the prefixes of `x`, in order of length, are `x.take p`
  for `p = 0, …, |x|`.
* `exists_mem_length_ge` and `finite_of_forall_length_lt`: over a finite
  alphabet, an infinite language has arbitrarily long strings, and a language
  of strings shorter than `n` is finite.
* `prefix_iff_take_eq`, `finite_range_leftQuotient_of_take` and
  `isRegular_of_take`: a language whose membership depends only on the first
  `n` letters has finitely many left quotients, so it is regular
  (Myhill–Nerode).
-/

namespace GenLimit.Support.StringLanguages

variable {σ : Type}

/-! ## Prefixes as initial segments -/

/-- The prefixes of `x`, in order of length, are its initial segments
`x.take p`, `p = 0, …, |x|`. -/
theorem inits_eq_map_take (x : List σ) :
    x.inits = (List.range (x.length + 1)).map (fun p => x.take p) := by
  apply List.ext_getElem
  · simp [List.length_inits]
  · intro n h₁ h₂
    simp [List.getElem_inits]

/-! ## Long strings -/

/-- An infinite language over a finite alphabet has strings of every length
bound. -/
theorem exists_mem_length_ge [Finite σ] {L : Set (List σ)} (hL : L.Infinite) (n : ℕ) :
    ∃ x ∈ L, n ≤ x.length := by
  by_contra h
  push_neg at h
  exact hL ((List.finite_length_lt σ n).subset fun x hx => h x hx)

/-- A language of strings shorter than `n` over a finite alphabet is finite. -/
theorem finite_of_forall_length_lt [Finite σ] {L : Set (List σ)} {n : ℕ}
    (h : ∀ x ∈ L, x.length < n) : L.Finite :=
  (List.finite_length_lt σ n).subset fun x hx => h x hx

/-! ## Languages decided by a bounded prefix -/

/-- A string `s` of length `n` is a prefix of `x` iff the first `n` letters of
`x` are `s`. -/
theorem prefix_iff_take_eq {s x : List σ} {n : ℕ} (hs : s.length = n) :
    s <+: x ↔ x.take n = s := by
  subst hs
  constructor
  · intro h
    exact (List.prefix_iff_eq_take.mp h).symm
  · intro h
    rw [← h]
    exact List.take_prefix _ _

/-- If membership in `L` depends only on the first `n` letters, `L` has
finitely many left quotients (over a finite alphabet): the quotient by `u`
equals the quotient by the first `n` letters of `u`. -/
theorem finite_range_leftQuotient_of_take [Finite σ] {L : Set (List σ)} {n : ℕ}
    (h : ∀ x y : List σ, x.take n = y.take n → (x ∈ L ↔ y ∈ L)) :
    (Set.range (Language.leftQuotient L)).Finite := by
  apply ((List.finite_length_le σ n).image (Language.leftQuotient L)).subset
  rintro _ ⟨u, rfl⟩
  by_cases hu : u.length ≤ n
  · exact ⟨u, hu, rfl⟩
  · refine ⟨u.take n, by simp, ?_⟩
    apply Set.ext
    intro y
    show u.take n ++ y ∈ L ↔ u ++ y ∈ L
    apply h
    have h1 : n ≤ (u.take n).length := by simp; omega
    rw [List.take_append_of_le_length h1, List.take_append_of_le_length (by omega),
      List.take_take, min_self]

/-- A language decided by its first `n` letters is regular. -/
theorem isRegular_of_take [Finite σ] {L : Set (List σ)} {n : ℕ}
    (h : ∀ x y : List σ, x.take n = y.take n → (x ∈ L ↔ y ∈ L)) : Language.IsRegular L :=
  Language.IsRegular.of_finite_range_leftQuotient (finite_range_leftQuotient_of_take h)

end GenLimit.Support.StringLanguages
