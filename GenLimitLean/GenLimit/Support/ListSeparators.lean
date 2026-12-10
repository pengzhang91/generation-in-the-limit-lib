import Mathlib.Data.List.Basic

/-!
# Words with a separator

A word `u ++ c :: v` is split uniquely at its first separator `c` when `c`
does not occur in `u`, in two forms:

* over `Option τ`, with the separator `none` and `u` a list of `some`
  values (`map_some_append_none_inj`);
* over `ℕ`, with a separator `c` larger than every letter of `u`
  (`append_cons_inj_of_forall_lt`).

Paper-independent; first used for P47 (Alexandra Butoi and Ryan Cotterell),
for the block languages of Theorem 13.
-/

namespace GenLimit.Support

variable {τ : Type*}

/-- A list of `some` values followed by the separator `none` determines the
list and the rest. -/
theorem map_some_append_none_inj {a b : List τ} {r r' : List (Option τ)}
    (h : a.map some ++ none :: r = b.map some ++ none :: r') : a = b ∧ r = r' := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simpa using h
    | cons y b => simp at h
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq, Option.some.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨rfl, rfl⟩ := ih h
      exact ⟨rfl, rfl⟩

/-- `u ++ c :: v` determines `u` and `v` when every letter of `u` is below
`c`. -/
theorem append_cons_inj_of_forall_lt {c : ℕ} {u u' v v' : List ℕ} (hu : ∀ a ∈ u, a < c)
    (hu' : ∀ a ∈ u', a < c)
    (h : u ++ c :: v = u' ++ c :: v') : u = u' ∧ v = v' := by
  induction u generalizing u' with
  | nil =>
    cases u' with
    | nil => simpa using h
    | cons b u' =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      have := hu' b List.mem_cons_self
      omega
  | cons a u ih =>
    cases u' with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      have := hu a List.mem_cons_self
      omega
    | cons b u' =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨rfl, rfl⟩ := ih (fun x hx => hu x (List.mem_cons_of_mem _ hx))
        (fun x hx => hu' x (List.mem_cons_of_mem _ hx)) h
      exact ⟨rfl, rfl⟩

end GenLimit.Support
