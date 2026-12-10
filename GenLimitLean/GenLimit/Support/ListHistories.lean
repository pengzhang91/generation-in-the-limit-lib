import GenLimit.Core.GenericGeneration

/-!
# Running a generator on a list history

A history given as a list `l` equal to the first `m` values of a stream `z`
gives the stream's output at time `m`: `G l.length l.get = output G z m`
(`apply_list_eq_output`). This lets a proof build a history by list
operations and still read it as a stream prefix.

Paper-independent; first used for P48 (Debmalya Panigrahi, Fan Wei and Ian
Zhang), in the proof of Theorem 3.4.
-/

namespace GenLimit.Support

universe u

variable {α : Type u}

/-- A generator run on a list equal to the first `m` values of `z` returns
the output of `z` at time `m`. -/
theorem apply_list_eq_output (G : Generic.Generator α) (z : Generic.Stream α) (m : ℕ)
    (l : List α) (hl : l = (List.range m).map z) : G l.length l.get = Generic.output G z m := by
  have key : ∀ n (h : n = m) (f : Fin n → α), (∀ i : Fin n, f i = z i) →
      G n f = Generic.output G z m := by
    intro n h f hf
    subst h
    simp only [Generic.output]
    congr 1
    funext i
    exact hf i
  refine key l.length (by simp [hl]) l.get fun i => ?_
  have hi : i.1 < ((List.range m).map z).length := hl ▸ i.2
  simp only [List.get_eq_getElem]
  rw [List.getElem_of_eq hl i.2, List.getElem_map, List.getElem_range]

end GenLimit.Support
