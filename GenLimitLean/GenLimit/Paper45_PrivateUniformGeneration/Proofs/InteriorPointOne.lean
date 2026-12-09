import GenLimit.Paper45_PrivateUniformGeneration.InteriorPoint

/-!
# Lemma 6.4 for one example

Wang and Ye (arXiv:2611.00797v1), Appendix B, first paragraph of the proof of
Lemma 6.4 (p. 30). For `n = 1` and `δ < 1`, the domain `[2]` already defeats
every private interior-point mechanism: the two singleton inputs `(0)` and
`(1)` are neighbours, and accuracy on both contradicts privacy once the
margin satisfies `η (1 + e^ε) < 1 - δ`. The case `n ≥ 2` is the cited
hypothesis `Lemma64InteriorPoint`.
-/

namespace GenLimit.PrivateUniformGeneration

open MeasureTheory

/-- On a one-entry input, the only interior point is the entry itself. -/
theorem interiorAt_one_iff {N : ℕ} (a r : Fin N) :
    InteriorAt (fun _ : Fin 1 => a) r ↔ r = a := by
  constructor
  · rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
    exact le_antisymm h2 h1
  · rintro rfl
    exact ⟨⟨0, le_rfl⟩, ⟨0, le_rfl⟩⟩

/-- Lemma 6.4 for `n = 1` (proved): with `N = 2` and
`η = (1 - δ) / (2 (1 + e^ε))`, every `(ε, δ)`-private `M : [2] → [2]` misses
the interior point with probability more than `η` on one of the two inputs.
The printed hypothesis `0 ≤ ε` is not needed. -/
theorem lemma_6_4_one {ε δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1) :
    ∃ N : ℕ, 2 ≤ N ∧ ∃ η : ℝ, 0 < η ∧ ∀ M : FinMechanism 1 N, M.IsPrivate ε δ →
      ∃ y : Fin 1 → Fin N, interiorProb M y < 1 - η := by
  have hE := Real.exp_pos ε
  refine ⟨2, le_rfl, (1 - δ) / (2 * (1 + Real.exp ε)),
    div_pos (by linarith) (by positivity), ?_⟩
  intro M hM
  by_contra hcon
  push_neg at hcon
  set η := (1 - δ) / (2 * (1 + Real.exp ε)) with hη
  let y0 : Fin 1 → Fin 2 := fun _ => 0
  let y1 : Fin 1 → Fin 2 := fun _ => 1
  have hs0 : {r | InteriorAt y0 r} = ({0} : Set (Fin 2)) := by
    ext r; simp [y0, interiorAt_one_iff]
  have hs1 : {r | InteriorAt y1 r} = ({1} : Set (Fin 2)) := by
    ext r; simp [y1, interiorAt_one_iff]
  have a0 : 1 - η ≤ (M.law y0).real {0} := by
    have := hcon y0; rwa [interiorProb, hs0] at this
  have a1 : 1 - η ≤ (M.law y1).real {1} := by
    have := hcon y1; rwa [interiorProb, hs1] at this
  haveI := M.prob y0
  haveI := M.prob y1
  -- On `y1` the point `0` has probability at most `η`.
  have hsum : (M.law y1).real {0} + (M.law y1).real {1} = 1 := by
    rw [← measureReal_union (by simp) (measurableSet_singleton _)]
    have : ({0} ∪ {1} : Set (Fin 2)) = Set.univ := by
      ext r; fin_cases r <;> simp
    rw [this, measureReal_univ_eq_one]
  -- Privacy between the neighbours `y0` and `y1` on the event `{0}`.
  have hnb : Privacy.Neighbors y0 y1 :=
    ⟨0, fun i hi => (hi (Subsingleton.elim i 0)).elim⟩
  have key := hM y0 y1 hnb {0} (measurableSet_singleton _)
  have hfin : ENNReal.ofReal (Real.exp ε) * M.law y1 {0} + ENNReal.ofReal δ ≠ ⊤ := by
    finiteness
  have kr := ENNReal.toReal_mono hfin key
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hE.le, ENNReal.toReal_ofReal hδ0] at kr
  change (M.law y0).real {0} ≤ Real.exp ε * (M.law y1).real {0} + δ at kr
  have hηpos : 0 < η := div_pos (by linarith) (by positivity)
  have hb : (M.law y1).real {0} ≤ η := by linarith
  have h1 : 1 - η ≤ Real.exp ε * η + δ := by nlinarith
  have h2 : η * (2 * (1 + Real.exp ε)) = 1 - δ := by
    rw [hη]; field_simp
  nlinarith

end GenLimit.PrivateUniformGeneration
