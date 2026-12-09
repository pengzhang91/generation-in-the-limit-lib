import GenLimit.Paper45_PrivateUniformGeneration.Proofs.Trees
import GenLimit.Paper45_PrivateUniformGeneration.Proofs.PrivacyTools

/-!
# The Helly obstruction (Lemma 6.5)

Wang and Ye (arXiv:2611.00797v1), Section 6.1, pp. 21–23. Suppose
`h_fin(C∞∩) > n`, witnessed by `F ⊆ C∞∩` with finite intersection whose
subfamilies of at most `n` members all have infinite intersection.

* If some finite subfamily has finite intersection, a minimal one has at least
  `n + 1` members, and privacy contradicts accuracy directly
  (`helly_case_finite`).
* Otherwise a decreasing chain `B₀ ⊇ … ⊇ B_N` in `C∞∩` turns the generator
  into an interior-point mechanism on `[N]^n` with accuracy `1 - η`
  (`helly_case_infinite`), which Lemma 6.4 rules out.
-/

namespace GenLimit.PrivateUniformGeneration

open MeasureTheory GenLimit.Generic

universe u

variable {X : Type u}

open Classical in
/-- HO1. A finite subfamily with finite intersection can be shrunk to a
minimal one: removing any member makes the intersection infinite. It has at
least two members because members of `C∞∩` are infinite. -/
theorem exists_minimal_finite_subfamily {C F : Set (Set X)} (hF : F ⊆ infClosure C)
    (h : ∃ G : Finset (Set X), (↑G : Set (Set X)) ⊆ F ∧ G.Nonempty ∧
      (⋂₀ (↑G : Set (Set X))).Finite) :
    ∃ G : Finset (Set X), (↑G : Set (Set X)) ⊆ F ∧ 2 ≤ G.card ∧
      (⋂₀ (↑G : Set (Set X))).Finite ∧
      ∀ K ∈ G, (⋂₀ (↑(G.erase K) : Set (Set X))).Infinite := by
  have hex : ∃ k, ∃ G : Finset (Set X), (↑G : Set (Set X)) ⊆ F ∧ G.Nonempty ∧
      (⋂₀ (↑G : Set (Set X))).Finite ∧ G.card = k := by
    obtain ⟨G, h1, h2, h3⟩ := h
    exact ⟨G.card, G, h1, h2, h3, rfl⟩
  obtain ⟨G, hGF, hGne, hGfin, hGk⟩ := Nat.find_spec hex
  have hmin : ∀ G' : Finset (Set X), (↑G' : Set (Set X)) ⊆ F → G'.Nonempty →
      (⋂₀ (↑G' : Set (Set X))).Finite → G.card ≤ G'.card := by
    intro G' h1 h2 h3
    rw [hGk]
    exact Nat.find_min' hex ⟨G', h1, h2, h3, rfl⟩
  have h2 : 2 ≤ G.card := by
    by_contra hlt
    have h1 : G.card = 1 := by
      have := Finset.card_pos.2 hGne
      omega
    obtain ⟨K, rfl⟩ := Finset.card_eq_one.1 h1
    simp only [Finset.coe_singleton, Set.sInter_singleton] at hGfin
    exact infinite_of_mem_infClosure (hF (hGF (by simp))) hGfin
  refine ⟨G, hGF, h2, hGfin, fun K hK hfinK => ?_⟩
  have hne' : (G.erase K).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hK]
    omega
  have := hmin (G.erase K) (fun L hL => hGF (Finset.mem_of_mem_erase hL)) hne' hfinK
  rw [Finset.card_erase_of_mem hK] at this
  omega

open Classical in
/-- HO2 (Lemma 6.5, first case). A minimal finite subfamily of `C∞∩` with
finite intersection and at least `n + 1` members is incompatible with an
`(ε, δ)`-private uniform generator with `δ < 1/n`. -/
theorem helly_case_finite [Countable X] {C : LanguageClass X} {n : ℕ} (hn : 1 ≤ n)
    {ε δ : ℝ} (hδ : δ < 1 / n) {A : SetMechanism X n} (hp : IsPrivate ε δ A)
    (hA : IsUniformGenerator C n A) {G : Finset (Set X)}
    (hG : (↑G : Set (Set X)) ⊆ infClosure C) (hcard : n + 1 ≤ G.card)
    (hfin : (⋂₀ (↑G : Set (Set X))).Finite)
    (hmin : ∀ K ∈ G, (⋂₀ (↑(G.erase K) : Set (Set X))).Infinite) : False := by
  sorry

/-- HO3 (Lemma 6.5, second case). If every finite subfamily of `F ⊆ C∞∩`
has infinite intersection but `⋂ F` is finite, an `(ε, δ)`-private uniform
generator yields, for every `N ≥ 2` and `η > 0`, an `(ε, δ)`-private
interior-point mechanism on `[N]^n` with accuracy at least `1 - η`. -/
theorem helly_case_infinite [Countable X] {C : LanguageClass X} {n : ℕ} (hn : 1 ≤ n)
    {ε δ : ℝ} {A : SetMechanism X n} (hp : IsPrivate ε δ A) (hA : IsUniformGenerator C n A)
    {F : Set (Set X)} (hF : F ⊆ infClosure C) (hne : F.Nonempty) (hfin : (⋂₀ F).Finite)
    (hsub : ∀ G : Finset (Set X), (↑G : Set (Set X)) ⊆ F → G.Nonempty →
      (⋂₀ (↑G : Set (Set X))).Infinite)
    {N : ℕ} (hN : 2 ≤ N) {η : ℝ} (hη : 0 < η) :
    ∃ M : FinMechanism n N, M.IsPrivate ε δ ∧ ∀ y, 1 - η ≤ interiorProb M y := by
  sorry

/-- HO4. Failure of the Helly property at `n` gives the witness family. -/
theorem exists_family_of_not_hellyAtMost {C : Set (Set X)} {n : ℕ}
    (h : ¬ HellyAtMost C n) :
    ∃ F ⊆ C, F.Nonempty ∧ (⋂₀ F).Finite ∧
      ∀ G ⊆ F, G.Nonempty → G.encard ≤ n → (⋂₀ G).Infinite := by
  unfold HellyAtMost at h
  push_neg at h
  obtain ⟨F, hF, hne, hfin, hG⟩ := h
  exact ⟨F, hF, hne, hfin, fun G hGF hGne hGc hGfin => hG G hGF hGne hGc hGfin⟩

end GenLimit.PrivateUniformGeneration
