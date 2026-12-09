import GenLimit.Paper37_GloballyConsistentColoring.Examples
import GenLimit.Paper37_GloballyConsistentColoring.Proofs.Canonical
import GenLimit.Paper37_GloballyConsistentColoring.Proofs.Coherent
import GenLimit.Paper37_GloballyConsistentColoring.Proofs.RedSets
import GenLimit.Paper37_GloballyConsistentColoring.Proofs.CKP
import GenLimit.Paper00A_PositiveDataInference.Semantic.Characterization

/-!
# Paper 37: supporting results

* the reduction of colored identification to Angluin's semantic
  characterization (P00A), from which Theorem 4 is derived;
* the definitional facts behind Definitions 1–3;
* Lemmas 5.1, 5.2 and 5.3 and Claim 5.4;
* the Galvin–Prikry theorem relative to an infinite `Z` (Theorem 8, footnote 3)
  and the two σ-algebra identifications it needs;
* the steps of Theorem 5 (almost-disjoint families, transfinite recursion) and
  of Theorem 9 (equation (12) and the transfer of tell-tales);
* the distinguishability of the [CKP26] trace coloring (Theorem 10);
* Remarks 1–3 (finite languages).

The proofs of Lemmas 5.1–5.3, Claims 5.4–5.5, Theorem 8, the σ-algebra
identifications, equation (12), the transfinite recursion and the [CKP26]
steps are in `Proofs/`; the almost-disjoint families of equation (2) are the
general `GenLimit.Support.AlmostDisjoint.exists_family`. Here they are
one-term wrappers.
-/

namespace GenLimit.GloballyConsistentColoring

variable {P : Type}

/-! ## Theorem 4 through Angluin's characterization -/

theorem mem_annotatedLanguage {c : TerminalColoring P} {L : Set ℕ} {p : ℕ × P}
    (h : p ∈ annotatedLanguage c L) : p.1 ∈ L ∧ p.2 = c p.1 := by
  obtain ⟨x, hx, rfl⟩ := h
  exact ⟨hx, rfl⟩

theorem annotatedLanguage_subset_iff {c c' : TerminalColoring P} {L L' : Set ℕ} :
    annotatedLanguage c' L' ⊆ annotatedLanguage c L ↔ L' ⊆ L ∧ ∀ x ∈ L', c' x = c x := by
  constructor
  · intro h
    refine ⟨fun x hx => (mem_annotatedLanguage (h ⟨x, hx, rfl⟩)).1, fun x hx => ?_⟩
    exact (mem_annotatedLanguage (h ⟨x, hx, rfl⟩)).2
  · rintro ⟨hsub, hc⟩ _ ⟨x, hx, rfl⟩
    exact ⟨x, hsub hx, Prod.ext rfl (hc x hx).symm⟩

/-- Colored identification of `F` is plain (strong, index-valued) identification
of the annotated family over `ℕ × P` in the sense of P00A. -/
theorem identifiable_iff_annotated (F : Generic.LanguageFamily ℕ) (c : TerminalScheme P) :
    IdentifiableWithTerminalColors F c ↔ Angluin.SemanticallyInferrable (annotatedFamily F c) := by
  classical
  constructor
  · rintro ⟨A, hA⟩
    have hex : ∀ xs, ∃ j, F j = F (A xs) := fun xs => ⟨A xs, rfl⟩
    refine ⟨fun xs => Nat.find (hex xs), fun z s hs => ?_⟩
    have hs' : Set.range s = annotatedLanguage (c (F z)) (F z) := hs
    have hmem : ∀ n, s n ∈ annotatedLanguage (c (F z)) (F z) := fun n =>
      hs' ▸ Set.mem_range_self n
    have hsx : annotatedStream (c (F z)) (fun n => (s n).1) = s := by
      funext n
      exact Prod.ext rfl (mem_annotatedLanguage (hmem n)).2.symm
    have hpres : Generic.Presents (fun n => (s n).1) (F z) := by
      apply Set.Subset.antisymm
      · rintro _ ⟨n, rfl⟩
        exact (mem_annotatedLanguage (hmem n)).1
      · intro y hy
        have : annotate (c (F z)) y ∈ Set.range s := hs'.symm ▸ ⟨y, hy, rfl⟩
        obtain ⟨n, hn⟩ := this
        exact ⟨n, show (s n).1 = y by rw [hn]; rfl⟩
    obtain ⟨T, hT⟩ := hA z _ hpres
    rw [hsx] at hT
    have hz : ∃ j, F j = F z := ⟨z, rfl⟩
    refine ⟨Nat.find hz, ?_, T, fun t ht => ?_⟩
    · show annotatedLanguage (c (F (Nat.find hz))) (F (Nat.find hz)) = _
      rw [Nat.find_spec hz]
      rfl
    · have h := hT t ht
      show Nat.find (hex _) = Nat.find hz
      exact le_antisymm (Nat.find_min' _ ((Nat.find_spec hz).trans h.symm))
        (Nat.find_min' _ ((Nat.find_spec (hex _)).trans h))
  · rintro ⟨M, hM⟩
    refine ⟨M, fun z x hx => ?_⟩
    have hpres : Generic.Presents (annotatedStream (c (F z)) x) (annotatedFamily F c z) := by
      show Set.range (fun n => annotate (c (F z)) (x n)) = annotate (c (F z)) '' F z
      rw [← hx, ← Set.range_comp]
      rfl
    obtain ⟨name, hname, T, hT⟩ := hM z _ hpres
    have hFname : F name = F z := by
      apply Set.Subset.antisymm
      · exact (annotatedLanguage_subset_iff.1 hname.le).1
      · exact (annotatedLanguage_subset_iff.1 hname.ge).1
    exact ⟨T, fun t ht => (congrArg F (hT t ht)).trans hFname⟩

/-- Theorem 4's colored tell-tales are Angluin's tell-tales for the annotated
family. -/
theorem tellTaleCondition_iff_conditionTwo (F : Generic.LanguageFamily ℕ) (c : TerminalScheme P) :
    TerminalTellTaleCondition F c ↔ Angluin.ConditionTwo (annotatedFamily F c) := by
  classical
  constructor
  · intro h i
    obtain ⟨T, hTi, hT⟩ := h i
    refine ⟨T.image (annotate (c (F i))), ?_, fun j hTj hji => ?_⟩
    · intro p hp
      rw [Finset.coe_image] at hp
      obtain ⟨x, hx, rfl⟩ := hp
      exact ⟨x, hTi hx, rfl⟩
    · obtain ⟨hsub, hcol⟩ := annotatedLanguage_subset_iff.1 hji
      have hTFj : (↑T : Set ℕ) ⊆ F j := fun x hx =>
        (mem_annotatedLanguage (hTj (by rw [Finset.coe_image]; exact ⟨x, hx, rfl⟩))).1
      by_cases heq : F j = F i
      · show annotatedLanguage (c (F i)) (F i) ⊆ annotatedLanguage (c (F j)) (F j)
        rw [heq]
      · rcases hT j ⟨hsub, fun h' => heq (Set.Subset.antisymm hsub h')⟩ with hno | ⟨x, hx, hne⟩
        · exact absurd hTFj hno
        · exact absurd (hcol x hx) hne
  · intro h i
    obtain ⟨T', hT'i, hT'⟩ := h i
    refine ⟨T'.image Prod.fst, ?_, fun j hji => ?_⟩
    · intro x hx
      rw [Finset.coe_image] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      exact (mem_annotatedLanguage (hT'i hp)).1
    · by_contra hcon
      push_neg at hcon
      obtain ⟨hTj, hcol⟩ := hcon
      have hsub : annotatedFamily F c j ⊆ annotatedFamily F c i :=
        annotatedLanguage_subset_iff.2 ⟨hji.1, hcol⟩
      have hT'j : (↑T' : Set (ℕ × P)) ⊆ annotatedFamily F c j := by
        intro p hp
        obtain ⟨-, hp2⟩ := mem_annotatedLanguage (hT'i hp)
        have hpj : p.1 ∈ F j := hTj (by rw [Finset.coe_image]; exact ⟨p, hp, rfl⟩)
        exact ⟨p.1, hpj, Prod.ext rfl ((hcol p.1 hpj).trans hp2.symm)⟩
      exact hji.2 (annotatedLanguage_subset_iff.1 (hT' j hT'j hsub)).1

/-- Theorem 4, derived from P00A's `semanticallyInferrable_iff_conditionTwo`
applied to the annotated family over the countable domain `ℕ × P`. -/
theorem terminal_characterization [Countable P] (F : Generic.LanguageFamily ℕ)
    (c : TerminalScheme P) :
    IdentifiableWithTerminalColors F c ↔ TerminalTellTaleCondition F c := by
  haveI : Nonempty P := ⟨c ∅ 0⟩
  rw [identifiable_iff_annotated, Angluin.semanticallyInferrable_iff_conditionTwo,
    tellTaleCondition_iff_conditionTwo]

/-- The sufficiency half of Theorem 4 needs no countability of the palette. -/
theorem identifiable_of_tellTaleCondition (F : Generic.LanguageFamily ℕ) (c : TerminalScheme P)
    (h : TerminalTellTaleCondition F c) : IdentifiableWithTerminalColors F c :=
  (identifiable_iff_annotated F c).2
    (Angluin.semanticallyInferrable_of_conditionTwo _ ((tellTaleCondition_iff_conditionTwo F c).1 h))

/-- The distinguishable coloring condition gives Theorem 4's condition with the
empty tell-tale (p. 10). -/
theorem tellTaleCondition_of_distinguishable (F : Generic.LanguageFamily ℕ) (c : TerminalScheme P)
    (h : DistinguishableColoring (Set.range F) c) : TerminalTellTaleCondition F c := by
  intro i
  refine ⟨∅, by simp, fun j hj => Or.inr ?_⟩
  exact h (F i) ⟨i, rfl⟩ (F j) ⟨j, rfl⟩ hj

/-- "Hence identifiable" (Proposition 4.1, Theorem 2): the distinguishable
coloring condition is sufficient. -/
theorem identifiable_of_distinguishable (F : Generic.LanguageFamily ℕ) (c : TerminalScheme P)
    (h : DistinguishableColoring (Set.range F) c) : IdentifiableWithTerminalColors F c :=
  identifiable_of_tellTaleCondition F c (tellTaleCondition_of_distinguishable F c h)

/-- Identification only uses the colorings of the members of the collection. -/
theorem identifiable_congr (F : Generic.LanguageFamily ℕ) {c c' : TerminalScheme P}
    (h : ∀ i, c (F i) = c' (F i)) :
    IdentifiableWithTerminalColors F c ↔ IdentifiableWithTerminalColors F c' := by
  unfold IdentifiableWithTerminalColors IdentifiesWithTerminalColors
  simp only [h]

/-! ## Definitions 1 and 3 on the increasing enumeration -/

/-- Definition 1 as printed: `c^f_L(x_i) = f({x₀, …, x_i})`. -/
theorem prefixScheme_enum (f : Finset ℕ → P) (X : InfSet) (i : ℕ) :
    prefixScheme f X.carrier (X.enum i) = f ((Finset.range (i + 1)).image X.enum) := by
  classical
  have hinf : (setOf (· ∈ X.carrier)).Infinite := X.infinite
  unfold prefixScheme
  congr 1
  ext y
  simp only [prefixSet, InfSet.enum, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨hy, hyX⟩
    refine ⟨Nat.count (· ∈ X.carrier) y, ?_, Nat.nth_count hyX⟩
    have : Nat.count (· ∈ X.carrier) y ≤ i :=
      (Nat.count_le_iff_le_nth hinf).2 (Nat.lt_succ_iff.mp hy)
    omega
  · rintro ⟨a, ha, rfl⟩
    exact ⟨Nat.lt_succ_of_le ((Nat.nth_le_nth hinf).2 (Nat.lt_succ_iff.mp ha)),
      Nat.nth_mem_of_infinite hinf a⟩

/-- Definition 3 as printed: `c^J_L(x_i) = J(L)_i`. -/
theorem borelScheme_enum (J : InfSet → ℕ → P) (X : InfSet) (i : ℕ) :
    borelScheme J X.carrier (X.enum i) = J X i := by
  classical
  have h : X.carrier.Infinite := X.infinite
  simp only [borelScheme, dif_pos h]
  have hc : Nat.count (· ∈ X.carrier) (X.enum i) = i :=
    Nat.count_nth_of_infinite (p := (· ∈ X.carrier)) h i
  rw [show (⟨X.carrier, h⟩ : InfSet) = X from rfl]
  convert rfl using 2
  exact hc.symm

/-! ## Coherent sets (Definition 2) -/

/-- The paper's convention "no set is `0`-coherent" holds automatically. -/
theorem not_isCoherent_zero (f : Finset ℕ → P) (G : Finset ℕ) : ¬ IsCoherent f G 0 := by
  intro h
  have hu : ∀ g ∈ G, g < G.sup id + 1 := fun g hg =>
    Nat.lt_succ_of_le (Finset.le_sup (f := id) hg)
  obtain ⟨Pu, hcard, hPu⟩ := h (G.sup id + 1) hu
  have hmem := hPu {G.sup id + 1}
    (by
      intro s hs g hg
      rw [Finset.mem_singleton] at hs
      rw [hs]
      exact hu g hg)
    (Finset.mem_singleton_self _)
    (by
      intro s hs
      rw [Finset.mem_singleton] at hs
      exact hs.le)
  rw [Nat.le_zero, Finset.card_eq_zero] at hcard
  rw [hcard] at hmem
  exact Finset.notMem_empty _ hmem

/-- With a palette of size `k`, every finite set is `k`-coherent (p. 15). -/
theorem isCoherent_card [Fintype P] (f : Finset ℕ → P) (G : Finset ℕ) :
    IsCoherent f G (Fintype.card P) :=
  fun _ _ => ⟨Finset.univ, Finset.card_univ.le, fun _ _ _ _ => Finset.mem_univ _⟩

/-! ## Lemmas 5.1 and 5.2 -/

/-- Lemma 5.1 (p. 14). If `G` is `t`-coherent (`t ≥ 1`), then either there are
infinite `A ⊊ B` with `f(A_{≤x}) = f(B_{≤x})` for every `x ∈ A`, or some finite
`G' ⊇ G` is `(t − 1)`-coherent. -/
theorem lemma_5_1 (f : Finset ℕ → P) (G : Finset ℕ) (t : ℕ) (ht : 1 ≤ t)
    (hG : IsCoherent f G t) :
    (∃ A B : Set ℕ, A.Infinite ∧ B.Infinite ∧ A ⊂ B ∧
        ∀ x ∈ A, f (prefixSet A x) = f (prefixSet B x)) ∨
      ∃ G' : Finset ℕ, G ⊆ G' ∧ IsCoherent f G' (t - 1) :=
  let _ := ht
  lemma_5_1' f G t hG

/-- Lemma 5.2 (p. 16). If `G` is `t`-coherent (`t ≥ 1`), then either there are
infinite `B` and `A₀, A₁, …` such that every finite nonempty `T ⊆ B` lies in some
`A_i ⊊ B` with `f(A_{i,≤x}) = f(B_{≤x})` for every `x ∈ A_i`, or some finite
`G' ⊇ G` is `(t − 1)`-coherent. -/
theorem lemma_5_2 (f : Finset ℕ → P) (G : Finset ℕ) (t : ℕ) (ht : 1 ≤ t)
    (hG : IsCoherent f G t) :
    (∃ B : Set ℕ, ∃ A : ℕ → Set ℕ, B.Infinite ∧ (∀ i, (A i).Infinite) ∧
        ∀ T : Finset ℕ, T.Nonempty → (↑T : Set ℕ) ⊆ B →
          ∃ i, (↑T : Set ℕ) ⊆ A i ∧ A i ⊂ B ∧
            ∀ x ∈ A i, f (prefixSet (A i) x) = f (prefixSet B x)) ∨
      ∃ G' : Finset ℕ, G ⊆ G' ∧ IsCoherent f G' (t - 1) :=
  let _ := ht
  lemma_5_2' f G t hG

/-- Iterating Lemma 5.1 from a `t`-coherent set until alternative (1) holds
(proof of Theorem 6, p. 15). -/
theorem exists_pair_of_isCoherent (f : Finset ℕ → P) :
    ∀ (t : ℕ) (G : Finset ℕ), IsCoherent f G t →
      ∃ A B : Set ℕ, A.Infinite ∧ B.Infinite ∧ A ⊂ B ∧
        ∀ x ∈ A, f (prefixSet A x) = f (prefixSet B x) := by
  intro t
  induction t with
  | zero => intro G hG; exact absurd hG (not_isCoherent_zero f G)
  | succ t ih =>
    intro G hG
    rcases lemma_5_1 f G (t + 1) (Nat.succ_pos t) hG with h | ⟨G', -, hG'⟩
    · exact h
    · exact ih G' hG'

/-- Iterating Lemma 5.2 from a `t`-coherent set until alternative (1) holds
(proof of Theorem 7, p. 16). -/
theorem exists_family_of_isCoherent (f : Finset ℕ → P) :
    ∀ (t : ℕ) (G : Finset ℕ), IsCoherent f G t →
      ∃ B : Set ℕ, ∃ A : ℕ → Set ℕ, B.Infinite ∧ (∀ i, (A i).Infinite) ∧
        ∀ T : Finset ℕ, T.Nonempty → (↑T : Set ℕ) ⊆ B →
          ∃ i, (↑T : Set ℕ) ⊆ A i ∧ A i ⊂ B ∧
            ∀ x ∈ A i, f (prefixSet (A i) x) = f (prefixSet B x) := by
  intro t
  induction t with
  | zero => intro G hG; exact absurd hG (not_isCoherent_zero f G)
  | succ t ih =>
    intro G hG
    rcases lemma_5_2 f G (t + 1) (Nat.succ_pos t) hG with h | ⟨G', -, hG'⟩
    · exact h
    · exact ih G' hG'

/-- A collection `B, A₀, A₁, …` as in Lemma 5.2 (1) violates Theorem 4's
condition at `B` (proof of Theorem 7, p. 16). -/
theorem not_tellTaleCondition_of_family (f : Finset ℕ → P) (B : Set ℕ) (A : ℕ → Set ℕ)
    (hB : B.Infinite)
    (hA : ∀ T : Finset ℕ, T.Nonempty → (↑T : Set ℕ) ⊆ B →
      ∃ i, (↑T : Set ℕ) ⊆ A i ∧ A i ⊂ B ∧
        ∀ x ∈ A i, f (prefixSet (A i) x) = f (prefixSet B x)) :
    ¬ TerminalTellTaleCondition (fun n => Nat.casesOn n B A) (prefixScheme f) := by
  intro h
  obtain ⟨T, hTB, hT⟩ := h 0
  obtain ⟨b, hb⟩ := hB.nonempty
  obtain ⟨i, hTi, hiB, hcol⟩ := hA (insert b T) (Finset.insert_nonempty b T)
    (by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hb
      · exact hTB hy)
  rcases hT (i + 1) hiB with hno | ⟨x, hx, hne⟩
  · exact hno (fun y hy => hTi (Finset.mem_insert_of_mem hy))
  · exact hne (hcol x hx)

/-! ## Galvin–Prikry, Borel sets and Lemma 5.3 -/

/-- The σ-algebra generated by the basic open sets (9) is the trace on `[ℕ]^ω`
of the Borel σ-algebra of Cantor space (Mathlib's product σ-algebra on
`Set ℕ`). -/
theorem InfSet.measurableSpace_eq_comap :
    (inferInstance : MeasurableSpace InfSet) =
      MeasurableSpace.comap InfSet.carrier (inferInstance : MeasurableSpace (Set ℕ)) :=
  InfSet.measurableSpace_eq_comap'

/-- For a countable discrete palette, the σ-algebra generated by the basic open
sets (8) is Mathlib's product σ-algebra. -/
theorem seqBorel_eq_pi [Countable P] :
    seqBorel P = @MeasurableSpace.pi ℕ (fun _ => P) (fun _ => ⊤) :=
  seqBorel_eq_pi'

/-- Theorem 8 (Galvin–Prikry) in the paper's form: relative to any infinite
`Z`, for a Borel subset of `[ℕ]^ω` (footnote 3: from the published case `Z = ℕ`
by identifying `ℕ` with `Z`). A Borel subset of `[Z]^ω` is the trace of a Borel
subset of `[ℕ]^ω`, so this is the printed statement. -/
theorem theorem_8 (hGP : GalvinPrikry) (Z : InfSet) (R : Set InfSet) (hR : MeasurableSet R) :
    ∃ Y : InfSet, Y.carrier ⊆ Z.carrier ∧
      ((∀ X : InfSet, X.carrier ⊆ Y.carrier → X ∈ R) ∨
        (∀ X : InfSet, X.carrier ⊆ Y.carrier → X ∉ R)) :=
  theorem_8' hGP Z R hR

/-- Claim 5.4 (p. 20): `{T : J(S ∪ T)_m = p}` is Borel, for a Borel `J` with a
countable palette. -/
theorem claim_5_4 [Countable P] (J : InfSet → ℕ → P) (hJ : BorelMap J) (S : Finset ℕ)
    (m : ℕ) (p : P) :
    MeasurableSet {T : InfSet | J (InfSet.unionFinset S T) m = p} :=
  claim_5_4' J hJ S m p

/-- Lemma 5.3, the canonicalization lemma (p. 19): a Borel coloring with a
finite palette behaves like a finite-prefix coloring on the subsets of some
infinite `X`. -/
theorem lemma_5_3 (hGP : GalvinPrikry) [Finite P] (J : InfSet → ℕ → P) (hJ : BorelMap J) :
    ∃ X : InfSet, ∃ f : Finset ℕ → P, Canonicalizes J X f :=
  lemma_5_3' hGP J hJ

/-- Equation (12) (p. 21): with `π(n) = x_n` and `g(S) = f(π(S))`, the
finite-prefix coloring of `g` is the Borel coloring of `J` moved along `π`. -/
theorem canonical_prefix_eq (J : InfSet → ℕ → P) (X : InfSet) (f : Finset ℕ → P)
    (hX : Canonicalizes J X f) (L : Set ℕ) (hL : L.Infinite) (y : ℕ) (hy : y ∈ L) :
    prefixScheme (fun S => f (S.image X.enum)) L y = borelScheme J (X.enum '' L) (X.enum y) :=
  canonical_prefix_eq' J X f hX L hL y hy

/-- The transfer of tell-tales in the proof of Theorem 9 (equations (13)–(15)):
along an injection `π` that carries the colors of `c'` to those of `c`,
identifiability of the image collection gives identifiability of `F`. -/
theorem identifiable_transfer [Countable P] (π : ℕ → ℕ) (hπ : Function.Injective π)
    (F : Generic.LanguageFamily ℕ) (c c' : TerminalScheme P)
    (hc : ∀ i, ∀ y ∈ F i, c' (F i) y = c (π '' F i) (π y))
    (h : IdentifiableWithTerminalColors (fun i => π '' F i) c) :
    IdentifiableWithTerminalColors F c' := by
  classical
  rw [terminal_characterization] at h ⊢
  intro i
  obtain ⟨T, hTi, hT⟩ := h i
  refine ⟨T.preimage π hπ.injOn, ?_, fun j hj => ?_⟩
  · intro y hy
    rw [Finset.coe_preimage] at hy
    obtain ⟨y', hy', hyy'⟩ := hTi hy
    rw [← hπ hyy']
    exact hy'
  · have hj' : π '' F j ⊂ π '' F i := hπ.image_strictMono hj
    rcases hT j hj' with hno | ⟨z, ⟨y, hy, rfl⟩, hne⟩
    · left
      intro hsub
      apply hno
      intro z hz
      obtain ⟨y, -, rfl⟩ := hTi hz
      exact ⟨y, hsub (by rw [Finset.coe_preimage]; exact hz), rfl⟩
    · right
      refine ⟨y, hy, ?_⟩
      rw [hc j y hy, hc i y (hj.1 hy)]
      exact hne

/-! ## Theorem 5: almost-disjoint families and transfinite recursion -/

/-- Equation (2) and the families `M_α` (p. 11–12): every infinite `L` has
continuum many infinite subsets, indexed injectively by infinite bit strings,
with pairwise finite intersections. -/
theorem exists_almostDisjoint_family (L : Set ℕ) (hL : L.Infinite) :
    ∃ M : (ℕ → Bool) → Set ℕ, Function.Injective M ∧ (∀ r, M r ⊆ L ∧ (M r).Infinite) ∧
      ∀ r s, r ≠ s → (M r ∩ M s).Finite :=
  GenLimit.Support.AlmostDisjoint.exists_family L hL

/-- The transfinite recursion of Theorem 5 (pp. 12–13): sets `J_L ⊆ L` with
`J_L ∩ L' ≠ J_{L'}` whenever `L' ⊊ L` are infinite. -/
theorem exists_red_sets : ∃ J : Set ℕ → Set ℕ, (∀ L, J L ⊆ L) ∧
    ∀ L L', L.Infinite → L'.Infinite → L' ⊂ L → J L ∩ L' ≠ J L' :=
  RedSets.exists_red_sets'

/-- The last paragraph of the proof of Theorem 5 (p. 13): the red sets give a
distinguishable coloring. -/
theorem distinguishable_of_redSets (J : Set ℕ → Set ℕ) (hsub : ∀ L, J L ⊆ L)
    (C : Set (Set ℕ)) (h : ∀ L ∈ C, ∀ L' ∈ C, L' ⊂ L → J L ∩ L' ≠ J L') :
    DistinguishableColoring C (redScheme J) := by
  classical
  intro L hL L' hL' hss
  by_contra hall
  push_neg at hall
  apply h L hL L' hL' hss
  ext x
  constructor
  · rintro ⟨hxJ, hxL'⟩
    have hx := hall x hxL'
    simp only [redScheme, decide_eq_decide] at hx
    exact hx.mpr hxJ
  · intro hxJ
    have hxL' : x ∈ L' := hsub L' hxJ
    have hx := hall x hxL'
    simp only [redScheme, decide_eq_decide] at hx
    exact ⟨hx.mp hxJ, hxL'⟩

/-! ## Theorem 10: the [CKP26] trace coloring -/

/-- [CKP26]: the trace coloring (16)–(17) distinguishes every nonempty proper
sublanguage (the paper's footnote 4 claims this for all of `2^{Σ*}`; it fails
for the empty language, see `Probes.not_distinguishable_with_empty`). -/
theorem ckpTrace_distinguishes {σ : Type} [Fintype σ] (L L' : Set (List σ)) (hL' : L'.Nonempty)
    (hss : L' ⊂ L) : ∃ x ∈ L', ckpTrace L' x ≠ ckpTrace L x :=
  ckpTrace_distinguishes' L L' hL' hss

/-- The labels (16) lie in `{0, …, |Σ| + 1}`, the palette of the encoding `b`. -/
theorem ckpLabel_le {σ : Type} [Fintype σ] (L : Set (List σ)) (y : List σ) :
    ckpLabel L y ≤ Fintype.card σ + 1 :=
  ckpLabel_le_card L y

/-- The distinguishability half of Theorem 10: moving `ckpTrace_distinguishes`
to `ℕ` along `e`, with `b` injective on the traces that occur. -/
theorem ckpMap_distinguishable {σ : Type} [Fintype σ] (e : List σ ≃ ℕ) (b : List ℕ → ℕ)
    (hb : Set.InjOn b {l | l ≠ [] ∧ ∀ v ∈ l, v ≤ Fintype.card σ + 1}) :
    DistinguishableColoring infiniteLanguages (borelScheme (ckpMap e b)) :=
  ckpMap_distinguishable' e b hb

/-- Claim 5.5 (p. 23): the map `J` of Theorem 10 is Borel. -/
theorem claim_5_5 {σ : Type} [Fintype σ] (e : List σ ≃ ℕ) (b : List ℕ → ℕ) :
    BorelMap (ckpMap e b) :=
  claim_5_5' e b

/-! ## Remarks 1–3: finite languages -/

/-- The argument of Remarks 1 and 2: if a two-color scheme is distinguishing on
the infinite languages, its three-color extension meets Theorem 4's condition
on every countable collection (tell-tale `L` for finite `L`, one element of `L`
otherwise). -/
theorem tellTaleCondition_extendScheme3 (c : TerminalScheme Bool)
    (hc : DistinguishableColoring infiniteLanguages c) (F : Generic.LanguageFamily ℕ) :
    TerminalTellTaleCondition F (extendScheme3 c) := by
  classical
  intro i
  by_cases hfin : (F i).Finite
  · refine ⟨hfin.toFinset, by simp, fun j hj => Or.inl fun hT => hj.2 fun y hy => ?_⟩
    exact hT (by simpa using hy)
  · obtain ⟨a, ha⟩ := Set.Infinite.nonempty hfin
    refine ⟨{a}, by simpa using ha, fun j hj => ?_⟩
    by_cases haj : a ∈ F j
    · right
      by_cases hjfin : (F j).Finite
      · refine ⟨a, haj, ?_⟩
        simp only [extendScheme3, if_pos hjfin, if_neg hfin]
        split <;> decide
      · obtain ⟨x, hx, hne⟩ := hc (F i) hfin (F j) hjfin hj
        refine ⟨x, hx, ?_⟩
        simp only [extendScheme3, if_neg hjfin, if_neg hfin]
        cases h1 : c (F j) x <;> cases h2 : c (F i) x <;> simp_all
    · exact Or.inl fun hT => haj (hT (by simp))

/-- Remark 2 (p. 13): with a third color for the finite languages, one
collection-independent scheme identifies every countable collection of
subsets of `ℕ`, finite or infinite. -/
theorem remark_2 : ∃ c : TerminalScheme (Fin 3), ∀ F : Generic.LanguageFamily ℕ,
    IdentifiableWithTerminalColors F c := by
  obtain ⟨J, hsub, hJ⟩ := exists_red_sets
  have hc : DistinguishableColoring infiniteLanguages (redScheme J) :=
    distinguishable_of_redSets J hsub infiniteLanguages
      (fun L hL L' hL' hss => hJ L L' hL hL' hss)
  exact ⟨extendScheme3 (redScheme J), fun F =>
    identifiable_of_tellTaleCondition F _ (tellTaleCondition_extendScheme3 _ hc F)⟩

/-- Remark 1 (p. 11, and footnote 2): every countable collection, possibly with
finite languages, is identifiable with three terminal colors. -/
theorem remark_1 (F : Generic.LanguageFamily ℕ) :
    ∃ c : TerminalScheme (Fin 3), IdentifiableWithTerminalColors F c := by
  obtain ⟨c, hc⟩ := remark_2
  exact ⟨c, hc F⟩

end GenLimit.GloballyConsistentColoring
