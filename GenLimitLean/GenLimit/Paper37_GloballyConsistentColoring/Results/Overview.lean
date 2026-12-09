import GenLimit.Paper37_GloballyConsistentColoring.Results.Supporting
import GenLimit.Paper37_GloballyConsistentColoring.Proofs.Sentinel
import GenLimit.Paper37_GloballyConsistentColoring.Proofs.PrefixCode

/-!
# Paper 37: main results

Moses Charikar, Jon Kleinberg and Chirag Pabbaraju, *Globally Consistent
Coloring Schemes for Language Identification*, arXiv:2607.11606v1.

* Theorem 4: identification with terminal colors is characterized by colored
  finite tell-tales (derived from Angluin's characterization, P00A).
* Proposition 4.1 (= Theorem 1): every countable collection of infinite
  languages has a collection-dependent distinguishing 2-coloring.
* Theorem 5 (with Theorem 2): one collection-independent 2-coloring of all
  infinite subsets of `ℕ` is distinguishing, hence identifies every countable
  subcollection.
* Theorems 6 and 7: no finite-prefix coloring with a finite palette does this.
* Theorem 9 (= Theorem 3): no Borel coloring with a finite palette does this.
  It takes the Galvin–Prikry theorem as an explicit hypothesis `GalvinPrikry`.
* Theorem 10: the [CKP26] trace coloring, encoded as a terminal coloring with
  palette `ℕ`, is Borel and distinguishing.
-/

namespace GenLimit.GloballyConsistentColoring.Results

open GenLimit.GloballyConsistentColoring

variable {P : Type}

/-! ## Section 3: the characterization -/

/-- Theorem 4 (p. 10, essentially [CKP26, Theorem 1]). A countable collection
is identifiable in the limit with the terminal colors of `{c_L}` iff every
language `L` has a finite `T_L ⊆ L` such that every proper sublanguage `L'` in
the collection misses part of `T_L` or colors some `x ∈ L'` differently. -/
theorem theorem_4 [Countable P] (F : Generic.LanguageFamily ℕ) (c : TerminalScheme P) :
    IdentifiableWithTerminalColors F c ↔ TerminalTellTaleCondition F c :=
  terminal_characterization F c

/-! ## Section 4: two colors suffice -/

/-- Proposition 4.1 (p. 10). Every countable collection of infinite languages
has terminal 2-coloring functions, depending on the collection, that satisfy
the distinguishable coloring condition and hence identify it. -/
theorem proposition_4_1 (F : Generic.LanguageFamily ℕ) (hF : AllInfinite F) :
    ∃ c : TerminalScheme Bool,
      DistinguishableColoring (Set.range F) c ∧ IdentifiableWithTerminalColors F c :=
  ⟨sentinelScheme F hF, sentinelScheme_distinguishable F hF,
    identifiable_of_distinguishable F _ (sentinelScheme_distinguishable F hF)⟩

/-- Theorem 5 (p. 11). One family of terminal 2-coloring functions for all
infinite subsets of `ℕ` satisfies the distinguishable coloring condition. -/
theorem theorem_5 : ∃ c : TerminalScheme Bool, DistinguishableColoring infiniteLanguages c := by
  obtain ⟨J, hsub, hJ⟩ := exists_red_sets
  exact ⟨redScheme J, distinguishable_of_redSets J hsub infiniteLanguages
    (fun L hL L' hL' hss => hJ L L' hL hL' hss)⟩

/-- Theorem 1 (p. 4) restates Proposition 4.1. -/
theorem theorem_1 (F : Generic.LanguageFamily ℕ) (hF : AllInfinite F) :
    ∃ c : TerminalScheme Bool, IdentifiableWithTerminalColors F c := by
  obtain ⟨c, -, hc⟩ := proposition_4_1 F hF
  exact ⟨c, hc⟩

/-- Theorem 2 (p. 4). One collection-independent family of terminal 2-coloring
functions identifies every countable subcollection of the infinite subsets of
`ℕ`. -/
theorem theorem_2 : ∃ c : TerminalScheme Bool, ∀ F : Generic.LanguageFamily ℕ,
    AllInfinite F → IdentifiableWithTerminalColors F c := by
  obtain ⟨c, hc⟩ := theorem_5
  refine ⟨c, fun F hF => identifiable_of_distinguishable F c ?_⟩
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hss
  exact hc (F i) (hF i) (F j) (hF j) hss

/-! ## Section 5.1: finite-prefix colorings -/

/-- Theorem 6 (p. 14). For every finite-prefix coloring with a finite palette,
some countable collection of infinite languages violates the distinguishable
coloring condition. -/
theorem theorem_6 [Finite P] (f : Finset ℕ → P) :
    ∃ F : Generic.LanguageFamily ℕ, AllInfinite F ∧
      ¬ DistinguishableColoring (Set.range F) (prefixScheme f) := by
  haveI : Fintype P := Fintype.ofFinite P
  obtain ⟨A, B, hA, hB, hAB, hcol⟩ := exists_pair_of_isCoherent f (Fintype.card P) ∅
    (isCoherent_card f ∅)
  refine ⟨fun n => Nat.casesOn n B (fun _ => A), fun n => ?_, fun hd => ?_⟩
  · cases n with
    | zero => exact hB
    | succ i => exact hA
  · obtain ⟨x, hx, hne⟩ := hd B ⟨0, rfl⟩ A ⟨1, rfl⟩ hAB
    exact hne (hcol x hx)

/-- Theorem 7 (p. 16). For every finite-prefix coloring with a finite palette,
some countable collection of infinite languages is not identifiable in the
limit with these terminal colors. -/
theorem theorem_7 [Finite P] (f : Finset ℕ → P) :
    ∃ F : Generic.LanguageFamily ℕ, AllInfinite F ∧
      ¬ IdentifiableWithTerminalColors F (prefixScheme f) := by
  haveI : Fintype P := Fintype.ofFinite P
  obtain ⟨B, A, hB, hA, hT⟩ := exists_family_of_isCoherent f (Fintype.card P) ∅
    (isCoherent_card f ∅)
  refine ⟨fun n => Nat.casesOn n B A, fun n => ?_, fun hid => ?_⟩
  · cases n with
    | zero => exact hB
    | succ i => exact hA i
  · exact not_tellTaleCondition_of_family f B A hB hT ((theorem_4 _ _).1 hid)

/-! ## Section 5.2: Borel colorings -/

/-- Theorem 9 (p. 21). Assuming the Galvin–Prikry theorem: for every Borel
coloring with a finite palette, some countable collection of infinite languages
is not identifiable in the limit with these terminal colors. -/
theorem theorem_9 (hGP : GalvinPrikry) [Finite P] (J : InfSet → ℕ → P) (hJ : BorelMap J) :
    ∃ F : Generic.LanguageFamily ℕ, AllInfinite F ∧
      ¬ IdentifiableWithTerminalColors F (borelScheme J) := by
  obtain ⟨X, f, hX⟩ := lemma_5_3 hGP J hJ
  obtain ⟨F, hF, hnot⟩ := theorem_7 (fun S : Finset ℕ => f (S.image X.enum))
  have hmono : StrictMono X.enum := Nat.nth_strictMono X.infinite
  refine ⟨fun i => X.enum '' F i, fun i => (hF i).image hmono.injective.injOn, fun hid => ?_⟩
  exact hnot (identifiable_transfer X.enum hmono.injective F (borelScheme J) _
    (fun i y hy => canonical_prefix_eq J X f hX (F i) (hF i) y hy) hid)

/-- Theorem 3 (p. 5) restates Theorem 9. -/
theorem theorem_3 (hGP : GalvinPrikry) [Finite P] (J : InfSet → ℕ → P) (hJ : BorelMap J) :
    ∃ F : Generic.LanguageFamily ℕ, AllInfinite F ∧
      ¬ IdentifiableWithTerminalColors F (borelScheme J) :=
  theorem_9 hGP J hJ

/-- Remark 3 (p. 22). The lower bound persists when the coloring of the finite
languages is also prescribed: every scheme that is Borel on the infinite
languages fails on some countable collection of infinite languages. -/
theorem remark_3 (hGP : GalvinPrikry) [Finite P] (J : InfSet → ℕ → P) (hJ : BorelMap J)
    (c : TerminalScheme P) (hc : ∀ L : Set ℕ, L.Infinite → c L = borelScheme J L) :
    ∃ F : Generic.LanguageFamily ℕ, AllInfinite F ∧ ¬ IdentifiableWithTerminalColors F c := by
  obtain ⟨F, hF, hnot⟩ := theorem_9 hGP J hJ
  exact ⟨F, hF, fun h => hnot ((identifiable_congr F (fun i => hc (F i) (hF i))).1 h)⟩

/-! ## Section 5.3: Borel colorings with an infinite palette -/

/-- Theorem 10 (p. 22). For a finite alphabet `σ` with canonical ordering
`e : Σ* ≃ ℕ` and an encoding `b` of color sequences that is injective on the
sequences that occur, the [CKP26] trace coloring, encoded as the terminal
coloring (18) with palette `ℕ`, is given by a Borel map `J` and satisfies the
distinguishable coloring condition on all infinite languages. -/
theorem theorem_10 {σ : Type} [Fintype σ] (e : List σ ≃ ℕ) (b : List ℕ → ℕ)
    (hb : Set.InjOn b {l | l ≠ [] ∧ ∀ v ∈ l, v ≤ Fintype.card σ + 1}) :
    BorelMap (ckpMap e b) ∧
      DistinguishableColoring infiniteLanguages (borelScheme (ckpMap e b)) :=
  ⟨claim_5_5 e b, ckpMap_distinguishable e b hb⟩

/-- Theorem 10, existence form over `ℕ`: some Borel coloring with palette `ℕ`
is distinguishing on all infinite subsets of `ℕ`, so the finite palette in
Theorem 9 is necessary.

Note (Level 1, 9 Dec 2026). The printed existence statement is trivially
witnessed by the prefix code `J(L)_i = code(L_{≤x_i})`, a Borel map whose
terminal coloring is the finite-prefix coloring `prefixCodeScheme` with
palette `ℕ`. This proof uses that witness, so it does not depend on the
[CKP26] coloring. The paper's content is `theorem_10`, the specific [CKP26]
map, which is the registered Theorem 10. -/
theorem theorem_10_exists : ∃ J : InfSet → ℕ → ℕ,
    BorelMap J ∧ DistinguishableColoring infiniteLanguages (borelScheme J) :=
  ⟨prefixCodeMap, borelMap_prefixCodeMap, prefixCodeMap_distinguishable⟩

end GenLimit.GloballyConsistentColoring.Results
