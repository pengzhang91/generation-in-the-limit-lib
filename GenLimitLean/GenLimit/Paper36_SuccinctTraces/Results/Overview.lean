import GenLimit.Paper36_SuccinctTraces.Results.Supporting
import GenLimit.Paper36_SuccinctTraces.Proofs.LengthCode
import GenLimit.Paper36_SuccinctTraces.Proofs.Claim13

/-!
# Succinct machine-independent traces: main results

Moses Charikar, Jon Kleinberg and Chirag Pabbaraju, *Language Identification
with Succinct Machine-Independent Traces*, arXiv:2607.12443v1 (COLT 2026).

* Theorem 1: characterization of identification in the limit with color traces.
* Lemma 2 (Coloring Lemma) and Theorem 3: `k + 1` colors make every countable
  collection over a `k`-letter alphabet identifiable.
* Lemma 4 (State Coloring Lemma): `k + 1` state colors, optimal.
* Theorem 5: two colors suffice for infinite regular languages.
* Section 2: Proposition 6 (accept-reject coloring) and Example 1.
* Proposition 8: three colors are needed for the distinguishable condition
  over a binary alphabet.
* Section 3.1 and Appendix B.1: Lemma 9 (robust coloring) and Claim 13.

Conventions: see `Definitions`. The palette `{1, …, m}` is `Fin m`; two colors
are `Bool`. A countable collection is an indexed family `ℕ → Set (List σ)`.
-/

namespace GenLimit.SuccinctTraces.Results

open GenLimit.SuccinctTraces GenLimit.Generic

variable {σ P : Type}

/-- Theorem 1 (p. 4; proof pp. 15–16). For a countable collection over a finite
alphabet and trace colorings into a finite palette, the collection is
identifiable in the limit with color traces iff every language `L` has a finite
tell-tale `T_L ⊆ L` such that every proper sublanguage `L' ⊊ L` in the
collection either misses part of `T_L` or has a string with
`trace_{c_{L'}}(x) ≠ trace_{c_L}(x)`. -/
theorem theorem_1 [Finite σ] [Finite P] (F : Generic.LanguageFamily (List σ))
    (c : ColoringScheme σ P) :
    IdentifiableWithTraces F c ↔ TraceTellTaleCondition F c :=
  ⟨traceTellTaleCondition_of_identifiable F c, identifiable_of_traceTellTaleCondition F c⟩

/-- Lemma 2, the Coloring Lemma (p. 4; proof pp. 9–10). For any collection of
nonempty languages over an alphabet of size `k` there are trace colorings into a
palette of size `k + 1` satisfying the distinguishable coloring condition. -/
theorem lemma_2 [Fintype σ] (C : Set (Set (List σ))) (hC : ∀ L ∈ C, L.Nonempty) :
    ∃ c : ColoringScheme σ (Fin (Fintype.card σ + 1)), DistinguishableColoring C c :=
  ⟨paperColoring, fun L hL _ _ h => lemma_2_explicit (hC L hL) h⟩

/-- Theorem 3 (p. 4). Every countable collection over an alphabet of size `k` is
identifiable in the limit with trace colorings into a palette of size
`k + 1`.

Note (audit, 9 Dec 2026). Trivial as printed (`∀ C ∃ c`): a two-valued length
code with finite tell-tales identifies every countable collection over a finite
alphabet (audit Probe 2). The content is collection-independence, which is
`theorem_3_uniform`. -/
theorem theorem_3 [Fintype σ] (F : Generic.LanguageFamily (List σ)) :
    ∃ c : ColoringScheme σ (Fin (Fintype.card σ + 1)), IdentifiableWithTraces F c :=
  ⟨paperColoring, theorem_3_uniform F⟩

/-- Lemma 4, the State Coloring Lemma (p. 5; proof pp. 11–12). (1) Any
collection of automata with nonempty languages over an alphabet of size `k` has
state colorings into `k + 1` colors separating every `L(M) ⊊ L(M')`. (2) For
every `k` some collection of automata over a `k`-letter alphabet needs `k + 1`
colors. -/
theorem lemma_4 [Fintype σ] :
    (∀ {ι : Type} (M : ι → FinDFA σ), (∀ i, (M i).language.Nonempty) →
        ∃ c : ∀ i, (M i).State → Fin (Fintype.card σ + 1), StateDistinguishable M c) ∧
      ∀ k : ℕ, ∃ (n : ℕ) (M : Fin n → FinDFA (Fin k)), (∀ i, (M i).language.Nonempty) ∧
        ∀ (P : Type) [Fintype P] (c : ∀ i, (M i).State → P),
          StateDistinguishable M c → k + 1 ≤ Fintype.card P :=
  ⟨fun M hM => ⟨fun i => paperStateColoring (M i), lemma_4_explicit M hM⟩,
    fun k => ⟨k + 1, lowerBoundFinDFA k, lowerBoundFinDFA_nonempty k,
      fun P _ c h => lemma_4_lower_witness k P c h⟩⟩

/-- Theorem 5 (p. 5; proof pp. 12–13). A countable collection of infinite
regular languages is identifiable in the limit with two-color traces.

Note (Level 1, 9 Dec 2026). As printed, the theorem is trivial: the length code
`c_L(w) = [|w| = m(L)]`, where `m(L)` is the least index of `L` in the family,
already identifies every countable collection of infinite languages over a
finite alphabet, and regularity is never used. With finite tell-tales it
identifies every countable collection over a finite alphabet, and the length
code is a two-color state coloring of a DFA for each language (a product with a
saturating length counter), so the state-coloring reading is trivial too (audit
Probes 2 and 4). The proof below is that length
code (`lengthCode_identifiable`); the hypothesis `hreg` is kept only because
the statement is the printed one. The paper's own proof (Lemma 14 and state
colorings) is not needed. -/
theorem theorem_5 [Fintype σ] (F : Generic.LanguageFamily (List σ))
    (hreg : ∀ i, Language.IsRegular (F i)) (hinf : ∀ i, (F i).Infinite) :
    ∃ c : ColoringScheme σ Bool, IdentifiableWithTraces F c :=
  ⟨lengthCode F, lengthCode_identifiable F hinf⟩

/-- Proposition 6 (p. 7). A countable collection of reject-extendable languages
is identifiable in the limit with the accept-reject coloring. -/
theorem proposition_6 (F : Generic.LanguageFamily (List σ))
    (hF : ∀ i, RejectExtendable (F i)) : IdentifiableWithTraces F acceptReject :=
  identifiable_of_traceTellTaleCondition F _ (rejectExtendable_traceTellTaleCondition F hF)

/-- Example 1 (p. 8). The collection `{L_∞} ∪ {L_i : i ≥ 1}` over `{0, 1}` is not
identifiable in the limit with the accept-reject coloring. -/
theorem example_1 : ¬ IdentifiableWithTraces exampleOneFamily acceptReject :=
  exampleOne_not_identifiable

/-- Proposition 8 (p. 10). Some finite collection of nonempty languages over a
binary alphabet needs at least three colors for the distinguishable coloring
condition. -/
theorem proposition_8 :
    ∃ C : Set (Set (List Bool)), C.Finite ∧ (∀ L ∈ C, L.Nonempty) ∧
      ∀ (P : Type) [Fintype P] (c : ColoringScheme Bool P),
        DistinguishableColoring C c → 3 ≤ Fintype.card P :=
  ⟨propositionEightCollection, propositionEight_finite, propositionEight_nonempty,
    proposition_8_witness⟩

/-- Lemma 9, the Robust Coloring Lemma (p. 11; proof pp. 17–18). For nonempty
languages over an alphabet of size `k` and `ℓ > 0`, trace colorings into a
palette of size `max(8ℓ + 4, 8k^{2ℓ+1})` separate every `L ⊊ L'` with a string
of length at least `2ℓ` in `L` at Hamming distance more than `2ℓ`. -/
theorem lemma_9 [Fintype σ] (ℓ : ℕ) (hℓ : 0 < ℓ) (C : Set (Set (List σ)))
    (hC : ∀ L ∈ C, L.Nonempty) :
    ∃ c : ColoringScheme σ (Fin (robustPaletteSize ℓ (Fintype.card σ))),
      RobustDistinguishable ℓ C c :=
  ⟨robustColoring ℓ, fun L hL _ _ h hlong => lemma_9_explicit ℓ hℓ (hC L hL) h hlong⟩

/-- Claim 13 (p. 20). For `k ≥ 1` and `ℓ > 0` some finite collection of automata
over `{1, …, k}`, all of whose languages contain strings of length at least
`2ℓ`, needs at least `k^{2ℓ-1}` state colors for robust separation at distance
more than `2ℓ`. -/
theorem claim_13 (k ℓ : ℕ) (hk : 1 ≤ k) (hℓ : 0 < ℓ) :
    ∃ (n : ℕ) (M : Fin n → FinDFA (Fin k)),
      (∀ i, ∃ x ∈ (M i).language, 2 * ℓ ≤ x.length) ∧
      ∀ (P : Type) [Fintype P] (c : ∀ i, (M i).State → P),
        RobustStateDistinguishable ℓ M c → k ^ (2 * ℓ - 1) ≤ Fintype.card P :=
  ⟨k ^ (2 * ℓ - 1), claimThirteenDFA k ℓ, claimThirteenDFA_long k ℓ hk hℓ,
    fun P _ c h => claimThirteenDFA_card k ℓ hk hℓ P c h⟩

end GenLimit.SuccinctTraces.Results
