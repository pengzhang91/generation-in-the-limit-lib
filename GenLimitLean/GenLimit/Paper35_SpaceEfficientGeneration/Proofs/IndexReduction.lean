import GenLimit.Paper35_SpaceEfficientGeneration.Proofs.Reduction
import GenLimit.Paper35_SpaceEfficientGeneration.Proofs.Transport
import GenLimit.Support.StreamPrefix

/-!
# P35 proofs: the `INDEX_n` reduction (Lemma 12 and Appendix D)

Blueprint ids `I1`–`I10`. Alice feeds the code strings outside the blocks
`L_{map(j, x_j)}`; Bob resumes from her memory state, feeds the code strings
outside the blocks of coordinate `i`, then all strings starting with `0`.
The stream presents `Base(i, x_i)`. Bob decodes with a classical choice of
the unique `q` whose test holds eventually; uniqueness makes the protocol
correct, and Lemma 11 bounds the number of memory states.
-/

namespace GenLimit.SpaceEfficientGeneration.Proofs

open GenLimit.SpaceEfficientGeneration
open scoped symmDiff

universe u v

/-- I1. Lemma 11, counting form (moved here from `Results.Supporting`). -/
theorem index_card_le {n k : ℕ} {Msg : Type v} [Fintype Msg] (P : IndexProtocol n k Msg)
    (hP : P.Correct) : k ^ n ≤ Fintype.card Msg := by
  have hinj : Function.Injective P.alice := by
    intro x y hxy
    funext i
    rw [← hP x i, ← hP y i, hxy]
  have h := Fintype.card_le_of_injective P.alice hinj
  simpa [Fintype.card_fun, Fintype.card_fin] using h

section Restart

variable {σ : Type u} {Mem : Type v}

/-- I2. The learner restarted from memory `m`. -/
def withInit (A : StreamingLearner σ Mem) (m : Mem) : StreamingLearner σ Mem :=
  { A with init := m }

/-- I2. After a finite prefix, the run continues from the prefix's memory. -/
theorem memoryAt_prependStream (A : StreamingLearner σ Mem) (P : List (List σ))
    (rest : ℕ → List σ) (t : ℕ) :
    A.memoryAt (Support.prependStream P rest) (P.length + t) =
      (withInit A (P.foldl A.readString A.init)).memoryAt rest t := by
  sorry

theorem hypLang_prependStream (A : StreamingLearner σ Mem) (P : List (List σ))
    (rest : ℕ → List σ) (t : ℕ) :
    A.hypLang (Support.prependStream P rest) (P.length + t) =
      (withInit A (P.foldl A.readString A.init)).hypLang rest t := by
  sorry

end Restart

section Streams

variable (κ : ℕ) [NeZero κ]

/-- I3. A surjective enumeration of the strings starting with `0`. -/
theorem exists_zeroEnum : ∃ z : ℕ → List (Fin κ), Set.range z = zeroStrings κ := by
  sorry

/-- The enumeration of I3. -/
noncomputable def zeroEnum : ℕ → List (Fin κ) :=
  Classical.choose (exists_zeroEnum κ)

/-- Alice's strings: code strings outside every block `L_{map(j, x_j)}`. -/
def aliceSet (p ℓ n : ℕ) (x : Fin n → Fin κ) : Set (List (Fin κ)) :=
  codeStrings κ p ℓ \ ⋃ j : Fin n, blockLanguage κ p ℓ (indexMap κ j (x j))

/-- Bob's strings: code strings outside every block of coordinate `i`. -/
def bobSet (p ℓ n : ℕ) (i : Fin n) : Set (List (Fin κ)) :=
  codeStrings κ p ℓ \ ⋃ q : Fin κ, blockLanguage κ p ℓ (indexMap κ i q)

/-- A list enumerating a subset of the (finite) code strings. -/
noncomputable def codeList (p ℓ : ℕ) (S : Set (List (Fin κ))) : List (List (Fin κ)) :=
  ((codeStrings_finite κ p ℓ).subset (Set.inter_subset_left (s := codeStrings κ p ℓ) (t := S))).toFinset.toList

/-- Bob's continuation: his strings, then the `0`-strings. -/
noncomputable def bobStream (p ℓ n : ℕ) (i : Fin n) : ℕ → List (Fin κ) :=
  Support.prependStream (codeList κ p ℓ (bobSet κ p ℓ n i)) (zeroEnum κ)

/-- The whole reduction stream for Alice's `x` and Bob's `i`. -/
noncomputable def reductionStream (p ℓ n : ℕ) (x : Fin n → Fin κ) (i : Fin n) :
    ℕ → List (Fin κ) :=
  Support.prependStream (codeList κ p ℓ (aliceSet κ p ℓ n x)) (bobStream κ p ℓ n i)

/-- I4. The reduction stream presents `Base(i, x_i)`. -/
theorem reductionStream_presents (hκ : 1 < κ) {p ℓ n : ℕ} (hp : 1 ≤ p)
    (hnp : n ≤ κ ^ (p - 1)) (x : Fin n → Fin κ) (i : Fin n) :
    Generic.Presents (reductionStream κ p ℓ n x i) (baseLanguage κ p ℓ i (x i)) := by
  sorry

end Streams

section Core

variable {κ : ℕ} [NeZero κ]

/-- I5. The protocol: if a test `G i q` on hypotheses holds eventually for
`q = x_i` on every reduction stream, and holds for at most one `q` at a
time, then the learner has at least `κⁿ` memory states. -/
theorem index_lower_bound_of_decoder {Mem : Type v} [Fintype Mem]
    (A : StreamingLearner (Fin κ) Mem) {p ℓ n : ℕ}
    (G : Fin n → Fin κ → Set (List (Fin κ)) → Prop)
    (huniq : ∀ i q q' H, G i q H → G i q' H → q = q')
    (hconv : ∀ x i, ∃ T, ∀ t, T ≤ t → G i (x i) (A.hypLang (reductionStream κ p ℓ n x i) t)) :
    κ ^ n ≤ Fintype.card Mem := by
  sorry

/-- I6. Lemma 12 over `Fin κ`, with a memory-state count. -/
theorem lemma_12_fin (hκ : 2 ≤ κ) {n p ℓ s : ℕ} (hp : 1 ≤ p) (hnp : n ≤ κ ^ (p - 1))
    (hs : 2 * p + ℓ + 5 ≤ s) {Mem : Type v} [Fintype Mem] (A : StreamingLearner (Fin κ) Mem)
    (hcard : Fintype.card Mem < κ ^ n) {Δ : ℕ}
    (hgen : A.GeneratesWithGap (dfaClass (Fin κ) s) Δ) : κ ^ ℓ ≤ Δ := by
  sorry

/-- I7. Appendix D over `Fin κ`. -/
theorem lemma_12_symmDiff_fin (hκ : 2 ≤ κ) {n p ℓ s : ℕ} (hp : 1 ≤ p)
    (hnp : n ≤ κ ^ (p - 1)) (hs : 2 * p + ℓ + 5 ≤ s) {Mem : Type v} [Fintype Mem]
    (A : StreamingLearner (Fin κ) Mem) (hcard : Fintype.card Mem < κ ^ n) {Δ : ℕ}
    (hgen : A.GeneratesWithSymmDiff (dfaClass (Fin κ) s) Δ) : κ ^ ℓ ≤ Δ := by
  sorry

end Core

section AnyAlphabet

/-- I8. Lemma 12 (integer form) over any alphabet of size `k ≥ 2`. -/
theorem lemma_12 (σ : Type u) [Fintype σ] [DecidableEq σ] (hk : 2 ≤ Fintype.card σ)
    {n p ℓ s m : ℕ} (hp : 1 ≤ p) (hnp : n ≤ Fintype.card σ ^ (p - 1))
    (hs : 2 * p + ℓ + 5 ≤ s) (hm : 2 ^ m < Fintype.card σ ^ n)
    {Mem : Type v} [Fintype Mem] (A : StreamingLearner σ Mem) (hA : A.UsesAtMostBits m)
    {Δ : ℕ} (hgen : A.GeneratesWithGap (dfaClass σ s) Δ) :
    Fintype.card σ ^ ℓ ≤ Δ := by
  sorry

/-- I9. Appendix D over any alphabet of size `k ≥ 2`. -/
theorem lemma_12_symmDiff (σ : Type u) [Fintype σ] [DecidableEq σ]
    (hk : 2 ≤ Fintype.card σ) {n p ℓ s m : ℕ} (hp : 1 ≤ p)
    (hnp : n ≤ Fintype.card σ ^ (p - 1)) (hs : 2 * p + ℓ + 5 ≤ s)
    (hm : 2 ^ m < Fintype.card σ ^ n) {Mem : Type v} [Fintype Mem]
    (A : StreamingLearner σ Mem) (hA : A.UsesAtMostBits m) {Δ : ℕ}
    (hgen : A.GeneratesWithSymmDiff (dfaClass σ s) Δ) :
    Fintype.card σ ^ ℓ ≤ Δ := by
  sorry

end AnyAlphabet

end GenLimit.SpaceEfficientGeneration.Proofs
