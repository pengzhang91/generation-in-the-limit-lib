import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Proofs.Common

/-!
# Paper 47 proofs: Theorem 8 (P16's binary block family under noise)

Blueprint ids BK1–BK4 (added in step 3). P16's `Blocks.family ℓ n` has a
finite whole intersection with at least `2^{n^{|F|}}` words (the argument
of P16's `binary_obstruction`, restated for the whole family), and each
language `L_d` has infinitely many private strings: `d` repeated more than
`n` times overflows the counter of `d` and leaves every other counter at
`0`. This settles RISK R1.
-/

namespace GenLimit.SampleComplexityNPF.Proofs

open GenLimit.Generic GenLimit.ComplexityBarriers GenLimit.ComplexityBarriers.Blocks
open scoped Classical

/-- BK1: membership in the whole intersection of the block family. -/
theorem mem_family_inter (n ℓ : ℕ) (w : List Bool) :
    w ∈ Support.classIntersection (family ℓ n : Set (Set (List Bool))) ↔
      ∀ d : Address ℓ, w ∈ binaryLanguage n d := by
  constructor
  · intro h d
    exact h _ (Finset.mem_image_of_mem _ (Finset.mem_univ d))
  · intro h L hL
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hL
    exact h d

/-- BK2: the whole intersection of the block family is finite. -/
theorem family_inter_finite (n ℓ : ℕ) :
    (Support.classIntersection (family ℓ n : Set (Set (List Bool)))).Finite := by
  let d : Address ℓ := ⟨List.replicate ℓ false, by simp⟩
  apply (shortWords Bool ((ℓ + 1) * (n + 1) ^ (Fintype.card (Address ℓ)))).finite_toSet.subset
  intro w hw
  have hall := (mem_family_inter ..).mp hw
  obtain ⟨ts, rfl, _⟩ := hall d
  have hl := common_length n (ts.map Prod.fst) (fun e ↦ (mem_encoded ..).mp (hall e))
  apply (mem_shortWords ..).mpr
  rw [encode_length]
  apply Nat.mul_lt_mul_of_pos_left _ (Nat.succ_pos ℓ)
  simpa using hl

/-- BK3: the whole intersection has at least `2^{n^{|F|}}` words. -/
theorem family_inter_ncard (n ℓ : ℕ) :
    2 ^ (n ^ (family ℓ n).card) ≤
      (Support.classIntersection (family ℓ n : Set (Set (List Bool)))).ncard := by
  letI : Nonempty (Address ℓ) := ⟨⟨List.replicate ℓ false, by simp⟩⟩
  obtain ⟨w, hsize, hgood⟩ := exists_long_common (D := Address ℓ) n
  let tokens := fun b : Fin w.length → Bool ↦ List.ofFn (fun i ↦ (w.get i, b i))
  let f := fun b ↦ Blocks.encode (tokens b)
  have ht (b) : (tokens b).map Prod.fst = w := by
    simp [tokens, List.map_ofFn, Function.comp_def]
  have hi : Function.Injective f := by
    intro b c he
    have hh := congrArg (List.map Prod.snd) (encode_injective ℓ he)
    exact List.ofFn_injective (by simpa [tokens, List.map_ofFn, Function.comp_def] using hh)
  have hf := family_inter_finite n ℓ
  have hsub : Set.range f ⊆ Support.classIntersection (family ℓ n : Set (Set (List Bool))) := by
    rintro _ ⟨b, rfl⟩
    apply (mem_family_inter ..).mpr
    intro d
    exact (mem_encoded ..).mpr (ht b ▸ hgood d)
  have hc := Set.ncard_le_ncard hsub hf
  rw [Set.ncard_range_of_injective hi, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin] at hc
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) ?_).trans hc
  simpa [Address] using hsize

/-- BK4: each language of the block family has infinitely many strings
outside it that lie in every other language of the family. -/
theorem family_private_infinite {ℓ n : ℕ} (d : Address ℓ) :
    {x | x ∉ binaryLanguage n d ∧
      ∀ L' ∈ family ℓ n, L' ≠ binaryLanguage n d → x ∈ L'}.Infinite := by
  let g := fun j : ℕ => Blocks.encode (List.replicate (n + 1 + j) (d, false))
  have hg : Function.Injective g := by
    intro i j h
    simpa using congrArg List.length (encode_injective ℓ h)
  apply (Set.infinite_range_of_injective hg).mono
  rintro _ ⟨j, rfl⟩
  have hmap : (List.replicate (n + 1 + j) (d, false)).map Prod.fst =
      List.replicate (n + 1 + j) d := by simp
  refine ⟨?_, ?_⟩
  · rw [mem_encoded, hmap]
    rintro ⟨c, hc⟩
    rw [run_replicate_self] at hc
    split_ifs at hc with h1 h2
    · omega
    · omega
  · intro L' hL' hne
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hL'
    have hed : e ≠ d := fun h => hne (h ▸ rfl)
    rw [mem_encoded, hmap]
    exact ⟨0, run_absent n e _ (by simp [hed])⟩

end GenLimit.SampleComplexityNPF.Proofs
