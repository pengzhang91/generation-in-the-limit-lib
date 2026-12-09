import GenLimit.Paper34_PolynomialTimeMistakeBounded.Examples
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Paper 34 proofs: parities as affine hyperplanes over `𝔽₂`

Source: Jimenez, Kozachinskiy, Opazo, arXiv:2606.16077v3, Proposition 8 (p. 6).

A word is a vector over `ZMod 2`; a parity language is an affine hyperplane.
The rank used for Proposition 8 is the dimension of the affine span of the seen
words (`parityRank`, the finrank of their `vectorSpan`). It grows when an
unseen word outside the core is listed, and it is at most `n - 1` inside a
parity language. The two inclusions of `commonCore_parityFamily` (odd sums of
seen words, i.e. the affine span) are also here.
-/

namespace GenLimit.PolynomialTimeMistakeBounded.Proofs

open GenLimit.Generic GenLimit.PolynomialTimeMistakeBounded

variable {n : ℕ}

/-- A word as a vector over `ZMod 2`. -/
def toVec (x : Word n) : Fin n → ZMod 2 := fun j => if x j then 1 else 0

/-- The sum over `𝔽₂` of the words of `T`, as a word: bit `j` is the parity of
the number of words of `T` with a 1 at `j`. -/
def oddSumWord (T : Finset (Word n)) : Word n :=
  fun j => decide (Odd (T.filter fun s => s j = true).card)

/-- The dimension of the affine span of the seen words over `𝔽₂`. -/
noncomputable def parityRank (S : Finset (Word n)) : ℕ :=
  Module.finrank (ZMod 2) (vectorSpan (ZMod 2) (toVec '' (S : Set (Word n))))

/-- PA1. The parity `x_{i₁} ⊕ ⋯ ⊕ x_{i_k}` is the sum over `𝔽₂` of the
coordinates in `I`. -/
theorem xorOn_eq_true_iff (I : Finset (Fin n)) (x : Word n) :
    xorOn I x = true ↔ ∑ j ∈ I, toVec x j = 1 := by
  classical
  have h1 : I ∩ ones x = I.filter (fun j => x j = true) := by
    ext j; simp [ones]
  have h2 : ∑ j ∈ I, toVec x j = (((I ∩ ones x).card : ℕ) : ZMod 2) := by
    rw [h1, ← Finset.sum_boole]
    simp [toVec]
  rw [h2, ZMod.natCast_eq_one_iff_odd]
  simp [xorOn]

theorem zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by revert z; decide

theorem mem_parityLanguage_iff (I : Finset (Fin n)) (c : Bool) (x : Word n) :
    x ∈ parityLanguage I c ↔ ∑ j ∈ I, toVec x j = (if c then 0 else 1) := by
  have key := xorOn_eq_true_iff I x
  show xorOn I x ≠ c ↔ _
  rcases zmod2_cases (∑ j ∈ I, toVec x j) with h | h <;> cases c <;>
    cases hx : xorOn I x <;> simp_all

/-- The linear functional `v ↦ ∑_{j ∈ I} v j`. -/
noncomputable def parityFunctional (I : Finset (Fin n)) : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  ∑ j ∈ I, LinearMap.proj j

theorem parityFunctional_apply (I : Finset (Fin n)) (v : Fin n → ZMod 2) :
    parityFunctional I v = ∑ j ∈ I, v j := by
  simp [parityFunctional]

theorem vectorSpan_le_ker {I : Finset (Fin n)} {c : Bool} {S : Finset (Word n)}
    (hS : (↑S : Set (Word n)) ⊆ parityLanguage I c) :
    vectorSpan (ZMod 2) (toVec '' (S : Set (Word n))) ≤ LinearMap.ker (parityFunctional I) := by
  unfold vectorSpan
  rw [Submodule.span_le]
  rintro _ ⟨p, ⟨a, ha, rfl⟩, q, ⟨b, hb, rfl⟩, rfl⟩
  have ha' := (mem_parityLanguage_iff I c a).1 (hS ha)
  have hb' := (mem_parityLanguage_iff I c b).1 (hS hb)
  simp only [SetLike.mem_coe, LinearMap.mem_ker, vsub_eq_sub, map_sub, parityFunctional_apply,
    Pi.sub_apply, Finset.sum_sub_distrib, ha', hb', sub_self]

/-- PA2. The rank grows with the seen words. -/
theorem parityRank_mono {S T : Finset (Word n)} (h : S ⊆ T) : parityRank S ≤ parityRank T :=
  Submodule.finrank_mono (vectorSpan_mono (ZMod 2) (Set.image_mono (Finset.coe_subset.2 h)))

/-- PA3. Listing a word outside the core of the seen words raises the rank: some
parity language contains the seen words and not `y`, its linear part vanishes
on `vectorSpan S` but not on `y - s`, so the span grows strictly. -/
theorem parityRank_lt_insert {S : Finset (Word n)} {y : Word n} (hS : S.Nonempty)
    (hy : y ∉ commonCore (parityFamily n) S) : parityRank S < parityRank (insert y S) := by
  classical
  obtain ⟨s0, hs0⟩ := hS
  simp only [commonCore, versionSpace, Set.mem_setOf_eq, not_forall] at hy
  obtain ⟨L, ⟨⟨I, c, hI, rfl⟩, hSL⟩, hyL⟩ := hy
  have hmem : toVec y -ᵥ toVec s0 ∈
      vectorSpan (ZMod 2) (toVec '' ((insert y S : Finset (Word n)) : Set (Word n))) :=
    vsub_mem_vectorSpan _ (Set.mem_image_of_mem _ (by simp))
      (Set.mem_image_of_mem _ (by simp [hs0]))
  have hnot : toVec y -ᵥ toVec s0 ∉ vectorSpan (ZMod 2) (toVec '' (S : Set (Word n))) := by
    intro h
    have := vectorSpan_le_ker hSL h
    simp only [SetLike.mem_coe, LinearMap.mem_ker, vsub_eq_sub, map_sub,
      parityFunctional_apply] at this
    have h0 := (mem_parityLanguage_iff I c s0).1 (hSL (Finset.mem_coe.2 hs0))
    have h1 : ¬ ∑ j ∈ I, toVec y j = (if c then 0 else 1) := fun h =>
      hyL ((mem_parityLanguage_iff I c y).2 h)
    rw [h0, sub_eq_zero] at this
    exact h1 this
  have hle : vectorSpan (ZMod 2) (toVec '' (S : Set (Word n))) ≤
      vectorSpan (ZMod 2) (toVec '' ((insert y S : Finset (Word n)) : Set (Word n))) :=
    vectorSpan_mono _ (Set.image_mono (by simp))
  have hlt := lt_of_le_of_ne hle (fun heq => hnot (heq ▸ hmem))
  unfold parityRank
  exact Submodule.finrank_lt_finrank_of_lt hlt

/-- PA4. Inside a parity language the rank is at most `n - 1`: the span lies in
the kernel of the nonzero functional `v ↦ ∑_{j ∈ I} v j`. -/
theorem parityRank_succ_le {S : Finset (Word n)} {L : Generic.Language (Word n)}
    (hL : L ∈ parityFamily n) (hS : (↑S : Set (Word n)) ⊆ L) : parityRank S + 1 ≤ n := by
  obtain ⟨I, c, ⟨j, hj⟩, rfl⟩ := hL
  have hle := Submodule.finrank_mono (vectorSpan_le_ker hS)
  have hlt : LinearMap.ker (parityFunctional (n := n) I) < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have : (fun k => if j = k then (1 : ZMod 2) else 0) ∈ LinearMap.ker (parityFunctional I) := by
      rw [htop]; trivial
    rw [LinearMap.mem_ker, parityFunctional_apply] at this
    rw [Finset.sum_eq_single j] at this
    · simp at this
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd hj h
  have this : Module.finrank (ZMod 2) (LinearMap.ker (parityFunctional (n := n) I)) <
        Module.finrank (ZMod 2) (Fin n → ZMod 2) := Submodule.finrank_lt hlt.ne
  rw [Module.finrank_fin_fun] at this
  unfold parityRank
  omega

theorem toVec_injective : Function.Injective (toVec (n := n)) := by
  intro x y h
  funext j
  have := congrFun h j
  cases hx : x j <;> cases hy : y j <;> simp_all [toVec]

theorem toVec_oddSumWord (T : Finset (Word n)) (j : Fin n) :
    toVec (oddSumWord T) j = ∑ t ∈ T, toVec t j := by
  classical
  have : ∑ t ∈ T, toVec t j = (((T.filter fun s => s j = true).card : ℕ) : ZMod 2) := by
    rw [← Finset.sum_boole]; simp [toVec]
  rw [this]
  by_cases h : Odd (T.filter fun s => s j = true).card
  · rw [(ZMod.natCast_eq_one_iff_odd).2 h]; simp [toVec, oddSumWord, h]
  · have : (((T.filter fun s => s j = true).card : ℕ) : ZMod 2) = 0 := by
      rcases zmod2_cases (((T.filter fun s => s j = true).card : ℕ) : ZMod 2) with h' | h'
      · exact h'
      · exact absurd ((ZMod.natCast_eq_one_iff_odd).1 h') h
    rw [this]; simp [toVec, oddSumWord, h]

/-- PA5. A parity language containing the seen words contains every sum of an
odd number of them. -/
theorem oddSumWord_mem {I : Finset (Fin n)} {c : Bool} {S T : Finset (Word n)}
    (hS : (↑S : Set (Word n)) ⊆ parityLanguage I c) (hT : T ⊆ S) (hodd : Odd T.card) :
    oddSumWord T ∈ parityLanguage I c := by
  rw [mem_parityLanguage_iff]
  have h1 : ∀ j, toVec (oddSumWord T) j = ∑ t ∈ T, toVec t j := by
    intro j
    classical
    have : ∑ t ∈ T, toVec t j = (((T.filter fun s => s j = true).card : ℕ) : ZMod 2) := by
      rw [← Finset.sum_boole]; simp [toVec]
    rw [this]
    by_cases h : Odd (T.filter fun s => s j = true).card
    · rw [(ZMod.natCast_eq_one_iff_odd).2 h]; simp [toVec, oddSumWord, h]
    · have : (((T.filter fun s => s j = true).card : ℕ) : ZMod 2) = 0 := by
        rcases zmod2_cases (((T.filter fun s => s j = true).card : ℕ) : ZMod 2) with h' | h'
        · exact h'
        · exact absurd ((ZMod.natCast_eq_one_iff_odd).1 h') h
      rw [this]; simp [toVec, oddSumWord, h]
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ t ∈ T, ∑ j ∈ I, toVec t j = (if c then 0 else 1) := fun t ht =>
    (mem_parityLanguage_iff I c t).1 (hS (Finset.mem_coe.2 (hT ht)))
  rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul]
  have : ((T.card : ℕ) : ZMod 2) = 1 := (ZMod.natCast_eq_one_iff_odd).2 hodd
  rw [this, one_mul]

/-- PA6. A word that is not a sum of an odd number of seen words is separated
from them by a parity language (linear duality over `𝔽₂`; for no seen words
any parity of the right value works). -/
theorem exists_parity_separating (hn : 1 ≤ n) {S : Finset (Word n)} {y : Word n}
    (hy : ¬ ∃ T ⊆ S, Odd T.card ∧ y = oddSumWord T) :
    ∃ I c, I.Nonempty ∧ (↑S : Set (Word n)) ⊆ parityLanguage I c ∧ y ∉ parityLanguage I c := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨s0, hs0⟩
  · refine ⟨{⟨0, hn⟩}, xorOn {⟨0, hn⟩} y, Finset.singleton_nonempty _, by simp, fun h => h rfl⟩
  let v : Word n → (Fin n → ZMod 2) × ZMod 2 := fun s => (toVec s, 1)
  have hvinj : Function.Injective v := fun a b h => toVec_injective (congrArg Prod.fst h)
  let U : Submodule (ZMod 2) ((Fin n → ZMod 2) × ZMod 2) := Submodule.span (ZMod 2) ((S.image v : Finset _) : Set _)
  have hz : v y ∉ U := by
    intro hmem
    obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 hmem
    rw [Finset.sum_image (fun a _ b _ h => hvinj h)] at hf
    set T := S.filter (fun s => f (v s) = 1) with hT
    have hfst : ∀ j, toVec y j = ∑ s ∈ S, f (v s) * toVec s j := by
      intro j
      have := congrArg (fun p => p.1 j) hf
      simpa [v, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply] using this.symm
    have hsnd : (1 : ZMod 2) = ∑ s ∈ S, f (v s) := by
      have := congrArg Prod.snd hf
      simpa [v, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply] using this.symm
    have hcard' : ((T.card : ℕ) : ZMod 2) = ∑ s ∈ S, f (v s) := by
      rw [hT, ← Finset.sum_boole]
      apply Finset.sum_congr rfl
      intro s _
      rcases zmod2_cases (f (v s)) with h | h <;> simp [h]
    have hcard : ((T.card : ℕ) : ZMod 2) = 1 := hcard'.trans hsnd.symm
    have hodd : Odd T.card := (ZMod.natCast_eq_one_iff_odd).1 hcard
    apply hy
    refine ⟨T, Finset.filter_subset _ _, hodd, ?_⟩
    apply toVec_injective
    funext j
    rw [toVec_oddSumWord, hfst j, hT, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro s _
    rcases zmod2_cases (f (v s)) with h | h <;> simp [h]
  obtain ⟨g, hg1, hg2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hz inferInstance
  have hS0 : ∀ s ∈ S, g (v s) = 0 := by
    intro s hs
    have : g (v s) ∈ U.map g := Submodule.mem_map_of_mem (Submodule.subset_span (by simp; exact ⟨s, hs, rfl⟩))
    rw [hg2] at this
    simpa using this
  let g1 : Module.Dual (ZMod 2) (Fin n → ZMod 2) := g.comp (LinearMap.inl (ZMod 2) _ (ZMod 2))
  let b : ZMod 2 := g (0, 1)
  let a : Fin n → ZMod 2 := fun j => g1 (fun k => if j = k then 1 else 0)
  let I : Finset (Fin n) := Finset.univ.filter fun j => a j = 1
  have hdec : ∀ (w : Fin n → ZMod 2) (t : ZMod 2), g (w, t) = ∑ j ∈ I, w j + t * b := by
    intro w t
    have h1 : (w, t) = (w, 0) + t • ((0 : Fin n → ZMod 2), (1 : ZMod 2)) := by simp
    rw [h1, map_add, map_smul]
    have h2 : g (w, 0) = g1 w := rfl
    rw [h2, LinearMap.pi_apply_eq_sum_univ g1 w]
    simp only [smul_eq_mul]
    congr 1
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    have h' : (g1 fun k => if j = k then (1 : ZMod 2) else 0) = a j := rfl
    rw [h']
    rcases zmod2_cases (a j) with h | h <;> simp [h]
  have hI : I.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have e1 := hS0 s0 hs0
    have e2 := hdec (toVec s0) 1
    have e3 := hdec (toVec y) 1
    simp only [v] at e1 hg1
    rw [e2, hne] at e1
    rw [e3, hne] at hg1
    simp at e1 hg1
    exact hg1 e1
  have key1 : ∀ s ∈ S, ∑ j ∈ I, toVec s j = (if decide (b = 0) then 0 else 1) := by
    intro s hs
    have e1 := hS0 s hs
    simp only [v] at e1
    rw [hdec] at e1
    revert e1
    generalize ∑ j ∈ I, toVec s j = σ
    generalize b = β
    revert σ β; decide
  have key2 : ¬ ∑ j ∈ I, toVec y j = (if decide (b = 0) then 0 else 1) := by
    have e1 := hdec (toVec y) 1
    simp only [v] at hg1
    rw [e1] at hg1
    revert hg1
    generalize ∑ j ∈ I, toVec y j = σ
    generalize b = β
    revert σ β; decide
  exact ⟨I, decide (b = 0), hI, fun s hs => (mem_parityLanguage_iff _ _ _).2 (key1 s hs),
    fun h => key2 ((mem_parityLanguage_iff _ _ _).1 h)⟩

/-- PA7. There are no parities of words of length 0. -/
theorem parityFamily_zero : parityFamily 0 = ∅ := by
  ext L
  simp only [parityFamily, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨I, c, hI, -⟩
  obtain ⟨j, -⟩ := hI
  exact j.elim0

end GenLimit.PolynomialTimeMistakeBounded.Proofs
