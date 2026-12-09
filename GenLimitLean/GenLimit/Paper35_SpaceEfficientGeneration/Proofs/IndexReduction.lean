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
  have hpre : ∀ k, k ≤ P.length →
      A.memoryAt (Support.prependStream P rest) k = (P.take k).foldl A.readString A.init := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [StreamingLearner.memoryAt, ih (by omega),
        Support.prependStream_apply_of_lt P rest (by omega : k < P.length), List.take_succ,
        List.foldl_append, List.getElem?_eq_getElem (by omega : k < P.length)]
      simp
  induction t with
  | zero => simpa using hpre P.length le_rfl
  | succ t ih =>
    rw [show P.length + (t + 1) = (P.length + t) + 1 by omega, StreamingLearner.memoryAt, ih,
      Support.prependStream_add]
    rfl

theorem hypLang_prependStream (A : StreamingLearner σ Mem) (P : List (List σ))
    (rest : ℕ → List σ) (t : ℕ) :
    A.hypLang (Support.prependStream P rest) (P.length + t) =
      (withInit A (P.foldl A.readString A.init)).hypLang rest t := by
  simp only [StreamingLearner.hypLang, StreamingLearner.hypothesisAt, memoryAt_prependStream]
  rfl

end Restart

section Streams

variable (κ : ℕ) [NeZero κ]

/-- I3. A surjective enumeration of the strings starting with `0`. -/
theorem exists_zeroEnum : ∃ z : ℕ → List (Fin κ), Set.range z = zeroStrings κ := by
  obtain ⟨f, hf⟩ := exists_surjective_nat (List (Fin κ))
  refine ⟨fun t => (0 : Fin κ) :: f t, ?_⟩
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨f t, rfl⟩
  · rintro ⟨u, rfl⟩
    obtain ⟨t, ht⟩ := hf u
    exact ⟨t, by simp [ht]⟩

/-- The enumeration of I3. -/
noncomputable def zeroEnum : ℕ → List (Fin κ) :=
  Classical.choose (exists_zeroEnum κ)

theorem range_zeroEnum : Set.range (zeroEnum κ) = zeroStrings κ :=
  Classical.choose_spec (exists_zeroEnum κ)

/-- Alice's strings: code strings outside every block `L_{map(j, x_j)}`. -/
def aliceSet (p ℓ n : ℕ) (x : Fin n → Fin κ) : Set (List (Fin κ)) :=
  codeStrings κ p ℓ \ ⋃ j : Fin n, blockLanguage κ p ℓ (indexMap κ j (x j))

/-- Bob's strings: code strings outside every block of coordinate `i`. -/
def bobSet (p ℓ n : ℕ) (i : Fin n) : Set (List (Fin κ)) :=
  codeStrings κ p ℓ \ ⋃ q : Fin κ, blockLanguage κ p ℓ (indexMap κ i q)

/-- A list enumerating a subset of the (finite) code strings. -/
noncomputable def codeList (p ℓ : ℕ) (S : Set (List (Fin κ))) : List (List (Fin κ)) :=
  ((codeStrings_finite κ p ℓ).subset (Set.inter_subset_left (s := codeStrings κ p ℓ) (t := S))).toFinset.toList

theorem mem_codeList {p ℓ : ℕ} {S : Set (List (Fin κ))} (hS : S ⊆ codeStrings κ p ℓ)
    (x : List (Fin κ)) : x ∈ codeList κ p ℓ S ↔ x ∈ S := by
  simp only [codeList, Finset.mem_toList, Set.Finite.mem_toFinset, Set.mem_inter_iff]
  exact ⟨fun h => h.2, fun h => ⟨hS h, h⟩⟩

/-- Bob's continuation: his strings, then the `0`-strings. -/
noncomputable def bobStream (p ℓ n : ℕ) (i : Fin n) : ℕ → List (Fin κ) :=
  Support.prependStream (codeList κ p ℓ (bobSet κ p ℓ n i)) (zeroEnum κ)

/-- The whole reduction stream for Alice's `x` and Bob's `i`. -/
noncomputable def reductionStream (p ℓ n : ℕ) (x : Fin n → Fin κ) (i : Fin n) :
    ℕ → List (Fin κ) :=
  Support.prependStream (codeList κ p ℓ (aliceSet κ p ℓ n x)) (bobStream κ p ℓ n i)

/-- I4. The reduction stream presents `Base(i, x_i)`. -/
theorem reductionStream_presents (_hκ : 1 < κ) {p ℓ n : ℕ} (hp : 1 ≤ p)
    (hnp : n ≤ κ ^ (p - 1)) (x : Fin n → Fin κ) (i : Fin n) :
    Generic.Presents (reductionStream κ p ℓ n x i) (baseLanguage κ p ℓ i (x i)) := by
  classical
  have hA : aliceSet κ p ℓ n x ⊆ codeStrings κ p ℓ := Set.diff_subset
  have hB : bobSet κ p ℓ n i ⊆ codeStrings κ p ℓ := Set.diff_subset
  have hdisj : ∀ (j : Fin n) (q : Fin κ) (j' : Fin n) (q' : Fin κ),
      (j, q) ≠ (j', q') → Disjoint (blockLanguage κ p ℓ (indexMap κ j q))
        (blockLanguage κ p ℓ (indexMap κ j' q')) := by
    intro j q j' q' hne
    refine blockLanguage_disjoint κ (indexMap_lt_pow κ hp hnp j.isLt q.isLt)
      (indexMap_lt_pow κ hp hnp j'.isLt q'.isLt) ?_
    intro h
    obtain ⟨h1, h2⟩ := indexMap_inj κ q.isLt q'.isLt h
    exact hne (Prod.ext (Fin.ext h1) (Fin.ext h2))
  unfold Generic.Presents reductionStream bobStream
  rw [Support.range_prependStream, Support.range_prependStream, range_zeroEnum]
  ext y
  simp only [Set.mem_union, Finset.mem_coe, List.mem_toFinset, mem_codeList κ hA,
    mem_codeList κ hB, baseLanguage, Set.mem_diff]
  simp only [aliceSet, bobSet, Set.mem_diff, Set.mem_iUnion, not_exists]
  constructor
  · rintro (⟨hc, hnot⟩ | ⟨hc, hnot⟩ | hz)
    · exact Or.inr ⟨hc, hnot i⟩
    · exact Or.inr ⟨hc, hnot (x i)⟩
    · exact Or.inl hz
  · rintro (hz | ⟨hc, hnot⟩)
    · exact Or.inr (Or.inr hz)
    · by_cases hall : ∀ j : Fin n, y ∉ blockLanguage κ p ℓ (indexMap κ j (x j))
      · exact Or.inl ⟨hc, hall⟩
      · push_neg at hall
        obtain ⟨j, hj⟩ := hall
        refine Or.inr (Or.inl ⟨hc, fun q hq => ?_⟩)
        have hji : j ≠ i := by
          rintro rfl
          exact hnot hj
        exact Set.disjoint_left.mp (hdisj j (x j) i q (fun h => hji (Prod.ext_iff.mp h).1)) hj hq

end Streams

section Core

/-- `C_{s,k} ⊆ C_{s',k}` for `s ≤ s'` (a copy of `Results.dfaClass_mono`, which
is downstream of this file). -/
theorem dfaClass_mono_aux {σ : Type u} {s s' : ℕ} (h : s ≤ s') : dfaClass σ s ⊆ dfaClass σ s' := by
  rintro L ⟨n, hn, M, hM⟩
  exact ⟨n, hn.trans h, M, hM⟩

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
  classical
  let aliceL : (Fin n → Fin κ) → List (List (Fin κ)) := fun x =>
    codeList κ p ℓ (aliceSet κ p ℓ n x)
  let P : IndexProtocol n κ Mem :=
    { alice := fun x => (aliceL x).foldl A.readString A.init
      bob := fun i m =>
        if h : ∃ q, ∃ T, ∀ t, T ≤ t → G i q ((withInit A m).hypLang (bobStream κ p ℓ n i) t)
        then Classical.choose h else 0 }
  have hcorr : P.Correct := by
    intro x i
    obtain ⟨T, hT⟩ := hconv x i
    have hx : ∀ t, T ≤ t →
        G i (x i) ((withInit A (P.alice x)).hypLang (bobStream κ p ℓ n i) t) := by
      intro t ht
      have h1 := hT ((aliceL x).length + t) (by omega)
      unfold reductionStream at h1
      rwa [hypLang_prependStream] at h1
    have hex : ∃ q, ∃ T, ∀ t, T ≤ t →
        G i q ((withInit A (P.alice x)).hypLang (bobStream κ p ℓ n i) t) := ⟨x i, T, hx⟩
    show (if h : _ then _ else _) = x i
    rw [dif_pos hex]
    obtain ⟨T', hT'⟩ := Classical.choose_spec hex
    exact huniq i _ _ _ (hT' (max T T') (le_max_right _ _)) (hx (max T T') (le_max_left _ _))
  exact index_card_le P hcorr

/-- I6. Lemma 12 over `Fin κ`, with a memory-state count. -/
theorem lemma_12_fin (hκ : 2 ≤ κ) {n p ℓ s : ℕ} (hp : 1 ≤ p) (hnp : n ≤ κ ^ (p - 1))
    (hs : 2 * p + ℓ + 5 ≤ s) {Mem : Type v} [Fintype Mem] (A : StreamingLearner (Fin κ) Mem)
    (hcard : Fintype.card Mem < κ ^ n) {Δ : ℕ}
    (hgen : A.GeneratesWithGap (dfaClass (Fin κ) s) Δ) : κ ^ ℓ ≤ Δ := by
  by_contra hΔ
  push_neg at hΔ
  have hκ1 : 1 < κ := by omega
  let G : Fin n → Fin κ → Set (List (Fin κ)) → Prop := fun i q H =>
    H ∩ blockLanguage κ p ℓ (indexMap κ i q) = ∅ ∧
      ∀ q' : Fin κ, q' ≠ q → (H ∩ blockLanguage κ p ℓ (indexMap κ i q')).Nonempty
  have huniq : ∀ i q q' H, G i q H → G i q' H → q = q' := by
    intro i q q' H h1 h2
    by_contra hne
    obtain ⟨y, hy⟩ := h1.2 q' (Ne.symm hne)
    rw [h2.1] at hy
    exact hy
  have hconv : ∀ x i, ∃ T, ∀ t, T ≤ t → G i (x i) (A.hypLang (reductionStream κ p ℓ n x i) t) := by
    intro x i
    have hK : baseLanguage κ p ℓ i (x i) ∈ dfaClass (Fin κ) s :=
      dfaClass_mono_aux (by omega) (baseLanguage_mem_dfaClass κ hκ1 p ℓ i (x i))
    obtain ⟨T, hT⟩ := hgen _ hK _ (reductionStream_presents κ hκ1 hp hnp x i)
    refine ⟨T, fun t ht => ?_⟩
    obtain ⟨hsub, hgap⟩ := hT t ht
    set H := A.hypLang (reductionStream κ p ℓ n x i) t with hHdef
    refine ⟨?_, ?_⟩
    · ext y
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hyH hyb
      rcases hsub hyH with hz | ⟨_, hnb⟩
      · exact Set.disjoint_left.mp (zeroStrings_disjoint_codeStrings κ hκ1 p ℓ) hz
          (blockLanguage_subset_codeStrings κ p ℓ _ hyb)
      · exact hnb hyb
    · intro q' hq'
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hsubset : blockLanguage κ p ℓ (indexMap κ i q') ⊆ baseLanguage κ p ℓ i (x i) \ H := by
        intro y hy
        refine ⟨Or.inr ⟨blockLanguage_subset_codeStrings κ p ℓ _ hy, ?_⟩, ?_⟩
        · intro hy'
          refine Set.disjoint_left.mp (blockLanguage_disjoint κ
            (indexMap_lt_pow κ hp hnp i.isLt q'.isLt) (indexMap_lt_pow κ hp hnp i.isLt (x i).isLt)
            ?_) hy hy'
          intro h
          exact hq' (Fin.ext (indexMap_inj κ q'.isLt (x i).isLt h).2)
        · intro hyH
          have hmem : y ∈ H ∩ blockLanguage κ p ℓ (indexMap κ i q') := ⟨hyH, hy⟩
          rw [hempty] at hmem
          exact hmem
      have h1 := (Set.encard_le_encard hsubset).trans hgap
      rw [blockLanguage_encard] at h1
      have h2 : κ ^ ℓ ≤ Δ := by exact_mod_cast h1
      omega
  have := index_lower_bound_of_decoder A G huniq hconv
  omega

/-- I7. Appendix D over `Fin κ`. -/
theorem lemma_12_symmDiff_fin (hκ : 2 ≤ κ) {n p ℓ s : ℕ} (hp : 1 ≤ p)
    (hnp : n ≤ κ ^ (p - 1)) (hs : 2 * p + ℓ + 5 ≤ s) {Mem : Type v} [Fintype Mem]
    (A : StreamingLearner (Fin κ) Mem) (hcard : Fintype.card Mem < κ ^ n) {Δ : ℕ}
    (hgen : A.GeneratesWithSymmDiff (dfaClass (Fin κ) s) Δ) : κ ^ ℓ ≤ Δ := by
  by_contra hΔ
  push_neg at hΔ
  have hκ1 : 1 < κ := by omega
  let G : Fin n → Fin κ → Set (List (Fin κ)) → Prop := fun i q H =>
    (H ∆ baseLanguage κ p ℓ i q).encard < ((κ ^ ℓ : ℕ) : ℕ∞)
  have hadd : ∀ a b : ℕ∞, a < ((κ ^ ℓ : ℕ) : ℕ∞) → b < ((κ ^ ℓ : ℕ) : ℕ∞) →
      a + b < ((2 * κ ^ ℓ : ℕ) : ℕ∞) := by
    intro a b ha hb
    lift a to ℕ using (ne_top_of_lt ha)
    lift b to ℕ using (ne_top_of_lt hb)
    have ha' : a < κ ^ ℓ := by exact_mod_cast ha
    have hb' : b < κ ^ ℓ := by exact_mod_cast hb
    exact_mod_cast (by omega : a + b < 2 * κ ^ ℓ)
  have huniq : ∀ i q q' H, G i q H → G i q' H → q = q' := by
    intro i q q' H h1 h2
    by_contra hne
    have htri : baseLanguage κ p ℓ i q ∆ baseLanguage κ p ℓ i q' ⊆
        (H ∆ baseLanguage κ p ℓ i q) ∪ (H ∆ baseLanguage κ p ℓ i q') := by
      intro y hy
      have := symmDiff_triangle (baseLanguage κ p ℓ i q) H (baseLanguage κ p ℓ i q') hy
      rcases this with h | h
      · exact Or.inl (by rwa [symmDiff_comm] at h)
      · exact Or.inr h
    have hle := (Set.encard_le_encard htri).trans (Set.encard_union_le _ _)
    rw [baseLanguage_symmDiff_encard κ hκ1 hp hnp i.isLt q.isLt q'.isLt
      (fun h => hne (Fin.ext h))] at hle
    exact absurd (lt_of_le_of_lt hle (hadd _ _ h1 h2)) (lt_irrefl _)
  have hconv : ∀ x i, ∃ T, ∀ t, T ≤ t → G i (x i) (A.hypLang (reductionStream κ p ℓ n x i) t) := by
    intro x i
    have hK : baseLanguage κ p ℓ i (x i) ∈ dfaClass (Fin κ) s :=
      dfaClass_mono_aux (by omega) (baseLanguage_mem_dfaClass κ hκ1 p ℓ i (x i))
    obtain ⟨T, hT⟩ := hgen _ hK _ (reductionStream_presents κ hκ1 hp hnp x i)
    refine ⟨T, fun t ht => lt_of_le_of_lt (hT t ht) ?_⟩
    exact_mod_cast hΔ
  have := index_lower_bound_of_decoder A G huniq hconv
  omega

end Core

section AnyAlphabet

/-- I8. Lemma 12 (integer form) over any alphabet of size `k ≥ 2`. -/
theorem lemma_12 (σ : Type u) [Fintype σ] [DecidableEq σ] (hk : 2 ≤ Fintype.card σ)
    {n p ℓ s m : ℕ} (hp : 1 ≤ p) (hnp : n ≤ Fintype.card σ ^ (p - 1))
    (hs : 2 * p + ℓ + 5 ≤ s) (hm : 2 ^ m < Fintype.card σ ^ n)
    {Mem : Type v} [Fintype Mem] (A : StreamingLearner σ Mem) (hA : A.UsesAtMostBits m)
    {Δ : ℕ} (hgen : A.GeneratesWithGap (dfaClass σ s) Δ) :
    Fintype.card σ ^ ℓ ≤ Δ := by
  classical
  haveI : NeZero (Fintype.card σ) := ⟨by omega⟩
  let e : Fin (Fintype.card σ) ≃ σ := (Fintype.equivFin σ).symm
  have hcard : Fintype.card Mem < Fintype.card σ ^ n := lt_of_le_of_lt hA hm
  exact lemma_12_fin hk hp hnp hs (learnerComap e A) hcard (generatesWithGap_comap e A hgen)

/-- I9. Appendix D over any alphabet of size `k ≥ 2`. -/
theorem lemma_12_symmDiff (σ : Type u) [Fintype σ] [DecidableEq σ]
    (hk : 2 ≤ Fintype.card σ) {n p ℓ s m : ℕ} (hp : 1 ≤ p)
    (hnp : n ≤ Fintype.card σ ^ (p - 1)) (hs : 2 * p + ℓ + 5 ≤ s)
    (hm : 2 ^ m < Fintype.card σ ^ n) {Mem : Type v} [Fintype Mem]
    (A : StreamingLearner σ Mem) (hA : A.UsesAtMostBits m) {Δ : ℕ}
    (hgen : A.GeneratesWithSymmDiff (dfaClass σ s) Δ) :
    Fintype.card σ ^ ℓ ≤ Δ := by
  classical
  haveI : NeZero (Fintype.card σ) := ⟨by omega⟩
  let e : Fin (Fintype.card σ) ≃ σ := (Fintype.equivFin σ).symm
  have hcard : Fintype.card Mem < Fintype.card σ ^ n := lt_of_le_of_lt hA hm
  exact lemma_12_symmDiff_fin hk hp hnp hs (learnerComap e A) hcard
    (generatesWithSymmDiff_comap e A hgen)

end AnyAlphabet

end GenLimit.SpaceEfficientGeneration.Proofs
