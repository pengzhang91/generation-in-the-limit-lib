import GenLimit.Paper44_StableCertifiableGeneration.Proofs.Identification
import GenLimit.Paper44_StableCertifiableGeneration.Examples
import GenLimit.Paper04_ExploringFacetsOfLanguageGeneration.BreadthClaim52
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The separating collections of Theorem 3.6 and Figure 1

* `dyadicClass` (certifiable, not uniform);
* `coSingletonClass` (stable and identifiable, not certifiable);
* `CharikarPabbaraju.coSingletonNatClass` (generatable in the limit with the
  generator `{x : x > max σ}`, not stable; this also gives `GTD ≤ 1`);
* `evenCoreClass`, an elementary collection that is `0`-uniformly
  generatable but not identifiable (used for Theorem 4.7 instead of the
  pattern languages, whose non-identifiability is external).
-/

namespace GenLimit.StableCertifiableGeneration

open Examples

/-! ## The dyadic collection -/

theorem dyadicClass_countable : dyadicClass.Countable := by
  refine (Set.countable_range (fun i : ℕ => dyadicLanguage i)).mono ?_
  rintro L ⟨i, -, rfl⟩
  exact ⟨i, rfl⟩

theorem mem_dyadicOddPart {i m : ℕ} :
    m ∈ dyadicOddPart i ↔ ∃ k : ℕ, 1 ≤ k ∧ m = 2 ^ i * (2 * k - 1) - 1 := Iff.rfl

theorem dyadic_pow_mul_ne {i j k k' : ℕ} (hij : i < j) (hk : 1 ≤ k) (hk' : 1 ≤ k') :
    2 ^ i * (2 * k - 1) ≠ 2 ^ j * (2 * k' - 1) := by
  intro h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
  have h2 : 2 ^ i * (2 * k - 1) = 2 ^ i * (2 ^ (d + 1) * (2 * k' - 1)) := by
    rw [h]; ring
  have h3 := Nat.eq_of_mul_eq_mul_left (by positivity) h2
  have h4 : 2 * k - 1 = 2 * (2 ^ d * (2 * k' - 1)) := by rw [h3]; ring
  omega

theorem dyadic_pow_mul_inj {i j k k' : ℕ} (hk : 1 ≤ k) (hk' : 1 ≤ k')
    (h : 2 ^ i * (2 * k - 1) = 2 ^ j * (2 * k' - 1)) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd h (dyadic_pow_mul_ne hij hk hk')
  · exact hij
  · exact absurd h.symm (dyadic_pow_mul_ne hij hk' hk)

theorem dyadicOddPart_infinite {i : ℕ} (hi : 1 ≤ i) : (dyadicOddPart i).Infinite := by
  have hP : 0 < 2 ^ i := by positivity
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 2 ^ i * (2 * k + 1) - 1)
    ?_ ?_
  · intro a b hab
    simp only at hab
    have ha : 0 < 2 ^ i * (2 * a + 1) := Nat.mul_pos hP (by omega)
    have hb : 0 < 2 ^ i * (2 * b + 1) := Nat.mul_pos hP (by omega)
    have := Nat.eq_of_mul_eq_mul_left hP (show 2 ^ i * (2 * a + 1) = 2 ^ i * (2 * b + 1) by omega)
    omega
  · intro k
    refine ⟨k + 1, by omega, ?_⟩
    have : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [this]

theorem dyadicLanguage_infinite {i : ℕ} (hi : 1 ≤ i) : (dyadicLanguage i).Infinite :=
  (dyadicOddPart_infinite hi).mono Set.subset_union_right

theorem dyadicClass_uus : Generic.UUS dyadicClass := by
  rintro L ⟨i, hi, rfl⟩
  exact dyadicLanguage_infinite hi

/-- The odd elements `2^i (2k - 1) - 1` of `L_i` determine `i`. -/
theorem dyadicOddPart_disjoint {i j : ℕ} (hij : i ≠ j) (hi : 1 ≤ i) (hj : 1 ≤ j) :
    Disjoint (dyadicOddPart i) (dyadicOddPart j) := by
  rw [Set.disjoint_left]
  rintro m ⟨k, hk, hm⟩ ⟨k', hk', hm'⟩
  apply hij
  have h1 : 0 < 2 ^ i * (2 * k - 1) := Nat.mul_pos (by positivity) (by omega)
  have h2 : 0 < 2 ^ j * (2 * k' - 1) := Nat.mul_pos (by positivity) (by omega)
  exact dyadic_pow_mul_inj hk hk' (by omega)

theorem dyadicClass_hasCertifyingWitnesses : HasCertifyingWitnesses dyadicClass := by
  rintro K ⟨i, hi, rfl⟩
  have hP : 0 < 2 ^ i := by positivity
  have hmem : 2 ^ i - 1 ∈ dyadicOddPart i := ⟨1, le_refl _, by simp⟩
  refine ⟨{2 ^ i - 1}, ?_, ?_⟩
  · intro x hx
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx
    subst hx
    exact Or.inr hmem
  · refine (dyadicLanguage_infinite hi).mono ?_
    intro x hx L hL
    obtain ⟨⟨j, hj, rfl⟩, hTL⟩ := hL
    have hTL' : 2 ^ i - 1 ∈ dyadicLanguage j := hTL (by simp)
    have hev : 2 ^ i = 2 * 2 ^ (i - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hij : i = j := by
      rcases hTL' with ⟨t, ht1, ht2, ht3⟩ | ⟨k, hk, hk'⟩
      · omega
      · have h1 : 0 < 2 ^ j * (2 * k - 1) := Nat.mul_pos (by positivity) (by omega)
        refine dyadic_pow_mul_inj (k := 1) (k' := k) le_rfl hk ?_
        simpa using (by omega : 2 ^ i = 2 ^ j * (2 * k - 1))
    subst hij
    exact hx

theorem dyadicClass_not_uniform : ¬ UniformlyGeneratable dyadicClass := by
  rintro ⟨m, G, hG⟩
  set M := max m 1 with hM
  have hM1 : 1 ≤ M := le_max_right _ _
  have hmM : m ≤ M := le_max_left _ _
  let σ : List ℕ := (List.range M).map (fun t => 2 * (t + 1))
  have hσnd : σ.Nodup := by
    refine (List.nodup_range).map ?_
    intro a b h
    simp only at h
    omega
  have hσlen : σ.length = M := by simp [σ]
  have hσsub : ∀ j, M ≤ j → supp σ ⊆ dyadicLanguage j := by
    intro j hj x hx
    simp only [mem_supp, σ, List.mem_map, List.mem_range] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    exact Or.inl ⟨t + 1, by omega, by omega, rfl⟩
  have h1 := hG.subset_of_nodup (L := dyadicLanguage M) ⟨M, hM1, rfl⟩
    (dyadicLanguage_infinite hM1) hσnd (hσsub M le_rfl) (by omega)
  have h2 := hG.subset_of_nodup (L := dyadicLanguage (M + 1)) ⟨M + 1, by omega, rfl⟩
    (dyadicLanguage_infinite (by omega)) hσnd (hσsub (M + 1) (by omega)) (by omega)
  apply (G.infinite_toFun σ)
  refine (Set.finite_Iic (2 * M + 2)).subset ?_
  intro x hx
  have a := h1 hx
  have b := h2 hx
  rcases a with ⟨j, hj1, hj2, rfl⟩ | ha
  · simp only [Set.mem_Iic]; omega
  · rcases b with ⟨j, hj1, hj2, rfl⟩ | hb
    · simp only [Set.mem_Iic]; omega
    · exact absurd (dyadicOddPart_disjoint (by omega) hM1 (by omega)) (Set.not_disjoint_iff.2 ⟨x, ha, hb⟩)

/-! ## The co-singleton collection `{ℕ ∖ {i}}` -/

theorem coSingletonClass_countable : coSingletonClass.Countable := by
  refine (Set.countable_range (fun i : ℕ => (Set.univ \ {i} : Set ℕ))).mono ?_
  rintro L ⟨i, rfl⟩
  exact ⟨i, rfl⟩

theorem coSingletonClass_uus : Generic.UUS coSingletonClass := by
  rintro L ⟨i, rfl⟩
  exact Set.infinite_univ.diff (Set.finite_singleton i)

theorem leastMissing_exists (σ : List ℕ) : ∃ j : ℕ, j ∉ supp σ := by
  obtain ⟨j, hj⟩ := (supp_finite σ).infinite_compl.nonempty
  exact ⟨j, hj⟩

/-- The least natural number not occurring in `σ`. -/
noncomputable def leastMissing (σ : List ℕ) : ℕ :=
  haveI := Classical.propDecidable
  Nat.find (leastMissing_exists σ)

theorem leastMissing_eq {σ : List ℕ} {i : ℕ} (h1 : ∀ j, j < i → j ∈ supp σ)
    (h2 : i ∉ supp σ) : leastMissing σ = i := by
  classical
  have hle : leastMissing σ ≤ i := by
    unfold leastMissing
    convert Nat.find_min' (leastMissing_exists σ) h2
  rcases hle.lt_or_eq with hlt | heq
  · have hs : leastMissing σ ∉ supp σ := by
      unfold leastMissing
      convert Nat.find_spec (leastMissing_exists σ)
    exact absurd (h1 _ hlt) hs
  · exact heq

theorem coSingleton_leastMissing {e : ℕ → ℕ} {i : ℕ}
    (he : IsEnumeration e (Set.univ \ {i})) :
    ∃ n₀, ∀ n, n₀ ≤ n → leastMissing (textPrefix e n) = i := by
  obtain ⟨n₀, hn₀⟩ := he.eventually_subset (Finset.range i) (by
    intro x hx
    simp only [Finset.coe_range, Set.mem_Iio] at hx
    exact ⟨trivial, by simp only [Set.mem_singleton_iff]; omega⟩)
  refine ⟨n₀, fun n hn => leastMissing_eq (fun j hj => hn₀ n hn (by simpa using hj)) ?_⟩
  intro h
  have := he.supp_textPrefix_subset n h
  simp at this

theorem coSingletonClass_stable : StablyGeneratable coSingletonClass := by
  have hinf : ∀ σ : List ℕ, (Set.univ \ {leastMissing σ} : Set ℕ).Infinite :=
    fun σ => Set.infinite_univ.diff (Set.finite_singleton _)
  refine ⟨⟨fun σ => Set.univ \ {leastMissing σ}, hinf⟩, ?_⟩
  rintro K ⟨i, rfl⟩ e he
  obtain ⟨n₀, hn₀⟩ := coSingleton_leastMissing he
  refine ⟨n₀, fun n hn => ?_⟩
  simp only [hn₀ n hn, hn₀ n₀ le_rfl]
  exact ⟨trivial, subset_rfl⟩

theorem coSingletonClass_identifiable : IdentifiableInLimit coSingletonClass := by
  refine ⟨fun σ => Set.univ \ {leastMissing σ}, ?_⟩
  rintro K ⟨i, rfl⟩ e he
  obtain ⟨n₀, hn₀⟩ := coSingleton_leastMissing he
  exact ⟨n₀, fun n hn => by simp only [hn₀ n hn]⟩

theorem coSingletonClass_not_hasCertifyingWitnesses :
    ¬ HasCertifyingWitnesses coSingletonClass := by
  intro h
  obtain ⟨T, -, hT⟩ := h (Set.univ \ {0}) ⟨0, rfl⟩
  apply hT
  refine T.finite_toSet.subset ?_
  intro x hx
  by_contra hxT
  have hL : (Set.univ \ {x} : Set ℕ) ∈ coSingletonClass := ⟨x, rfl⟩
  have := hx _ ⟨hL, by
    intro y hy
    refine ⟨trivial, ?_⟩
    simp only [Set.mem_singleton_iff]
    rintro rfl
    exact hxT hy⟩
  simp at this

/-! ## The co-singleton collection with `ℕ` -/

theorem coSingletonNatClass_countable : CharikarPabbaraju.coSingletonNatClass.Countable := by
  rw [← CharikarPabbaraju.range_coSingletonNatFamily]
  exact Set.countable_range _

theorem coSingletonNatClass_uus : Generic.UUS CharikarPabbaraju.coSingletonNatClass := by
  rw [← CharikarPabbaraju.range_coSingletonNatFamily]
  rintro L ⟨i, rfl⟩
  exact CharikarPabbaraju.coSingletonNatFamily_infinite i

/-- The generator `σ ↦ {x : ∀ y ∈ σ, y < x}`. -/
def aboveMaxGenerator : Generator ℕ where
  toFun σ := {x | ∀ y ∈ σ, y < x}
  infinite_toFun σ := by
    obtain ⟨B, hB⟩ := (supp_finite σ).bddAbove
    refine Set.infinite_of_forall_exists_gt fun a => ⟨max a B + 1, ?_, by omega⟩
    intro y hy
    have := hB hy
    omega

/-- Every target has a generation teaching set of size at most one for
`aboveMaxGenerator` (`∅` for `ℕ`, `{i + 1}` for `ℕ ∖ {i}`). -/
theorem coSingletonNatClass_gtdWith_le_one :
    GTDWith CharikarPabbaraju.coSingletonNatClass aboveMaxGenerator ≤ 1 := by
  have := (GTDWith_le_iff CharikarPabbaraju.coSingletonNatClass aboveMaxGenerator 1)
  simp only [Nat.cast_one] at this
  rw [this]
  rintro K (rfl | ⟨i, rfl⟩)
  · refine ⟨∅, ⟨by simp, fun σ _ _ => Set.subset_univ _⟩, by simp⟩
  · refine ⟨{i + 1}, ⟨?_, ?_⟩, by simp⟩
    · intro x hx
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨trivial, by simp⟩
    · intro σ _ hσ x hx
      have hmem : i + 1 ∈ supp σ := hσ (by simp)
      have := hx (i + 1) hmem
      exact ⟨trivial, by simp only [Set.mem_singleton_iff]; omega⟩

theorem coSingletonNatClass_limit : LimitGeneratable CharikarPabbaraju.coSingletonNatClass := by
  refine ⟨aboveMaxGenerator, isLimitGenerator_of_teachingSets ?_⟩
  have := (GTDWith_le_iff CharikarPabbaraju.coSingletonNatClass aboveMaxGenerator 1)
  simp only [Nat.cast_one] at this
  intro K hK
  obtain ⟨T, hT, -⟩ := (this.1 coSingletonNatClass_gtdWith_le_one) K hK
  exact ⟨T, hT⟩

/-- `{ℕ} ∪ {ℕ ∖ {i}}` is not stably generatable: the witness of `ℕ` from
Theorem 3.4 would be shared by every `ℕ ∖ {i}` with `i` outside it. -/
theorem coSingletonNatClass_not_stable :
    ¬ StablyGeneratable CharikarPabbaraju.coSingletonNatClass := by
  rintro ⟨G, hG⟩
  obtain ⟨T, ⟨-, h2, h3⟩, -⟩ := exists_assignment_of_stable coSingletonNatClass_uus hG
  have huniv : (Set.univ : Set ℕ) ∈ CharikarPabbaraju.coSingletonNatClass := Or.inl rfl
  apply h2 _ huniv
  refine (T Set.univ).finite_toSet.subset ?_
  intro x hx
  by_contra hxT
  have hL : (Set.univ \ {x} : Set ℕ) ∈ CharikarPabbaraju.coSingletonNatClass := Or.inr ⟨x, rfl⟩
  have hsub : (↑(T Set.univ) : Set ℕ) ⊆ Set.univ \ {x} := by
    intro y hy
    refine ⟨trivial, ?_⟩
    simp only [Set.mem_singleton_iff]
    rintro rfl
    exact hxT hy
  have heq := h3 _ huniv _ hL hsub (Set.subset_univ _)
  have := hx _ ⟨hL, heq.symm⟩
  simp at this

/-! ## A uniformly generatable, non-identifiable collection -/

/-- `{ℕ} ∪ {evens ∪ F : F a finite set of odd numbers}`. -/
def evenCoreClass : Set (Set ℕ) :=
  {L | L = Set.univ ∨ ∃ F : Finset ℕ, (∀ x ∈ F, Odd x) ∧ L = {m | Even m} ∪ ↑F}

theorem evenCoreClass_countable : evenCoreClass.Countable := by
  refine ((Set.countable_singleton (Set.univ : Set ℕ)).union
    (Set.countable_range (fun F : Finset ℕ => ({m | Even m} ∪ ↑F : Set ℕ)))).mono ?_
  rintro L (rfl | ⟨F, -, rfl⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨F, rfl⟩

theorem evens_infinite : ({m | Even m} : Set ℕ).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => 2 * n) ?_ ?_
  · intro a b h; simp only at h; omega
  · intro n; exact ⟨n, by simp [two_mul]⟩

theorem evens_subset_of_mem {L : Set ℕ} (hL : L ∈ evenCoreClass) : {m | Even m} ⊆ L := by
  rcases hL with rfl | ⟨F, -, rfl⟩
  · exact Set.subset_univ _
  · exact Set.subset_union_left

theorem evenCoreClass_uus : Generic.UUS evenCoreClass :=
  fun _ hL => evens_infinite.mono (evens_subset_of_mem hL)

theorem evenCoreClass_uniformAt_zero : UniformlyGeneratableAt evenCoreClass 0 :=
  ⟨Generator.const {m | Even m} evens_infinite, fun K hK _ _ _ _ => evens_subset_of_mem hK⟩

/-- `ℕ` has no finite tell-tale in `evenCoreClass`. -/
theorem evenCoreClass_no_tellTale (T : Finset ℕ) :
    ¬ Generic.IsFiniteTellTale evenCoreClass Set.univ T := by
  classical
  rintro ⟨-, h⟩
  have hK : ({m | Even m} ∪ ↑(T.filter Odd) : Set ℕ) ∈ evenCoreClass :=
    Or.inr ⟨T.filter Odd, fun x hx => (Finset.mem_filter.1 hx).2, rfl⟩
  have hTK : (↑T : Set ℕ) ⊆ {m | Even m} ∪ ↑(T.filter Odd) := by
    intro x hx
    rcases Nat.even_or_odd x with he | ho
    · exact Or.inl he
    · exact Or.inr (by simp [Finset.mem_coe.1 hx, ho])
  have := h _ hK hTK (Set.subset_univ _)
  have hn : 2 * T.sup id + 1 ∈ ({m | Even m} ∪ ↑(T.filter Odd) : Set ℕ) := by
    rw [this]; trivial
  rcases hn with hn | hn
  · exact (Nat.not_even_iff_odd.2 ⟨T.sup id, rfl⟩) hn
  · have hmem := (Finset.mem_filter.1 hn).1
    have h5 : id (2 * T.sup id + 1) ≤ T.sup id := Finset.le_sup (f := id) hmem
    simp only [id] at h5
    omega

theorem evenCoreClass_not_identifiable : ¬ IdentifiableInLimit evenCoreClass := by
  intro h
  obtain ⟨T, hT⟩ := tellTaleAssignment_of_identifiable evenCoreClass_uus h
  exact evenCoreClass_no_tellTale (T Set.univ) (hT Set.univ (Or.inl rfl))

end GenLimit.StableCertifiableGeneration
