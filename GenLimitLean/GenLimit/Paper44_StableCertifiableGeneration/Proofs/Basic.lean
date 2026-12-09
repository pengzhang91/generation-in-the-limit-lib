import GenLimit.Paper44_StableCertifiableGeneration.Definitions
import GenLimit.Support.ListEnumerations

/-!
# Basic facts about supports, enumerations and generators

Shared infrastructure for the proofs of Paper 44: `supp` of lists, prefixes
of repetition-free enumerations, generators built from arbitrary maps, and
the elementary consequences of the success criteria.
-/

namespace GenLimit.StableCertifiableGeneration

universe u

variable {X : Type u}

/-! ## Supports of lists -/

@[simp] theorem mem_supp {σ : List X} {x : X} : x ∈ supp σ ↔ x ∈ σ := Iff.rfl

@[simp] theorem supp_nil : supp ([] : List X) = ∅ := by
  ext x; simp [supp]

theorem supp_append (σ τ : List X) : supp (σ ++ τ) = supp σ ∪ supp τ := by
  ext x; simp [supp]

theorem supp_cons (x : X) (σ : List X) : supp (x :: σ) = insert x (supp σ) := by
  ext y; simp [supp]

theorem supp_finite (σ : List X) : (supp σ).Finite :=
  σ.finite_toSet

theorem supp_take_subset (σ : List X) (k : ℕ) : supp (σ.take k) ⊆ supp σ :=
  fun _ hx => List.mem_of_mem_take hx

/-! ## Enumerations -/

theorem IsEnumeration.injective {e : ℕ → X} {K : Set X} (he : IsEnumeration e K) :
    Function.Injective e := he.1

theorem IsEnumeration.range_eq {e : ℕ → X} {K : Set X} (he : IsEnumeration e K) :
    Set.range e = K := he.2

theorem IsEnumeration.mem {e : ℕ → X} {K : Set X} (he : IsEnumeration e K) (n : ℕ) :
    e n ∈ K := he.2 ▸ ⟨n, rfl⟩

theorem IsEnumeration.supp_textPrefix_subset {e : ℕ → X} {K : Set X}
    (he : IsEnumeration e K) (n : ℕ) : supp (textPrefix e n) ⊆ K :=
  fun _ hx => Support.mem_textPrefix_of_presents he.2 hx

theorem IsEnumeration.textPrefix_nodup {e : ℕ → X} {K : Set X}
    (he : IsEnumeration e K) (n : ℕ) : (textPrefix e n).Nodup :=
  Support.textPrefix_nodup he.1 n

/-- An enumeration of an infinite language exists (countable domain). -/
theorem exists_enumeration [Countable X] {K : Set X} (hK : K.Infinite) :
    ∃ e : ℕ → X, IsEnumeration e K :=
  Support.exists_injectivePresentation hK

/-- A repetition-free list inside an infinite language is the prefix of an
enumeration of the language. -/
theorem exists_enumeration_extending [Countable X] {K : Set X} (hK : K.Infinite)
    {σ : List X} (hσ : σ.Nodup) (hσK : supp σ ⊆ K) :
    ∃ e : ℕ → X, IsEnumeration e K ∧ textPrefix e σ.length = σ :=
  Support.exists_injectivePresentation_extending hK hσ fun _ hx => hσK hx

/-- A later prefix of an enumeration is an earlier prefix followed by a
repetition-free list of target elements that were not yet observed. -/
theorem IsEnumeration.textPrefix_eq_append {e : ℕ → X} {K : Set X}
    (he : IsEnumeration e K) {n m : ℕ} (hnm : n ≤ m) :
    ∃ ρ : List X, textPrefix e m = textPrefix e n ++ ρ ∧ ρ.Nodup ∧
      supp ρ ⊆ K \ supp (textPrefix e n) := by
  refine ⟨(textPrefix e m).drop n, Support.textPrefix_eq_append_drop e hnm,
    Support.drop_textPrefix_nodup he.1 n m, fun x hx => ⟨?_, ?_⟩⟩
  · obtain ⟨s, -, -, rfl⟩ := Support.mem_drop_textPrefix hx
    exact he.mem s
  · exact Support.drop_textPrefix_disjoint he.1 hx

/-- Every finite subset of the target is eventually observed. -/
theorem IsEnumeration.eventually_subset {e : ℕ → X} {K : Set X}
    (he : IsEnumeration e K) (T : Finset X) (hT : (↑T : Set X) ⊆ K) :
    ∃ n₀, ∀ n, n₀ ≤ n → (↑T : Set X) ⊆ supp (textPrefix e n) := by
  obtain ⟨n₀, hn₀⟩ := Support.eventually_subset_textPrefix he.2 T hT
  exact ⟨n₀, fun n hn x hx => hn₀ n hn x hx⟩

/-- Every element of the target is eventually observed. -/
theorem IsEnumeration.eventually_mem {e : ℕ → X} {K : Set X}
    (he : IsEnumeration e K) {x : X} (hx : x ∈ K) :
    ∃ n₀, ∀ n, n₀ ≤ n → x ∈ supp (textPrefix e n) := by
  classical
  obtain ⟨n₀, hn₀⟩ := he.eventually_subset {x} (by simpa using hx)
  exact ⟨n₀, fun n hn => hn₀ n hn (by simp)⟩

/-! ## Generators -/

/-- The constant generator with an infinite output. -/
def Generator.const (S : Set X) (hS : S.Infinite) : Generator X :=
  ⟨fun _ => S, fun _ => hS⟩

@[simp] theorem Generator.const_apply (S : Set X) (hS : S.Infinite) (σ : List X) :
    Generator.const S hS σ = S := rfl

/-- A generator from an arbitrary map: finite values are replaced by the whole
domain. -/
noncomputable def Generator.ofFun [Infinite X] (f : List X → Set X) : Generator X where
  toFun σ := by
    classical
    exact if (f σ).Infinite then f σ else Set.univ
  infinite_toFun σ := by
    classical
    split_ifs with h
    · exact h
    · exact Set.infinite_univ

theorem Generator.ofFun_apply_of_infinite [Infinite X] {f : List X → Set X} {σ : List X}
    (h : (f σ).Infinite) : Generator.ofFun f σ = f σ := by
  classical
  change (if (f σ).Infinite then f σ else Set.univ) = f σ
  rw [if_pos h]

theorem Generator.ofFun_apply_of_finite [Infinite X] {f : List X → Set X} {σ : List X}
    (h : ¬ (f σ).Infinite) : Generator.ofFun f σ = Set.univ := by
  classical
  change (if (f σ).Infinite then f σ else Set.univ) = Set.univ
  rw [if_neg h]

/-! ## Elementary consequences of the success criteria -/

theorem IsStableGenerator.isLimitGenerator {G : Generator X} {H : Set (Set X)}
    (hG : IsStableGenerator G H) : IsLimitGenerator G H := by
  intro K hK e he
  obtain ⟨n₀, hn₀⟩ := hG K hK e he
  exact ⟨n₀, fun n hn => (hn₀ n hn).1 ▸ (hn₀ n hn).2⟩

theorem StablyGeneratable.limitGeneratable {H : Set (Set X)}
    (h : StablyGeneratable H) : LimitGeneratable H :=
  let ⟨G, hG⟩ := h
  ⟨G, hG.isLimitGenerator⟩

/-- A uniform generator at threshold `i` is correct on every repetition-free
list of length at least `i` inside an infinite target. -/
theorem IsUniformGeneratorAt.subset_of_nodup [Countable X] {G : Generator X}
    {H : Set (Set X)} {i : ℕ} (hG : IsUniformGeneratorAt G H i) {L : Set X}
    (hL : L ∈ H) (hLinf : L.Infinite) {σ : List X} (hσ : σ.Nodup)
    (hσL : supp σ ⊆ L) (hi : i ≤ σ.length) : G σ ⊆ L := by
  obtain ⟨e, he, hpre⟩ := exists_enumeration_extending hLinf hσ hσL
  have := hG L hL e he σ.length hi
  rwa [hpre] at this

theorem UniformlyGeneratableAt.mono {H : Set (Set X)} {i j : ℕ} (hij : i ≤ j)
    (h : UniformlyGeneratableAt H i) : UniformlyGeneratableAt H j := by
  obtain ⟨G, hG⟩ := h
  exact ⟨G, fun K hK e he n hn => hG K hK e he n (hij.trans hn)⟩

end GenLimit.StableCertifiableGeneration
