import GenLimit.Paper38_HallucinationRates.Rates
import GenLimit.Support.Renaming
import Mathlib.Logic.Denumerable

/-! # Hallucination rates are invariant under renaming the universe

The generator, stream, and language transformations are the shared library
ones. Only the new freshness contract and time-rate predicates need bridges.
-/

namespace GenLimit.HallucinationRates

open GenLimit.Generic GenLimit.Support

def renameFreshGenerator (e : α ≃ β) (G : FreshGenerator α) : FreshGenerator β where
  run := renameGenerator e G.run
  fresh := by
    intro t xs hs
    obtain ⟨i, hi⟩ := Generic.mem_sequenceSample_iff.mp hs
    apply G.fresh t (fun j => e.symm (xs j))
    apply Generic.mem_sequenceSample_iff.mpr
    exact ⟨i, by simpa [renameGenerator] using congrArg e.symm hi⟩

theorem enumeration_rename (e : α ≃ β) {x : Stream α} {K : Set α}
    (hx : Enumeration x K) : Enumeration (renameStream e x) (renameLanguage e K) :=
  ⟨renameStream_injective e hx.1, presents_renameStream e hx.2⟩

@[simp] theorem prediction_rename (e : α ≃ β) (G : FreshGenerator α) (x : Stream α) (n : ℕ) :
    prediction (renameFreshGenerator e G) (renameStream e x) n = e (prediction G x n) :=
  output_rename e G.run x (n + 1)

@[simp] theorem hallucinationRate_rename (e : α ≃ β) (G : FreshGenerator α)
    (K : Set α) (x : Stream α) :
    hallucinationRate (renameFreshGenerator e G) (renameLanguage e K) (renameStream e x) =
      hallucinationRate G K x := by
  have hwrong : wrongTimes (renameFreshGenerator e G) (renameLanguage e K) (renameStream e x) =
      wrongTimes G K x := by
    ext n
    simp [wrongTimes, correctTimes]
  simp only [hallucinationRate, hwrong]

theorem rateGeneratable_rename (e : α ≃ β) {C : LanguageClass α} {r : ℝ}
    (hC : RateGeneratable C r) : RateGeneratable (renameLanguageClass e C) r := by
  obtain ⟨G, hG⟩ := hC
  refine ⟨renameFreshGenerator e G, ?_⟩
  rintro K ⟨L, hL, rfl⟩ x hx
  have hx' : Enumeration (renameStream e.symm x) L := by
    simpa using enumeration_rename e.symm hx
  have h := hG L hL (renameStream e.symm x) hx'
  simpa only [← hallucinationRate_rename e G L (renameStream e.symm x),
    renameStream_apply_symm] using h

theorem rateGeneratable_rename_iff (e : α ≃ β) (C : LanguageClass α) (r : ℝ) :
    RateGeneratable (renameLanguageClass e C) r ↔ RateGeneratable C r := by
  constructor
  · intro h
    simpa using rateGeneratable_rename e.symm h
  · exact rateGeneratable_rename e

theorem finiteErrorGeneratable_rename (e : α ≃ β) {C : LanguageClass α}
    (hC : FiniteErrorGeneratable C) : FiniteErrorGeneratable (renameLanguageClass e C) := by
  obtain ⟨G, hG⟩ := hC
  refine ⟨renameFreshGenerator e G, ?_⟩
  rintro K ⟨L, hL, rfl⟩ x hx
  have hx' : Enumeration (renameStream e.symm x) L := by
    simpa using enumeration_rename e.symm hx
  have h := hG L hL (renameStream e.symm x) hx'
  simpa only [← mem_renameLanguage_iff e L,
    ← prediction_rename e G (renameStream e.symm x), renameStream_apply_symm] using h

theorem finiteErrorGeneratable_rename_iff (e : α ≃ β) (C : LanguageClass α) :
    FiniteErrorGeneratable (renameLanguageClass e C) ↔ FiniteErrorGeneratable C := by
  constructor
  · intro h
    simpa using finiteErrorGeneratable_rename e.symm h
  · exact finiteErrorGeneratable_rename e

@[simp] theorem renameFreshGenerator_symm (e : α ≃ β) (G : FreshGenerator α) :
    renameFreshGenerator e.symm (renameFreshGenerator e G) = G := by
  cases G
  simp only [renameFreshGenerator, FreshGenerator.mk.injEq]
  funext t xs
  simp [renameGenerator]

@[simp] theorem renameFreshGenerator_apply_symm (e : α ≃ β) (G : FreshGenerator β) :
    renameFreshGenerator e (renameFreshGenerator e.symm G) = G :=
  renameFreshGenerator_symm e.symm G

/-- Definition 2.3 on an arbitrary universe with its fixed enumeration.
The equivalence gives each string its ambient rank; target order is induced
by increasing ambient rank, independently of the adversary's input order. -/
noncomputable def upperBreadthInOrder (order : α ≃ ℕ) (G : FreshGenerator α)
    (K : Set α) (hK : K.Infinite) (x : Stream α) : ℝ :=
  upperBreadth (renameFreshGenerator order G) (renameLanguage order K)
    (hK.image order.injective.injOn) (renameStream order x)

def UpperBreadthGeneratesInOrder (order : α ≃ ℕ) (G : FreshGenerator α)
    (C : LanguageClass α) (a : ℝ) : Prop :=
  ∀ K ∈ C, ∀ hK : K.Infinite, ∀ x, Enumeration x K → a ≤ upperBreadthInOrder order G K hK x

end GenLimit.HallucinationRates
