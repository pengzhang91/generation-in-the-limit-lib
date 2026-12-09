import GenLimit.Paper48_BeyondAdversarialGeneration.Definitions
import GenLimit.Support.Renaming

/-!
# Beyond adversarial generation: renaming the universe

The three models are invariant under a bijection of the universe. The
witnesses of Theorems 3.8, 4.1 and 4.2 live on `ℤ`, `Finset ℕ` and
`ℕ × Finset ℕ`; these lemmas move them to `ℕ`. Theorem 3.1 and Lemma B.4 are
proved on `ℕ` and moved to any countably infinite universe.
-/

namespace GenLimit.BeyondAdversarialGeneration.Proofs

open GenLimit.BeyondAdversarialGeneration GenLimit.Support

universe u v

variable {α : Type u} {β : Type v}

/-- B-T1: renaming preserves correctness in both repetition regimes. -/
theorem correctIn_rename_iff (e : α ≃ β) (r : Rep) (G : Generic.Generator α)
    (L : Generic.Language α) (x : Generic.Stream α) (t : ℕ) :
    CorrectIn r (renameGenerator e G) (renameLanguage e L) (renameStream e x) t ↔
      CorrectIn r G L x t := by
  sorry

/-- B-T2: renaming preserves enumerations. -/
theorem enumeration_rename_iff (e : α ≃ β) (x : Generic.Stream α) (L : Generic.Language α) :
    HallucinationRates.Enumeration (renameStream e x) (renameLanguage e L) ↔
      HallucinationRates.Enumeration x L := by
  sorry

/-- B-T3: renaming carries the induced enumeration of `ord ∘ e` to that of `ord`. -/
theorem isOrderedEnumeration_rename_iff (e : α ≃ β) (ord : GlobalOrder β)
    (x : Generic.Stream α) (L : Generic.Language α) :
    IsOrderedEnumeration ord (renameStream e x) (renameLanguage e L) ↔
      IsOrderedEnumeration (e.toEmbedding.trans ord) x L := by
  sorry

/-- B-T4: active `k`-generation is invariant under renaming. -/
theorem activelyKGeneratable_rename_iff (e : α ≃ β) (r : Rep) (k : ℕ)
    (C : Generic.LanguageClass α) :
    ActivelyKGeneratable r k (renameLanguageClass e C) ↔ ActivelyKGeneratable r k C := by
  sorry

/-- B-T5: active generation in the limit is invariant under renaming. -/
theorem activelyGeneratable_rename_iff (e : α ≃ β) (r : Rep) (C : Generic.LanguageClass α) :
    ActivelyGeneratable r (renameLanguageClass e C) ↔ ActivelyGeneratable r C := by
  sorry

/-- B-T6: adversarial generation in the limit is invariant under renaming. -/
theorem adversariallyGeneratable_rename_iff (e : α ≃ β) (r : Rep)
    (C : Generic.LanguageClass α) :
    AdversariallyGeneratable r (renameLanguageClass e C) ↔ AdversariallyGeneratable r C := by
  sorry

/-- B-T7: neutral generation in the limit under `ord` on the renamed universe is
neutral generation under `ord ∘ e`. -/
theorem neutrallyGeneratable_rename_iff (e : α ≃ β) (r : Rep) (ord : GlobalOrder β)
    (C : Generic.LanguageClass α) :
    NeutrallyGeneratable r ord (renameLanguageClass e C) ↔
      NeutrallyGeneratable r (e.toEmbedding.trans ord) C := by
  sorry

/-- B-T8: active `k`-generation passes to subcollections. -/
theorem activelyKGeneratable_of_subset {r : Rep} {k : ℕ} {C C' : Generic.LanguageClass α}
    (hsub : C' ⊆ C) (h : ActivelyKGeneratable r k C) : ActivelyKGeneratable r k C' := by
  sorry

end GenLimit.BeyondAdversarialGeneration.Proofs
