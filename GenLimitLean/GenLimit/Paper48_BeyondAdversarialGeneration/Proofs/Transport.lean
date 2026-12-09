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
  cases r with
  | R => exact correctAt_rename_iff e G L x t
  | NR =>
    simp only [CorrectIn, correctAt_rename_iff, output_rename, ne_eq,
      EmbeddingLike.apply_eq_iff_eq]

/-- B-T2: renaming preserves enumerations. -/
theorem enumeration_rename_iff (e : α ≃ β) (x : Generic.Stream α) (L : Generic.Language α) :
    HallucinationRates.Enumeration (renameStream e x) (renameLanguage e L) ↔
      HallucinationRates.Enumeration x L := by
  constructor
  · rintro ⟨hinj, hP⟩
    refine ⟨fun a b h => hinj (by simp only [renameStream, h]), ?_⟩
    simpa using presents_renameStream e.symm hP
  · rintro ⟨hinj, hP⟩
    exact ⟨renameStream_injective e hinj, presents_renameStream e hP⟩

/-- B-T3: renaming carries the induced enumeration of `ord ∘ e` to that of `ord`. -/
theorem isOrderedEnumeration_rename_iff (e : α ≃ β) (ord : GlobalOrder β)
    (x : Generic.Stream α) (L : Generic.Language α) :
    IsOrderedEnumeration ord (renameStream e x) (renameLanguage e L) ↔
      IsOrderedEnumeration (e.toEmbedding.trans ord) x L := by
  rw [IsOrderedEnumeration, IsOrderedEnumeration, enumeration_rename_iff]
  rfl

private theorem activelyKGeneratable_rename {γ δ : Type*} (e : γ ≃ δ) (r : Rep) (k : ℕ)
    (C : Generic.LanguageClass γ) (h : ActivelyKGeneratable r k C) :
    ActivelyKGeneratable r k (renameLanguageClass e C) := by
  obtain ⟨G, hG⟩ := h
  refine ⟨renameGenerator e G, ?_⟩
  rintro _ ⟨L, hL, rfl⟩
  obtain ⟨x, hx, hc⟩ := hG L hL
  exact ⟨renameStream e x, (enumeration_rename_iff e x L).mpr hx,
    fun t ht => (correctIn_rename_iff e r G L x t).mpr (hc t ht)⟩

private theorem activelyGeneratable_rename {γ δ : Type*} (e : γ ≃ δ) (r : Rep)
    (C : Generic.LanguageClass γ) (h : ActivelyGeneratable r C) :
    ActivelyGeneratable r (renameLanguageClass e C) := by
  obtain ⟨G, hG⟩ := h
  refine ⟨renameGenerator e G, ?_⟩
  rintro _ ⟨L, hL, rfl⟩
  obtain ⟨x, hx, T, hc⟩ := hG L hL
  exact ⟨renameStream e x, (enumeration_rename_iff e x L).mpr hx,
    T, fun t ht => (correctIn_rename_iff e r G L x t).mpr (hc t ht)⟩

private theorem adversariallyGeneratable_rename {γ δ : Type*} (e : γ ≃ δ) (r : Rep)
    (C : Generic.LanguageClass γ) (h : AdversariallyGeneratable r C) :
    AdversariallyGeneratable r (renameLanguageClass e C) := by
  obtain ⟨G, hG⟩ := h
  refine ⟨renameGenerator e G, ?_⟩
  rintro _ ⟨L, hL, rfl⟩ y hy
  have hx : HallucinationRates.Enumeration (renameStream e.symm y) L := by
    have := (enumeration_rename_iff e (renameStream e.symm y) L).mp
    simp only [renameStream_apply_symm] at this
    exact this hy
  obtain ⟨T, hc⟩ := hG L hL _ hx
  refine ⟨T, fun t ht => ?_⟩
  have := (correctIn_rename_iff e r G L (renameStream e.symm y) t).mpr (hc t ht)
  simpa only [renameStream_apply_symm] using this

/-- B-T4: active `k`-generation is invariant under renaming. -/
theorem activelyKGeneratable_rename_iff (e : α ≃ β) (r : Rep) (k : ℕ)
    (C : Generic.LanguageClass α) :
    ActivelyKGeneratable r k (renameLanguageClass e C) ↔ ActivelyKGeneratable r k C :=
  ⟨fun h => by simpa using activelyKGeneratable_rename e.symm r k _ h,
    activelyKGeneratable_rename e r k C⟩

/-- B-T5: active generation in the limit is invariant under renaming. -/
theorem activelyGeneratable_rename_iff (e : α ≃ β) (r : Rep) (C : Generic.LanguageClass α) :
    ActivelyGeneratable r (renameLanguageClass e C) ↔ ActivelyGeneratable r C :=
  ⟨fun h => by simpa using activelyGeneratable_rename e.symm r _ h,
    activelyGeneratable_rename e r C⟩

/-- B-T6: adversarial generation in the limit is invariant under renaming. -/
theorem adversariallyGeneratable_rename_iff (e : α ≃ β) (r : Rep)
    (C : Generic.LanguageClass α) :
    AdversariallyGeneratable r (renameLanguageClass e C) ↔ AdversariallyGeneratable r C :=
  ⟨fun h => by simpa using adversariallyGeneratable_rename e.symm r _ h,
    adversariallyGeneratable_rename e r C⟩

/-- B-T7: neutral generation in the limit under `ord` on the renamed universe is
neutral generation under `ord ∘ e`. -/
theorem neutrallyGeneratable_rename_iff (e : α ≃ β) (r : Rep) (ord : GlobalOrder β)
    (C : Generic.LanguageClass α) :
    NeutrallyGeneratable r ord (renameLanguageClass e C) ↔
      NeutrallyGeneratable r (e.toEmbedding.trans ord) C := by
  constructor
  · rintro ⟨G, hG⟩
    refine ⟨renameGenerator e.symm G, fun L hL x hx => ?_⟩
    obtain ⟨T, hc⟩ := hG _ ⟨L, hL, rfl⟩ (renameStream e x)
      ((isOrderedEnumeration_rename_iff e ord x L).mpr hx)
    refine ⟨T, fun t ht => ?_⟩
    have := (correctIn_rename_iff e.symm r G (renameLanguage e L) (renameStream e x) t).mpr
      (hc t ht)
    simpa only [renameLanguage_symm, renameStream_symm] using this
  · rintro ⟨G, hG⟩
    refine ⟨renameGenerator e G, ?_⟩
    rintro _ ⟨L, hL, rfl⟩ y hy
    have hx : IsOrderedEnumeration (e.toEmbedding.trans ord) (renameStream e.symm y) L := by
      have := (isOrderedEnumeration_rename_iff e ord (renameStream e.symm y) L).mp
      simp only [renameStream_apply_symm] at this
      exact this hy
    obtain ⟨T, hc⟩ := hG L hL _ hx
    refine ⟨T, fun t ht => ?_⟩
    have := (correctIn_rename_iff e r G L (renameStream e.symm y) t).mpr (hc t ht)
    simpa only [renameStream_apply_symm] using this

/-- B-T8: active `k`-generation passes to subcollections. -/
theorem activelyKGeneratable_of_subset {r : Rep} {k : ℕ} {C C' : Generic.LanguageClass α}
    (hsub : C' ⊆ C) (h : ActivelyKGeneratable r k C) : ActivelyKGeneratable r k C' := by
  obtain ⟨G, hG⟩ := h
  exact ⟨G, fun L hL => hG L (hsub hL)⟩

end GenLimit.BeyondAdversarialGeneration.Proofs
