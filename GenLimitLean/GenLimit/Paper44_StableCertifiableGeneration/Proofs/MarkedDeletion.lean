import GenLimit.Paper44_StableCertifiableGeneration.Proofs.QueryFeedback
import GenLimit.Paper44_StableCertifiableGeneration.Examples

/-!
# Proposition B.2: the marked-deletion collection

On `X = A ⊔ M` (`A = range inl`, `M = range inr`), the languages
`K⋆ = A` and `K_j = (A ∖ {a_j}) ∪ {m_j}`. The generator outputs `K⋆` until
a marker appears and `K_j` for the least observed marker `m_j`; it is stable
and identifies the collection. For `K⋆`, every signed version space
`V(P, N)` with `P ⊆ A`, `N ⊆ M` has the finite intersection
`P ∪ {a_j : m_j ∈ N}`, so Theorem 4.6 rules out certification with queries.
-/

namespace GenLimit.StableCertifiableGeneration

open Examples

/-- The language `K_j = (A ∖ {a_j}) ∪ {m_j}`. -/
def markedLang (j : ℕ) : Set (ℕ ⊕ ℕ) :=
  (Set.range Sum.inl \ {Sum.inl j}) ∪ {Sum.inr j}

theorem markedDeletionClass_countable : markedDeletionClass.Countable := by
  have : markedDeletionClass ⊆ insert (Set.range (Sum.inl : ℕ → ℕ ⊕ ℕ))
      (Set.range markedLang) := by
    rintro L (rfl | ⟨j, rfl⟩)
    · exact Set.mem_insert _ _
    · exact Or.inr ⟨j, rfl⟩
  exact (Set.countable_range _ |>.insert _).mono this

theorem markedLang_infinite (j : ℕ) : (markedLang j).Infinite := by
  have h1 : (Set.range (Sum.inl : ℕ → ℕ ⊕ ℕ)).Infinite :=
    Set.infinite_range_of_injective Sum.inl_injective
  exact (h1.diff (Set.finite_singleton _)).mono Set.subset_union_left

theorem markedDeletionClass_uus : Generic.UUS markedDeletionClass := by
  rintro L (rfl | ⟨j, rfl⟩)
  · exact Set.infinite_range_of_injective Sum.inl_injective
  · exact markedLang_infinite j

/-- The marker-based guess. -/
noncomputable def markedGuess (σ : List (ℕ ⊕ ℕ)) : Set (ℕ ⊕ ℕ) := by
  classical
  exact if h : ∃ j, Sum.inr j ∈ σ then markedLang (Nat.find h) else Set.range Sum.inl

theorem markedGuess_infinite (σ : List (ℕ ⊕ ℕ)) : (markedGuess σ).Infinite := by
  classical
  unfold markedGuess
  split_ifs
  · exact markedLang_infinite _
  · exact Set.infinite_range_of_injective Sum.inl_injective

theorem inr_mem_markedLang {i j : ℕ} (h : (Sum.inr i : ℕ ⊕ ℕ) ∈ markedLang j) : i = j := by
  rcases h with ⟨⟨k, hk⟩, _⟩ | h
  · cases hk
  · exact Sum.inr_injective h

theorem markedGuess_eventually {K : Set (ℕ ⊕ ℕ)} (hK : K ∈ markedDeletionClass)
    {e : ℕ → ℕ ⊕ ℕ} (he : IsEnumeration e K) :
    ∃ n₀, ∀ n, n₀ ≤ n → markedGuess (textPrefix e n) = K := by
  classical
  rcases hK with rfl | ⟨j, rfl⟩
  · refine ⟨0, fun n _ => ?_⟩
    unfold markedGuess
    rw [dif_neg]
    rintro ⟨j, hj⟩
    obtain ⟨⟨k, hk⟩⟩ := (he.supp_textPrefix_subset n) hj |> fun h => (⟨h⟩ : Nonempty _)
    cases hk
  · have hmem : (Sum.inr j : ℕ ⊕ ℕ) ∈ markedLang j := Or.inr rfl
    obtain ⟨n₀, hn₀⟩ := he.eventually_mem hmem
    refine ⟨n₀, fun n hn => ?_⟩
    have hex : ∃ i, (Sum.inr i : ℕ ⊕ ℕ) ∈ textPrefix e n := ⟨j, hn₀ n hn⟩
    unfold markedGuess
    rw [dif_pos hex]
    have := inr_mem_markedLang (he.supp_textPrefix_subset n (Nat.find_spec hex))
    rw [this]
    rfl

theorem markedDeletionClass_stable : StablyGeneratable markedDeletionClass := by
  refine ⟨⟨markedGuess, markedGuess_infinite⟩, fun K hK e he => ?_⟩
  obtain ⟨n₀, hn₀⟩ := markedGuess_eventually hK he
  refine ⟨n₀, fun n hn => ⟨?_, ?_⟩⟩
  · show markedGuess (textPrefix e n) = markedGuess (textPrefix e n₀)
    rw [hn₀ n hn, hn₀ n₀ le_rfl]
  · show markedGuess (textPrefix e n₀) ⊆ K
    rw [hn₀ n₀ le_rfl]

theorem markedDeletionClass_identifiable : IdentifiableInLimit markedDeletionClass :=
  ⟨markedGuess, fun K hK e he => markedGuess_eventually hK he⟩

theorem markedDeletionClass_not_hasSignedCertifyingWitnesses :
    ¬ HasSignedCertifyingWitnesses markedDeletionClass := by
  intro h
  have hKstar : (Set.range Sum.inl : Set (ℕ ⊕ ℕ)) ∈ markedDeletionClass := Or.inl rfl
  obtain ⟨P, N, hPK, hNK, hcore⟩ := h _ hKstar
  have hmemStar : (Set.range Sum.inl : Set (ℕ ⊕ ℕ)) ∈
      signedVersionSpace markedDeletionClass (↑P : Set (ℕ ⊕ ℕ)) ↑N := ⟨hKstar, hPK, hNK.symm⟩
  have hfin : (↑P ∪ Sum.inl '' {j : ℕ | (Sum.inr j : ℕ ⊕ ℕ) ∈ (↑N : Set (ℕ ⊕ ℕ))} :
      Set (ℕ ⊕ ℕ)).Finite :=
    P.finite_toSet.union ((N.finite_toSet.preimage Sum.inr_injective.injOn).image _)
  apply hcore
  refine hfin.subset ?_
  intro x hx
  have hxA : x ∈ Set.range (Sum.inl : ℕ → ℕ ⊕ ℕ) := hx _ hmemStar
  obtain ⟨j, rfl⟩ := hxA
  by_contra hnot
  have hjP : (Sum.inl j : ℕ ⊕ ℕ) ∉ (↑P : Set (ℕ ⊕ ℕ)) := fun hh => hnot (Or.inl hh)
  have hjN : (Sum.inr j : ℕ ⊕ ℕ) ∉ (↑N : Set (ℕ ⊕ ℕ)) := fun hh => hnot (Or.inr ⟨j, hh, rfl⟩)
  have hmemj : markedLang j ∈
      signedVersionSpace markedDeletionClass (↑P : Set (ℕ ⊕ ℕ)) ↑N := by
    refine ⟨Or.inr ⟨j, rfl⟩, ?_, ?_⟩
    · intro p hp
      refine Or.inl ⟨hPK hp, ?_⟩
      intro hpj
      exact hjP (by rw [Set.mem_singleton_iff] at hpj; rw [← hpj]; exact hp)
    · rw [Set.disjoint_left]
      intro y hy hyN
      rcases hy with ⟨hyA, _⟩ | hy
      · exact Set.disjoint_left.1 hNK hyN hyA
      · rw [Set.mem_singleton_iff] at hy
        exact hjN (hy ▸ hyN)
  have := hx _ hmemj
  rcases this with ⟨_, hne⟩ | hh
  · exact hne rfl
  · exact absurd hh (by simp)

theorem markedDeletionClass_not_certQ :
    ¬ CertifiablyGeneratableWithQueries markedDeletionClass := fun h =>
  markedDeletionClass_not_hasSignedCertifyingWitnesses
    (signedWitnesses_of_certQ markedDeletionClass_uus h)

end GenLimit.StableCertifiableGeneration
