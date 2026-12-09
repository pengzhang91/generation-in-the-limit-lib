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

theorem markedDeletionClass_countable : markedDeletionClass.Countable := by
  sorry

theorem markedDeletionClass_uus : Generic.UUS markedDeletionClass := by
  sorry

theorem markedDeletionClass_stable : StablyGeneratable markedDeletionClass := by
  sorry

theorem markedDeletionClass_identifiable : IdentifiableInLimit markedDeletionClass := by
  sorry

theorem markedDeletionClass_not_hasSignedCertifyingWitnesses :
    ¬ HasSignedCertifyingWitnesses markedDeletionClass := by
  sorry

theorem markedDeletionClass_not_certQ :
    ¬ CertifiablyGeneratableWithQueries markedDeletionClass := fun h =>
  markedDeletionClass_not_hasSignedCertifyingWitnesses
    (signedWitnesses_of_certQ markedDeletionClass_uus h)

end GenLimit.StableCertifiableGeneration
