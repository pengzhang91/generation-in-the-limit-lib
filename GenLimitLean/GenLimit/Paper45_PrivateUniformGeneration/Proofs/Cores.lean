import GenLimit.Paper45_PrivateUniformGeneration.Profiles
import GenLimit.Paper45_PrivateUniformGeneration.Proofs.Trees

/-!
# Cores and the fuel of profiles

Wang and Ye (arXiv:2611.00797v1), Section 5.1, pp. 11–12: `core(K) ⊆ K`,
finite ranks under `NBDim(C) < ∞`, Lemma 5.2 (`core(K) ∈ C∞∩`), and the fact
that the fuelled recursions `profileAux` and `iterCoreAux` do not depend on
the fuel once it is at least the rank. `Results.Supporting.lemma_5_2` wraps
`core_mem_infClosure`.
-/

namespace GenLimit.PrivateUniformGeneration

open GenLimit.Generic

universe u

variable {X : Type u}

/-- CO1. `core(K) ⊆ K`. -/
theorem core_subset {C : Set (Set X)} {K : Set X} (hK : K ∈ infClosure C) : core C K ⊆ K := by
  sorry

/-- CO2. Under `NBDim(C) < ∞`, ranks on `C∞∩` are finite. -/
theorem rank_ne_top {C : Set (Set X)} (hD : NBDim C ≠ ⊤) {K : Set X} (hK : K ∈ infClosure C) :
    rank C K ≠ ⊤ := by
  sorry

/-- CO3 (Lemma 5.2). -/
theorem core_mem_infClosure {C : Set (Set X)} (hD : NBDim C ≠ ⊤) {K : Set X}
    (hK : K ∈ infClosure C) : core C K ∈ infClosure C := by
  sorry

/-- CO4. `ρ(core(K)) ≤ ρ(K)`. -/
theorem rank_core_le {C : Set (Set X)} {K : Set X} (hK : K ∈ infClosure C) :
    rank C (core C K) ≤ rank C K := by
  sorry

/-- CO5. Extra fuel does not change the profile. -/
theorem profileAux_eq_profile {C : Set (Set X)} (hD : NBDim C ≠ ⊤) {K : Set X}
    (hK : K ∈ infClosure C) {f : ℕ} (hf : (rank C K).toNat ≤ f) :
    profileAux C f K = profile C K := by
  sorry

/-- CO6. Extra fuel does not change the iterated core. -/
theorem iterCoreAux_eq_iteratedCore {C : Set (Set X)} (hD : NBDim C ≠ ⊤) {K : Set X}
    (hK : K ∈ infClosure C) {f : ℕ} (hf : (rank C K).toNat ≤ f) :
    iterCoreAux C f K = iteratedCore C K := by
  sorry

end GenLimit.PrivateUniformGeneration
