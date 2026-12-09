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
theorem core_subset {C : Set (Set X)} {K : Set X} (hK : K ∈ infClosure C) : core C K ⊆ K :=
  Set.sInter_subset_of_mem ⟨hK, le_rfl, rfl⟩

/-- CO2. Under `NBDim(C) < ∞`, ranks on `C∞∩` are finite. -/
theorem rank_ne_top {C : Set (Set X)} (hD : NBDim C ≠ ⊤) {K : Set X} (hK : K ∈ infClosure C) :
    rank C K ≠ ⊤ :=
  ne_top_of_le_ne_top hD (krank_le_NBDimK hK)

/-- CO3 (Lemma 5.2). -/
theorem core_mem_infClosure {C : Set (Set X)} (hD : NBDim C ≠ ⊤) {K : Set X}
    (hK : K ∈ infClosure C) : core C K ∈ infClosure C := by
  have hr : rank C K ≠ ⊤ := rank_ne_top hD hK
  set 𝒯 : Set (Set X) := {T | T ∈ infClosure C ∧ T ⊆ K ∧ rank C T = rank C K} with h𝒯
  have hK𝒯 : K ∈ 𝒯 := ⟨hK, le_rfl, rfl⟩
  by_cases hfin : (core C K).Finite
  · exfalso
    have hr1 : 1 ≤ (rank C K).toNat := by
      have := one_le_krank (k := ⊤) hK
      rw [rank, ← ENat.coe_toNat hr] at *
      exact_mod_cast this
    obtain ⟨m, hm⟩ : ∃ m, (rank C K).toNat = m + 1 := ⟨_, (Nat.sub_add_cancel hr1).symm⟩
    have htree : ∀ T : 𝒯, ∃ U : LTree X, U.label = T ∧ IsNBTree C ⊤ (m + 1) U := by
      intro T
      refine exists_isNBTree_of_le_krank (by omega) ?_
      have h1 : rank C T = rank C K := T.2.2.2
      rw [← hm, ENat.coe_toNat hr, ← h1]
      exact le_rfl
    choose U hUl hU using htree
    have hV : IsNBTree C ⊤ (m + 2) (LTree.mk K 𝒯 U) := by
      refine ⟨hK, ⟨⟨K, hK𝒯⟩⟩, le_top, fun i => ?_, ?_, hU⟩
      · change (U i).label ⊆ K
        rw [hUl]
        exact i.2.2.1
      · change (⋂ i : 𝒯, (U i).label).Finite
        simp only [hUl]
        have : (⋂ i : 𝒯, (i : Set X)) = core C K := by
          rw [core, Set.sInter_eq_iInter]
        rw [this]
        exact hfin
    have h2 := le_krank_of_isNBTree hV
    change ((m + 2 : ℕ) : ℕ∞) ≤ rank C K at h2
    rw [← ENat.coe_toNat hr, hm] at h2
    have : m + 2 ≤ m + 1 := by exact_mod_cast h2
    omega
  · exact sInter_mem_infClosure' (fun T hT => hT.1) ⟨K, hK𝒯⟩ hfin

/-- CO4. `ρ(core(K)) ≤ ρ(K)`. -/
theorem rank_core_le {C : Set (Set X)} {K : Set X} (hK : K ∈ infClosure C) :
    rank C (core C K) ≤ rank C K :=
  krank_mono_label hK (core_subset hK)

/-- Both fuelled recursions stabilize once the fuel reaches the rank. -/
theorem fuel_stable {C : Set (Set X)} (hD : NBDim C ≠ ⊤) :
    ∀ (r : ℕ) (K : Set X), K ∈ infClosure C → (rank C K).toNat = r → ∀ f, r ≤ f →
      profileAux C f K = profileAux C r K ∧ iterCoreAux C f K = iterCoreAux C r K := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro K hK hr f hf
    have hne := rank_ne_top hD hK
    have h1 : 1 ≤ r := by
      have := one_le_krank (k := ⊤) hK
      rw [← hr]
      rw [rank, ← ENat.coe_toNat hne] at *
      exact_mod_cast this
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [profileAux, iterCoreAux]
    split_ifs with heq
    · exact ⟨rfl, rfl⟩
    · have hcK := core_mem_infClosure hD hK
      have hlt : (rank C (core C K)).toNat < r' + 1 := by
        have e1 := ENat.coe_toNat (rank_ne_top hD hcK)
        have e2 := ENat.coe_toNat hne
        have : rank C (core C K) < rank C K := lt_of_le_of_ne (rank_core_le hK) heq
        rw [← e1, ← e2, hr] at this
        exact_mod_cast this
      obtain ⟨ha, hb⟩ := ih _ hlt (core C K) hcK rfl f' (by omega)
      obtain ⟨ha', hb'⟩ := ih _ hlt (core C K) hcK rfl r' (by omega)
      exact ⟨by rw [ha, ha'], by rw [hb, hb']⟩

/-- A strict drop of the rank is a strict drop of its value. -/
theorem toNat_rank_core_lt {C : Set (Set X)} (hD : NBDim C ≠ ⊤) {K : Set X}
    (hK : K ∈ infClosure C) (heq : rank C (core C K) ≠ rank C K) :
    (rank C (core C K)).toNat < (rank C K).toNat := by
  have e1 := ENat.coe_toNat (rank_ne_top hD (core_mem_infClosure hD hK))
  have e2 := ENat.coe_toNat (rank_ne_top hD hK)
  have : rank C (core C K) < rank C K := lt_of_le_of_ne (rank_core_le hK) heq
  rw [← e1, ← e2] at this
  exact_mod_cast this

/-- Ranks on `C∞∩` are at least one, as natural numbers. -/
theorem one_le_toNat_rank {C : Set (Set X)} (hD : NBDim C ≠ ⊤) {K : Set X}
    (hK : K ∈ infClosure C) : 1 ≤ (rank C K).toNat := by
  have h1 : (1 : ℕ∞) ≤ rank C K := one_le_krank (k := ⊤) hK
  have e : ((rank C K).toNat : ℕ∞) = rank C K := ENat.coe_toNat (rank_ne_top hD hK)
  rw [← e] at h1
  exact_mod_cast h1

/-- CO5. Extra fuel does not change the profile. -/
theorem profileAux_eq_profile {C : Set (Set X)} (hD : NBDim C ≠ ⊤) {K : Set X}
    (hK : K ∈ infClosure C) {f : ℕ} (hf : (rank C K).toNat ≤ f) :
    profileAux C f K = profile C K :=
  (fuel_stable hD _ K hK rfl f hf).1

/-- CO6. Extra fuel does not change the iterated core. -/
theorem iterCoreAux_eq_iteratedCore {C : Set (Set X)} (hD : NBDim C ≠ ⊤) {K : Set X}
    (hK : K ∈ infClosure C) {f : ℕ} (hf : (rank C K).toNat ≤ f) :
    iterCoreAux C f K = iteratedCore C K :=
  (fuel_stable hD _ K hK rfl f hf).2

end GenLimit.PrivateUniformGeneration
