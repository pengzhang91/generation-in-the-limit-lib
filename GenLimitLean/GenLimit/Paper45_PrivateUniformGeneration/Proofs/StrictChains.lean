import GenLimit.Paper45_PrivateUniformGeneration.RobustClosure
import GenLimit.Paper45_PrivateUniformGeneration.Proofs.InteriorPointOne
import GenLimit.Paper45_PrivateUniformGeneration.Proofs.Cores
import GenLimit.Paper45_PrivateUniformGeneration.Proofs.Exclusion
import GenLimit.Paper45_PrivateUniformGeneration.Proofs.HellyObstruction
import GenLimit.Paper45_PrivateUniformGeneration.Proofs.BinaryBranching
import GenLimit.Paper45_PrivateUniformGeneration.Examples
import GenLimit.Paper02_LearningTheory.Prediction
import GenLimit.Support.SetFamilies

/-!
# Strict chains in nested branching trees (Appendices C and D)

Wang and Ye (arXiv:2611.00797v1), Appendices C and D, pp. 31–33. Following at
each internal node of a nested branching tree a child with a strictly smaller
label gives a strict chain in `C∞∩` (`exists_strictChain_of_isNBTree`); a strict
chain of `2^m` members of a class gives a shattered Littlestone tree of depth
`m` in P02's sense (`littlestone_of_strictChain`, the proof of Lemma C.3); and
two criteria for `NBDim` (`nbdim_le_of_measure`, `nbdim_eq_top_of_forall`).
The order facts about chains (`strictChain_anti`, `chain_measure_le`) are
general and live in `GenLimit.Support.SetFamilies`.
-/

namespace GenLimit.PrivateUniformGeneration

open MeasureTheory GenLimit.Generic
open scoped ENNReal

universe u

variable {X : Type u}

export GenLimit.Support.SetFamilies (strictChain_anti chain_measure_le)

/-- Following at each internal node a child with a strictly smaller label
gives a strict chain of `d` members of `C∞∩` (proofs of Lemmas C.3, D.1, D.2). -/
theorem exists_strictChain_of_isNBTree {C : Set (Set X)} {k : ℕ∞} :
    ∀ (d : ℕ) (T : LTree X), IsNBTree C k d T →
      ∃ c : ℕ → Set X, c 0 = T.label ∧ (∀ i, i < d → c i ∈ infClosure C) ∧
        ∀ i, i + 1 < d → c (i + 1) ⊂ c i := by
  intro d
  induction d with
  | zero => intro T hT; exact hT.elim
  | succ d ih =>
    intro T hT
    rcases d with _ | d
    · exact ⟨fun _ => T.label, rfl, fun i hi => by
        obtain rfl : i = 0 := by omega
        exact hT.label_mem, fun i hi => by omega⟩
    · have hT' := hT
      obtain ⟨hl, ⟨i0⟩, -, hsub, hfin, hch⟩ := hT
      have hex : ∃ i, (T.child i).label ≠ T.label := by
        by_contra hno
        push_neg at hno
        haveI : Nonempty T.Idx := ⟨i0⟩
        have : (⋂ i, (T.child i).label) = T.label := by
          simp only [hno, Set.iInter_const]
        exact infinite_of_mem_infClosure hl (by rw [← this]; exact hfin)
      obtain ⟨i, hi⟩ := hex
      obtain ⟨c, hc0, hcm, hcs⟩ := ih (T.child i) (hch i)
      refine ⟨fun j => Nat.casesOn j T.label c, rfl, fun j hj => ?_, fun j hj => ?_⟩
      · rcases j with _ | j
        · exact hl
        · exact hcm j (by omega)
      · rcases j with _ | j
        · show c 0 ⊂ T.label
          rw [hc0]
          exact (hsub i).ssubset_of_ne hi
        · exact hcs j (by omega)

/-- A strict chain of `2^m` members of `H` gives a shattered Littlestone tree
of depth `m` (proof of Lemma C.3): query a point separating the two middle
members, then recurse into each half. -/
theorem littlestone_of_strictChain {c : ℕ → Set X} {d : ℕ}
    (hcs : ∀ i, i + 1 < d → c (i + 1) ⊂ c i) :
    ∀ (m a : ℕ) (H : LanguageClass X), a + 2 ^ m ≤ d →
      (∀ j, a ≤ j → j < a + 2 ^ m → c j ∈ H) →
      LiRamanTewari.HasShatteredLittlestoneTree H m := by
  intro m
  induction m with
  | zero =>
    intro a H _ hH
    exact ⟨.leaf, c a, hH a le_rfl (by simp)⟩
  | succ m ih =>
    intro a H had hH
    have hp : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; ring
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    obtain ⟨x, hx1, hx2⟩ := Set.exists_of_ssubset (hcs (a + 2 ^ m - 1) (by omega))
    rw [show a + 2 ^ m - 1 + 1 = a + 2 ^ m by omega] at hx2
    obtain ⟨Tl, hTl⟩ := ih (a + 2 ^ m) (LiRamanTewari.labelClass H x false) (by omega)
      fun j hj1 hj2 => ⟨hH j (by omega) (by omega), by
        simp only [Bool.false_eq_true, iff_false]
        exact fun hxj => hx2 (strictChain_anti hcs hj1 (by omega) hxj)⟩
    obtain ⟨Tr, hTr⟩ := ih a (LiRamanTewari.labelClass H x true) (by omega)
      fun j hj1 hj2 => ⟨hH j hj1 (by omega), by
        simp only [iff_true]
        exact strictChain_anti hcs (by omega) (by omega) hx1⟩
    exact ⟨.node x Tl Tr, hTl, hTr⟩

/-- An upper bound on `NBDim` from a strictly monotone measure on `C∞∩` with
values in `[lo, hi]`. -/
theorem nbdim_le_of_measure {C : Set (Set X)} (f : Set X → ℕ) {lo hi : ℕ}
    (hlo : ∀ K ∈ infClosure C, lo ≤ f K) (hhi : ∀ K ∈ infClosure C, f K ≤ hi)
    (hmono : ∀ K ∈ infClosure C, ∀ K' ∈ infClosure C, K ⊂ K' → f K < f K') :
    NBDim C ≤ ((hi - lo + 1 : ℕ) : ℕ∞) := by
  rw [NBDim, NBDimK_le_iff]
  intro d T hT
  obtain ⟨c, -, hcm, hcs⟩ := exists_strictChain_of_isNBTree d T hT
  have h1 := hT.one_le
  have h2 := chain_measure_le f (fun i hi => hmono _ (hcm _ hi) _ (hcm _ (by omega)) (hcs i hi))
    (d - 1) (by omega)
  have h3 := hlo _ (hcm (d - 1) (by omega))
  have h4 := hhi _ (hcm 0 (by omega))
  exact_mod_cast (show d ≤ hi - lo + 1 by omega)

/-- Trees of every depth give `NBDim = ⊤`. -/
theorem nbdim_eq_top_of_forall {C : Set (Set X)}
    (h : ∀ d : ℕ, ∃ T : LTree X, IsNBTree C ⊤ (d + 1) T) : NBDim C = ⊤ := by
  by_contra hne
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hne
  obtain ⟨T, hT⟩ := h n
  have h1 := (le_krank_of_isNBTree hT).trans (krank_le_NBDimK hT.label_mem)
  change ((n + 1 : ℕ) : ℕ∞) ≤ NBDim C at h1
  rw [← hn] at h1
  have : n + 1 ≤ n := by exact_mod_cast h1
  omega

end GenLimit.PrivateUniformGeneration
