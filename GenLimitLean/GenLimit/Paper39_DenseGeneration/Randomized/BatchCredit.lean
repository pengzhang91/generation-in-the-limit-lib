import GenLimit.Paper39_DenseGeneration.Randomized.BatchStrategy
import GenLimit.Paper39_DenseGeneration.Randomized.BatchCoupling
import GenLimit.Paper39_DenseGeneration.Randomized.SingleCredit

/-! # Conditional batch reward on a pre-creation history -/

namespace GenLimit.DenseGeneration.Randomized.Batch
open Blocks MeasureTheory
open scoped Classical BigOperators

theorem conditional_credit {q : ℕ} (hq : 0 < q) (O : OracleFamily) (width : Language → Finset ℕ → ℕ) (hw : ∀ F b, 0 < width F b)
    (a : ℕ → ℕ) (c : ℕ) (book : Book) (cut : Finset ℕ) (hcut : (cut : Set ℕ) ⊆ Set.range a)
    (hc : Creates a c book) :
    let rules := singleSampledRule O width hw
    let f := focusOf O a c book
    let b := banOf a c book
    let m := width (O.language f) b
    let v := singlePoint (O.language f) (O.infinite' f) b m
    let P := Finset.univ.map v
    let E := {ω : SingleSeed | run (rules ω) a c = book}
    let μ := PriorityLaw.law id
    P ⊆ cut → μ.real E * (blockRate q m * (augmentedBody a c book P ∩ cut).card) ≤
      ∫ ω in E, won (presentation q a) (fun t ω => announce q (rules ω) a t) (P ∩ cut) ω ∂μ := by
  intro rules f b m v P E μ hP
  have hpr (x : Fin m) : v x ∈ Set.range a := hcut (hP (Finset.mem_map.mpr ⟨x,Finset.mem_univ _,rfl⟩))
  let date (x : Fin m) := firstAnnouncementTime a (v x)
  have hd (x : Fin m) : a (date x) = v x := firstAnnouncementTime_spec (hpr x)
  have hdinj : Function.Injective date := fun x y h => v.injective ((hd x).symm.trans ((congrArg a h).trans (hd y)))
  obtain ⟨rank,horder⟩ := Matching.exists_rank_permutation hdinj
  let arr := rank.symm
  let r := book.blocks.length
  obtain ⟨H,hH,hE⟩ := book_on_past rules (measurable_singleRule O width hw)
    (single_locality O width hw) a c book
  change E = PriorityLaw.past id r ⁻¹' H at hE
  let V := won (presentation q a) (fun t ω => announce q (rules ω) a t) (P ∩ cut)
  have hV := won_integrable μ (presentation q a) _ (measurable_announce q rules (measurable_singleRule O width hw) a) (P ∩ cut)
  let reward (π : Equiv.Perm (Fin m)) : ℝ := (localWins q π.symm arr).card
  have heq : (𝔼 π, reward π) = 𝔼 π, ((localWins q π arr).card : ℝ) :=
    Fintype.expect_equiv (Equiv.inv (Equiv.Perm (Fin m))) _ _ (fun _ => rfl)
  have hmass : (augmentedBody a c book P ∩ cut).card ≤ m+1 := by
    have hsize : P.card = m := by simp [P]
    apply (Finset.card_le_card Finset.inter_subset_left).trans
    unfold augmentedBody
    split_ifs <;> first | omega | exact (Finset.card_insert_le ..).trans_eq (by rw [hsize])
  rw [hE]
  apply PriorityLaw.group_mean id r m H hH reward V hV
  · have hpos : (0 : ℝ) ≤ Matching.Batch.ratio q :=
      le_trans (by have : (1 : ℝ) ≤ (q : ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) q]
                   exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr this))
        (Matching.Batch.ratio_bounds hq).1
    have hr : 0 ≤ blockRate q m := mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity)) hpos
    calc
      _ ≤ blockRate q m * ((m : ℝ)+1) := mul_le_mul_of_nonneg_left (by exact_mod_cast hmass) hr
      _ = ((m-1 : ℕ) : ℝ)*Matching.Batch.ratio q := by unfold blockRate; field_simp
      _ ≤ _ := (local_mean hq (hw _ _) arr).trans_eq heq.symm
  · intro ω hω
    have hb : ω ∈ E := hE.symm ▸ hω
    let p := (ω r m).perm
    let L := List.ofFn (fun i => v (p i))
    obtain ⟨hB,_,_,_⟩ := single_snapshot O width hw a c book ω hb hc
    change (play (rules ω) a c).newBlock = some [L] at hB
    have hsub := local_in_play hq (rules ω) a v p.symm arr date hd
      (fun x _ h => firstAnnouncementTime_min (hpr x) h) horder hB
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_map] at hcard
    change ((localWins q p.symm arr).card : ℝ) ≤ (( (P ∩ cut).filter _).card : ℝ)
    rw [Finset.inter_eq_left.mpr hP]
    exact_mod_cast hcard

end GenLimit.DenseGeneration.Randomized.Batch
