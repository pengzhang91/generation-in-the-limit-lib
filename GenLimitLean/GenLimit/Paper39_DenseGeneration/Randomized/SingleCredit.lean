import GenLimit.Paper39_DenseGeneration.Randomized.HistoryReward
import GenLimit.Paper39_DenseGeneration.Blocks.Ownership

/-! # Conditional credit on the actual single-order block process

Fix the book immediately before a creation. The reserved set, its width
and its adversary arrival order are then fixed. The permutation recorded
in the new reservation is an independent uniform draw. The restricted
integral formulation of the conditional bound also covers null histories.
-/

namespace GenLimit.DenseGeneration.Randomized

open Blocks MeasureTheory
open scoped Classical BigOperators

noncomputable def focusOf (O : OracleFamily) (a : ℕ → ℕ) (c : ℕ) (book : Book) :=
  (PatientMachine.decide O.language a c book.scopeState).focus

def banOf (a : ℕ → ℕ) (c : ℕ) (book : Book) := sample a (c+1) ∪ book.used ∪ reserved book.blocks

def Creates (a : ℕ → ℕ) (c : ℕ) (book : Book) : Prop :=
  reply book.blocks (a c) (sample a (c+1) ∪ book.used) = none

noncomputable def singlePoint (F : Language) (hF : F.Infinite) (ban : Finset ℕ) (m : ℕ) : Fin m ↪ ℕ :=
  ⟨fun i => Nat.nth (· ∈ F \ (ban : Set ℕ)) i.val,
    (Nat.nth_injective (hF.diff ban.finite_toSet)).comp Fin.val_injective⟩

def augmentedBody (a : ℕ → ℕ) (c : ℕ) (book : Book) (P : Finset ℕ) : Finset ℕ :=
  if a c ∈ reserved book.blocks then P else insert (a c) P

theorem single_snapshot (O : OracleFamily) (width : Language → Finset ℕ → ℕ) (hw : ∀ F b, 0 < width F b)
    (a : ℕ → ℕ) (c : ℕ) (book : Book) (ω : SingleSeed)
    (hb : run (singleSampledRule O width hw ω) a c = book) (hc : Creates a c book) :
    let rule := singleSampledRule O width hw ω
    let f := focusOf O a c book
    let b := banOf a c book
    let m := width (O.language f) b
    let v := singlePoint (O.language f) (O.infinite' f) b m
    let p := (ω book.blocks.length m).perm
    let L := List.ofFn (fun i => v (p i))
    let P := Finset.univ.map v
    (play rule a c).newBlock = some [L] ∧ output rule a c = v (p ⟨0,hw _ _⟩) ∧
      blockSet rule a c = P ∧ augmented rule a c = augmentedBody a c book P := by
  intro rule f b m v p L P
  have he : play rule a c = ⟨v (p ⟨0,hw _ _⟩),some [L]⟩ := by
    change move rule a c (run rule a c) (PatientMachine.decide O.language a c (run rule a c).scopeState) = _
    change run rule a c = book at hb
    rw [hb]
    unfold Creates at hc
    simp only [move,hc]
    rfl
  have hL : L.toFinset = P := by
    ext x
    simp only [L,List.mem_toFinset,List.mem_ofFn,P,Finset.mem_map,Finset.mem_univ,true_and]
    exact ⟨fun ⟨i,hi⟩ => ⟨p i,hi⟩,fun ⟨i,hi⟩ => ⟨p.symm i,by rw [Equiv.apply_symm_apply]; exact hi⟩⟩
  refine ⟨congrArg Blocks.Move.newBlock he,congrArg Blocks.Move.output he,?_,?_⟩
  · simp [blockSet,he,hL]
  · change run rule a c = book at hb
    simp [augmented,he,hL,hb,augmentedBody,withTrigger]

theorem single_conditional_credit (O : OracleFamily) (width : Language → Finset ℕ → ℕ) (hw : ∀ F b, 0 < width F b)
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
    P ⊆ cut → μ.real E * (fixedBlockRatio m * (augmentedBody a c book P ∩ cut).card) ≤
      ∫ ω in E, won a (fun t ω => output (rules ω) a t) (P ∩ cut) ω ∂μ := by
  intro rules f b m v P E μ hP
  have hpr (x : Fin m) : v x ∈ Set.range a := hcut (hP (Finset.mem_map.mpr ⟨x,Finset.mem_univ _,rfl⟩))
  let date (x : Fin m) := firstAnnouncementTime a (v x)
  have hd (x : Fin m) : a (date x) = v x := firstAnnouncementTime_spec (hpr x)
  have hdinj : Function.Injective date := fun x y h => v.injective ((hd x).symm.trans ((congrArg a h).trans (hd y)))
  obtain ⟨rank,horder⟩ := Matching.exists_rank_permutation hdinj
  let arr := rank.symm
  have hafter (x : Fin m) : c < date x := by
    by_contra! h
    have hx : v x ∈ O.language f \ (b : Set ℕ) :=
      Nat.nth_mem_of_infinite ((O.infinite' f).diff b.finite_toSet) x.val
    exact hx.2 (Finset.mem_union_left _ (Finset.mem_union_left _ (mem_sample_iff.mpr ⟨_,by omega,hd x⟩)))
  let sched := groupSchedule date c hafter arr horder true
  let r := book.blocks.length
  obtain ⟨H,hH,hE⟩ := book_on_past rules (measurable_singleRule O width hw)
    (single_locality O width hw) a c book
  change E = PriorityLaw.past id r ⁻¹' H at hE
  let V := won a (fun t ω => output (rules ω) a t) (P ∩ cut)
  have hV := won_integrable μ a _ (measurable_output rules (measurable_singleRule O width hw) a) (P ∩ cut)
  let reward (π : Equiv.Perm (Fin m)) : ℝ := (blockWins π.symm arr true).card
  have heq : (𝔼 π, reward π) = 𝔼 π, ((blockWins π arr true).card : ℝ) :=
    Fintype.expect_equiv (Equiv.inv (Equiv.Perm (Fin m))) _ _ (fun _ => rfl)
  have hmass : (augmentedBody a c book P ∩ cut).card ≤ m+1 := by
    have hsize : P.card = m := by simp [P]
    apply (Finset.card_le_card Finset.inter_subset_left).trans
    unfold augmentedBody
    split_ifs <;> first | omega | exact (Finset.card_insert_le ..).trans_eq (by rw [hsize])
  rw [hE]
  apply PriorityLaw.group_mean id r m H hH reward V hV
  · exact (complete_block_credit arr hmass).trans_eq heq.symm
  · intro ω hω
    have hb : ω ∈ E := hE.symm ▸ hω
    let p := (ω r m).perm
    let L := List.ofFn (fun i => v (p i))
    obtain ⟨hB,ho,_,_⟩ := single_snapshot O width hw a c book ω hb hc
    change (play (rules ω) a c).newBlock = some [L] at hB
    change output (rules ω) a c = v (p ⟨0,hw _ _⟩) at ho
    have hsub := group_wins_in_run (rules ω) a c hB v p.symm arr true date hd
      (fun x _ h => firstAnnouncementTime_min (hpr x) h) sched L (List.mem_singleton_self _) rfl
      (fun _ H h _ => List.mem_singleton.mp h) (fun _ i hi => by
        have he : p.symm i = ⟨0,hw _ _⟩ := Fin.ext hi
        rw [ho,← he,Equiv.apply_symm_apply])
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_map] at hcard
    change ((blockWins p.symm arr true).card : ℝ) ≤ (( (P ∩ cut).filter _).card : ℝ)
    rw [Finset.inter_eq_left.mpr hP]
    exact_mod_cast hcard

/-- The history-conditional inequality, specialized below to the two source widths. -/
def SingleCredit (O : OracleFamily) (width : Language → Finset ℕ → ℕ) (hw : ∀ F b, 0 < width F b) : Prop :=
  ∀ (a : ℕ → ℕ) (c : ℕ) (book : Book) (cut : Finset ℕ), (cut : Set ℕ) ⊆ Set.range a → Creates a c book →
    let rules := singleSampledRule O width hw
    let f := focusOf O a c book
    let b := banOf a c book
    let m := width (O.language f) b
    let v := singlePoint (O.language f) (O.infinite' f) b m
    let P := Finset.univ.map v
    let E := {ω : SingleSeed | run (rules ω) a c = book}
    let μ := PriorityLaw.law id
    P ⊆ cut → μ.real E * (fixedBlockRatio m * (augmentedBody a c book P ∩ cut).card) ≤
      ∫ ω in E, won a (fun t ω => output (rules ω) a t) (P ∩ cut) ω ∂μ

/-- Lemma 4.10 on each pre-creation history of the fixed-width machine. -/
theorem lemma_4_10 (O : OracleFamily) (m : ℕ) (hm : 0 < m) :
    SingleCredit O (fun _ _ => m) (fun _ _ => hm) :=
  single_conditional_credit O (fun _ _ => m) (fun _ _ => hm)

/-- Lemma C.4 uses the width determined by the pre-creation book. -/
theorem lemma_C_4 (O : OracleFamily) : SingleCredit O variableSize variableSize_pos :=
  single_conditional_credit O variableSize variableSize_pos

end GenLimit.DenseGeneration.Randomized
