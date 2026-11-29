import GenLimit.Paper39_DenseGeneration.MultiOrder.GroupedLaw
import GenLimit.Paper39_DenseGeneration.MultiOrder.GroupedFactor
import GenLimit.Paper39_DenseGeneration.Randomized.SingleCredit

/-! # Conditional reward in each completely covered group -/

namespace GenLimit.DenseGeneration.MultiOrder

open Blocks Randomized MeasureTheory
open scoped Classical BigOperators

variable {k : ℕ} (O : OracleFamily) (orders : Fin (k+1) → Equiv.Perm ℕ)

noncomputable def groupPoint (G : Finset ℕ) : Fin G.card ↪ ℕ :=
  (G.orderIsoOfFin rfl).toEquiv.toEmbedding.trans (Function.Embedding.subtype _)

theorem groupPoint_image (G : Finset ℕ) : Finset.univ.map (groupPoint G) = G := by
  ext x
  constructor
  · rintro hx; obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx; exact ((G.orderIsoOfFin rfl) i).property
  · intro hx
    exact Finset.mem_map.mpr ⟨(G.orderIsoOfFin rfl).symm ⟨x,hx⟩,Finset.mem_univ _,
      congrArg Subtype.val ((G.orderIsoOfFin rfl).apply_symm_apply ⟨x,hx⟩)⟩

theorem group_reward (a : ℕ → ℕ) (c : ℕ) (book : Book) (G : Finset ℕ)
    (hc : Creates a c book) (hGrange : (G : Set ℕ) ⊆ Set.range a) :
    let f := focusOf O a c book
    let ban := banOf a c book
    let P := partAt O orders f ban
    let rules := groupedSampledRule O orders
    let μ := PriorityLaw.law (Finset.card (α := ℕ))
    let E := {ω | run (rules ω) a c = book}
    G ∈ P.parts → μ.real E * (groupRatio G.card * G.card) ≤
      ∫ ω in E, won a (fun t ω => output (rules ω) a t) G ω ∂μ := by
  intro f ban P rules μ E hG
  let v := groupPoint G
  let date (x : Fin G.card) := firstAnnouncementTime a (v x)
  have hv (x : Fin G.card) : v x ∈ G := ((G.orderIsoOfFin rfl) x).property
  have hd (x : Fin G.card) : a (date x) = v x := firstAnnouncementTime_spec (hGrange (hv x))
  have hinj : Function.Injective date := fun x y h => v.injective ((hd x).symm.trans ((congrArg a h).trans (hd y)))
  obtain ⟨rank,horder⟩ := Matching.exists_rank_permutation hinj
  let arr := rank.symm
  let A := O.language f \ (ban : Set ℕ)
  let sz := groupedSizes (leastRank orders (O.language f) A)
  have hA : A.Infinite := (O.infinite' f).diff ban.finite_toSet
  have hafter (x : Fin G.card) : c < date x := by
    by_contra! h
    have hxA := padded_subset orders hA sz.1 sz.2 (P.subset hG (hv x))
    exact hxA.2 (Finset.mem_union_left _ (Finset.mem_union_left _ (mem_sample_iff.mpr ⟨_,by omega,hd x⟩)))
  let sched := groupSchedule date c hafter arr horder false
  let r := book.blocks.length
  obtain ⟨H,hH,hE⟩ := book_on_past rules (measurable_groupedRule O orders) (grouped_locality O orders) a c book
  change E = PriorityLaw.past _ r ⁻¹' H at hE
  let V := won a (fun t ω => output (rules ω) a t) G
  have hV := won_integrable μ a _ (measurable_output rules (measurable_groupedRule O orders) a) G
  let reward (π : Equiv.Perm (Fin G.card)) : ℝ := (blockWins π.symm arr false).card
  have heq : (𝔼 π, reward π) = 𝔼 π, ((blockWins π arr false).card : ℝ) :=
    Fintype.expect_equiv (Equiv.inv (Equiv.Perm (Fin G.card))) _ _ (fun _ => rfl)
  have hg := Finset.card_pos.mpr (P.nonempty_of_mem_parts hG)
  have he : groupRatio G.card*G.card = ((G.card-1 : ℕ) : ℝ)*rankingRatio G.card := by
    rw [groupRatio,Nat.cast_sub hg,Nat.cast_one]
    field_simp [show (G.card:ℝ) ≠ 0 by exact_mod_cast hg.ne']
  rw [hE]
  apply PriorityLaw.group_mean _ r G H hH reward V hV
  · exact he.le.trans ((lemma_4_5 arr).trans_eq heq.symm)
  · intro ω hω
    have hb : run (rules ω) a c = book := (show ω ∈ E from hE.symm ▸ hω)
    let B := (rules ω r f ban).groups
    let p := (ω r G).perm
    let L := groupOrder G p
    have hB : (play (rules ω) a c).newBlock = some B := by
      unfold play decision
      rw [hb]
      unfold Creates at hc
      simp only [move,hc]
      rfl
    have hparts (L' : List ℕ) : L' ∈ B ↔ ∃ J ∈ P.parts, groupOrder J (ω r J).perm = L' :=
      makeRule_groups O orders groupedSizes groupedSizes_pos (groupPriorities ω) false r f ban L'
    have hL : L ∈ B := (hparts _).mpr ⟨G,hG,rfl⟩
    have hu (x : Fin G.card) (L' : List ℕ) (hl : L' ∈ B) (hx : v x ∈ L') : L' = L := by
      obtain ⟨J,hJ,rfl⟩ := (hparts _).mp hl
      have he := P.eq_of_mem_parts hJ hG ((mem_groupOrder _ _ _).mp hx) (hv x)
      subst J; rfl
    have hwin := group_wins_in_run (rules ω) a c hB v p.symm arr false date hd
      (fun x _ h => firstAnnouncementTime_min (hGrange (hv x)) h) sched L hL rfl hu (by simp)
    have hcard := Finset.card_le_card hwin
    change _ ≤ ((Finset.univ.map (groupPoint G)).filter _).card at hcard
    rw [Finset.card_map,groupPoint_image] at hcard
    exact Nat.cast_le.mpr hcard

end GenLimit.DenseGeneration.MultiOrder
