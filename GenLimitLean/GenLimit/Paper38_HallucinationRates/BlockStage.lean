import GenLimit.Paper38_HallucinationRates.FiniteHistories
import GenLimit.Paper38_HallucinationRates.BreadthAdversary

/-! # A finite adaptive stage of the hierarchy adversary -/

namespace GenLimit.HallucinationRates

open GenLimit.Support
open scoped Classical

/-- A stage contains every safe token and avoids all earlier predictions.
Once its safe prefix has been exhausted, every remaining prediction is
absent from the whole history at the end of the stage. -/
structure PartialStage (G : FreshGenerator BlockWord) (i b : ℕ) (h : List BlockWord) where
  label : ℕ
  block : List BlockWord
  nodup : block.Nodup
  shape : ∀ w ∈ block, w.1 = i ∧ w.2.1 = label
  safe : ∀ k < b, (i, label, k) ∈ block
  avoids : ∀ w ∈ block, w ∉ h ∧ w ∉ listOutputs G h
  wrong : ∀ n, h.length + b ≤ n + 1 → n < (h ++ block).length →
    listPrediction G (h ++ block) n ∉ h ++ block

theorem exists_initial_stage_ordered (G : FreshGenerator BlockWord) (i b : ℕ) (h : List BlockWord) :
    ∃ S : PartialStage G i b h, S.block.length = b ∧ S.label ≤ 2 * h.length ∧
      S.block = (List.range b).map (fun k => (i, S.label, k)) := by
  let used := (h.toFinset ∪ listOutputs G h).image (fun w => w.2.1)
  let label := leastFreshFromInfinite (Set.univ : Set ℕ) Set.infinite_univ used
  have hfresh : label ∉ used := leastFreshFromInfinite_not_mem _ _ _
  have hlabel : label ≤ 2 * h.length := by
    calc
      label ≤ used.card := leastFresh_nat_le_card used
      _ ≤ (h.toFinset ∪ listOutputs G h).card := Finset.card_image_le
      _ ≤ h.toFinset.card + (listOutputs G h).card := Finset.card_union_le _ _
      _ ≤ h.length + h.length := Nat.add_le_add (List.toFinset_card_le h) (listOutputs_card_le G h)
      _ = _ := by omega
  let block := (List.range b).map (fun k => (i, label, k))
  have hb : block.length = b := by simp [block]
  refine ⟨{
    label := label
    block := block
    nodup := ?_
    shape := ?_
    safe := ?_
    avoids := ?_
    wrong := ?_ }, ⟨hb, hlabel, rfl⟩⟩
  · apply List.Nodup.map _ (List.nodup_range (n := b))
    intro a c hac
    exact congrArg (fun w : BlockWord => w.2.2) hac
  · intro w hw
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hw
    exact ⟨rfl, rfl⟩
  · intro k hk
    exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
  · intro w hw
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hw
    constructor
    · intro hm
      apply hfresh
      exact Finset.mem_image.mpr ⟨(i, label, k),
        Finset.mem_union_left _ (List.mem_toFinset.mpr hm), rfl⟩
    · intro hm
      apply hfresh
      exact Finset.mem_image.mpr ⟨(i, label, k), Finset.mem_union_right _ hm, rfl⟩
  · intro n hn hn'
    have hlast : n + 1 = (h ++ block).length := by simp only [List.length_append, hb] at *; omega
    rw [listPrediction_last G _ hlast]
    exact evalList_fresh G _

theorem exists_initial_stage_bounded (G : FreshGenerator BlockWord) (i b : ℕ) (h : List BlockWord) :
    ∃ S : PartialStage G i b h, S.block.length = b ∧ S.label ≤ 2 * h.length := by
  obtain ⟨S, hS, hlabel, _⟩ := exists_initial_stage_ordered G i b h
  exact ⟨S, hS, hlabel⟩

theorem exists_initial_stage (G : FreshGenerator BlockWord) (i b : ℕ) (h : List BlockWord) :
    ∃ S : PartialStage G i b h, S.block.length = b := by
  obtain ⟨S, hS, _⟩ := exists_initial_stage_bounded G i b h
  exact ⟨S, hS⟩

/-- Append any correctly shaped word avoiding both players' past outputs.
This permits finite-bin and infinite-pool stage constructions to share the
same persistence proof. -/
def PartialStage.append {G : FreshGenerator BlockWord} {i b : ℕ} {h : List BlockWord}
    (S : PartialStage G i b h) (w : BlockWord)
    (hshape : w.1 = i ∧ w.2.1 = S.label)
    (hwh : w ∉ h ++ S.block) (hwo : w ∉ listOutputs G (h ++ S.block)) :
    PartialStage G i b h := by
  let full := h ++ S.block
  refine {
    label := S.label
    block := S.block ++ [w]
    nodup := ?_
    shape := ?_
    safe := ?_
    avoids := ?_
    wrong := ?_ }
  · rw [List.nodup_append]
    refine ⟨S.nodup, by simp, ?_⟩
    intro a ha c hc hac
    have hcw : c = w := by simpa using hc
    exact hwh (List.mem_append_right _ ((hac.trans hcw) ▸ ha))
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact S.shape a ha
    · have haw : a = w := by simpa using ha
      simpa only [haw] using hshape
  · intro k hk
    exact List.mem_append_left _ (S.safe k hk)
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact S.avoids a ha
    · have haw : a = w := by simpa using ha
      subst a
      exact ⟨fun hh => hwh (List.mem_append_left _ hh),
        fun ho => hwo (listOutputs_mono G (List.prefix_append h S.block) ho)⟩
  · intro n hn hn'
    rw [← List.append_assoc] at hn' ⊢
    change listPrediction G (full ++ [w]) n ∉ full ++ [w]
    by_cases hnf : n < full.length
    · rw [← listPrediction_of_prefix G (List.prefix_append full [w]) hnf]
      intro hm
      rcases List.mem_append.mp hm with hm | hm
      · exact S.wrong n hn hnf hm
      · have heq : listPrediction G full n = w := by simpa using hm
        exact hwo (heq ▸ listPrediction_mem_outputs G full hnf)
    · have hlast : n + 1 = (full ++ [w]).length := by
        dsimp [full] at hnf ⊢
        simp only [List.length_append, List.length_singleton] at hn' ⊢
        simp only [List.length_append] at hnf
        omega
      rw [listPrediction_last G _ hlast]
      exact evalList_fresh G _

theorem PartialStage.extend (G : FreshGenerator BlockWord) (i b : ℕ) (h : List BlockWord)
    (S : PartialStage G i b h) :
    ∃ T : PartialStage G i b h, T.block.length = S.block.length + 1 := by
  let pool : Set BlockWord := Set.range (fun k : ℕ => (i, S.label, k))
  have hinf : pool.Infinite := Set.infinite_range_of_injective (by
    intro a c hac
    exact congrArg (fun w : BlockWord => w.2.2) hac)
  let full := h ++ S.block
  let w := freshFromInfinite pool hinf (full.toFinset ∪ listOutputs G full)
  have hwmem : w ∈ pool := freshFromInfinite_mem _ _ _
  have hwavoid : w ∉ full.toFinset ∪ listOutputs G full := freshFromInfinite_not_mem _ _ _
  have hwh : w ∉ full := by
    intro hw
    exact hwavoid (Finset.mem_union_left _ (List.mem_toFinset.mpr hw))
  have hwo : w ∉ listOutputs G full := fun hw => hwavoid (Finset.mem_union_right _ hw)
  have hshape : w.1 = i ∧ w.2.1 = S.label := by
    obtain ⟨k, hk⟩ := hwmem
    rw [← hk]
    exact ⟨rfl, rfl⟩
  refine ⟨S.append w hshape hwh hwo, ?_⟩
  change (S.block ++ [w]).length = S.block.length + 1
  simp

theorem exists_partialStage (G : FreshGenerator BlockWord) (i b : ℕ)
    (h : List BlockWord) (m : ℕ) :
    ∃ S : PartialStage G i b h, S.block.length = b + m := by
  induction m with
  | zero => simpa using exists_initial_stage G i b h
  | succ m ih =>
    obtain ⟨S, hS⟩ := ih
    obtain ⟨T, hT⟩ := S.extend G i b h
    exact ⟨T, by omega⟩

noncomputable def adversaryStage (P : BlockBudget) (G : FreshGenerator BlockWord)
    (i : ℕ) (h : List BlockWord) : PartialStage G i (P.safeSize i) h :=
  Classical.choose (exists_partialStage G i (P.safeSize i) h (P.errors i - 1))

theorem adversaryStage_length (P : BlockBudget) (G : FreshGenerator BlockWord)
    (i : ℕ) (h : List BlockWord) : (adversaryStage P G i h).block.length = i + 1 := by
  have hl := Classical.choose_spec (exists_partialStage G i (P.safeSize i) h (P.errors i - 1))
  have hs := P.safeSize_add_errors i
  have hp := P.positive i
  change (adversaryStage P G i h).block.length = _ at hl
  omega

/-- The infinite adversary needs only these finite-stage guarantees.
Different finite pools can implement the same rule interface. -/
structure StageRule (P : BlockBudget) (G : FreshGenerator BlockWord) where
  stage : ∀ i h, PartialStage G i (P.safeSize i) h
  length : ∀ i h, (stage i h).block.length = i + 1

noncomputable def defaultStageRule (P : BlockBudget) (G : FreshGenerator BlockWord) : StageRule P G where
  stage := adversaryStage P G
  length := adversaryStage_length P G

end GenLimit.HallucinationRates
