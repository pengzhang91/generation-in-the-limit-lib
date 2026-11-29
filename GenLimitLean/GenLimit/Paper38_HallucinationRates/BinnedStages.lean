import GenLimit.Paper38_HallucinationRates.BinnedLanguages
import GenLimit.Paper38_HallucinationRates.BlockLowerBound

/-! # Adaptive stages using finite bins

The bin width is chosen from the history length. On the infinite chain this
is exactly `binSize i`, so the adversarial target belongs to `binnedClass`.
-/

namespace GenLimit.HallucinationRates

open GenLimit.Support
open scoped Classical

def localBinSize (i : ℕ) (h : List BlockWord) : ℕ := 2 * (h.length + (i + 1)) + 1

theorem not_output_append {α : Type*} (G : FreshGenerator α) (h : List α) (z w : α)
    (hw : w ∈ h ++ [z]) (ho : w ∉ listOutputs G h) :
    w ∉ listOutputs G (h ++ [z]) := by
  intro hm
  obtain ⟨n, hn, heq⟩ := Finset.mem_image.mp hm
  have hn' := Finset.mem_range.mp hn
  by_cases hnh : n < h.length
  · apply ho
    rw [← heq, ← listPrediction_of_prefix G (List.prefix_append h [z]) hnh]
    exact listPrediction_mem_outputs G h hnh
  · have hlast : n + 1 = (h ++ [z]).length := by
      simp only [List.length_append, List.length_singleton] at hn' ⊢
      omega
    rw [listPrediction_last G _ hlast] at heq
    exact evalList_fresh G _ (heq ▸ hw)

structure BinnedPartialStage (P : BlockBudget) (G : FreshGenerator BlockWord)
    (i : ℕ) (h : List BlockWord) (m : ℕ) where
  stage : PartialStage G i (P.safeSize i) h
  label_bound : stage.label ≤ 2 * h.length
  choice : ℕ → ℕ
  choice_lt : ∀ j < m, choice j < localBinSize i h
  block_eq : stage.block =
    (List.range (P.safeSize i)).map (fun k => (i, stage.label, k)) ++
      (List.range m).map (fun j =>
        (i, stage.label, P.safeSize i + j * localBinSize i h + choice j))
  silent : ∀ j < m,
    (i, stage.label, P.safeSize i + j * localBinSize i h + choice j) ∉
      listOutputs G (h ++ stage.block)

theorem BinnedPartialStage.length {P : BlockBudget} {G : FreshGenerator BlockWord}
    {i : ℕ} {h : List BlockWord} {m : ℕ} (S : BinnedPartialStage P G i h m) :
    S.stage.block.length = P.safeSize i + m := by simp [S.block_eq]

theorem exists_binned_initial (P : BlockBudget) (G : FreshGenerator BlockWord)
    (i : ℕ) (h : List BlockWord) : Nonempty (BinnedPartialStage P G i h 0) := by
  obtain ⟨S, _, hlabel, hblock⟩ := exists_initial_stage_ordered G i (P.safeSize i) h
  exact ⟨{
    stage := S
    label_bound := hlabel
    choice := fun _ => 0
    choice_lt := by simp
    block_eq := by simpa using hblock
    silent := by simp }⟩

theorem BinnedPartialStage.extend {P : BlockBudget} {G : FreshGenerator BlockWord}
    {i : ℕ} {h : List BlockWord} {m : ℕ} (S : BinnedPartialStage P G i h m)
    (hm : m < P.errors i - 1) : Nonempty (BinnedPartialStage P G i h (m + 1)) := by
  let M := localBinSize i h
  let word := fun k => (i, S.stage.label, P.safeSize i + m * M + k)
  let full := h ++ S.stage.block
  let forbidden := full.toFinset ∪ listOutputs G full
  let pool := (Finset.range M).image word
  have hpool : pool.card = M := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range M
    · intro a b hab
      have := congrArg (fun w : BlockWord => w.2.2) hab
      dsimp [word] at this
      omega
  have hlen : full.length ≤ h.length + (i + 1) := by
    dsimp [full]
    rw [List.length_append, S.length]
    have := P.safeSize_add_errors i
    omega
  have hcard : forbidden.card < pool.card := by
    rw [hpool]
    have hf := Finset.card_union_le full.toFinset (listOutputs G full)
    have hh := List.toFinset_card_le full
    have ho := listOutputs_card_le G full
    dsimp [forbidden, M, localBinSize] at *
    omega
  obtain ⟨w, hw, hwf⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw
  have hk' : k < M := Finset.mem_range.mp hk
  have hwh : word k ∉ full := fun hw => hwf
    (Finset.mem_union_left _ (List.mem_toFinset.mpr hw))
  have hwo : word k ∉ listOutputs G full := fun hw => hwf (Finset.mem_union_right _ hw)
  let T := S.stage.append (word k) ⟨rfl, rfl⟩ hwh hwo
  let choice := Function.update S.choice m k
  have hchoice : ∀ j < m, choice j = S.choice j := by
    intro j hj
    exact Function.update_of_ne (by omega) _ _
  have hmap : (List.range m).map (fun j =>
      (i, S.stage.label, P.safeSize i + j * M + choice j)) =
      (List.range m).map (fun j =>
      (i, S.stage.label, P.safeSize i + j * M + S.choice j)) := by
    apply List.map_congr_left
    intro j hj
    rw [hchoice j (List.mem_range.mp hj)]
  refine ⟨{
    stage := T
    label_bound := S.label_bound
    choice := choice
    choice_lt := ?_
    block_eq := ?_
    silent := ?_ }⟩
  · intro j hj
    by_cases hjm : j < m
    · rw [hchoice j hjm]
      exact S.choice_lt j hjm
    · have : j = m := by omega
      subst j
      simpa [choice] using hk'
  · change S.stage.block ++ [word k] = _
    simp only [List.range_succ, List.map_append, List.map_singleton,
      ← List.append_assoc]
    have hlast : choice m = k := Function.update_self _ _ _
    rw [hlast]
    change S.stage.block ++ [word k] =
      ((List.range (P.safeSize i)).map (fun k => (i, S.stage.label, k)) ++
        (List.range m).map (fun j => (i, S.stage.label,
          P.safeSize i + j * M + choice j))) ++ [word k]
    rw [hmap, S.block_eq]
  · intro j hj
    change (i, S.stage.label, P.safeSize i + j * M + choice j) ∉
      listOutputs G (h ++ (S.stage.block ++ [word k]))
    rw [← List.append_assoc]
    by_cases hjm : j < m
    · rw [hchoice j hjm]
      apply not_output_append G full (word k)
      · apply List.mem_append_left
        apply List.mem_append_right
        rw [S.block_eq]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hjm, rfl⟩)
      · exact S.silent j hjm
    · have : j = m := by omega
      subst j
      simp only [choice, Function.update_self]
      exact not_output_append G full (word k) (word k) (by simp) hwo

theorem exists_binned_stage (P : BlockBudget) (G : FreshGenerator BlockWord)
    (i : ℕ) (h : List BlockWord) (m : ℕ) (hm : m ≤ P.errors i - 1) :
    Nonempty (BinnedPartialStage P G i h m) := by
  induction m with
  | zero => exact exists_binned_initial P G i h
  | succ m ih =>
    obtain ⟨S⟩ := ih (by omega)
    exact S.extend (by omega)

noncomputable def binnedStage (P : BlockBudget) (G : FreshGenerator BlockWord)
    (i : ℕ) (h : List BlockWord) : BinnedPartialStage P G i h (P.errors i - 1) :=
  Classical.choice (exists_binned_stage P G i h (P.errors i - 1) le_rfl)

noncomputable def binnedStageRule (P : BlockBudget) (G : FreshGenerator BlockWord) : StageRule P G where
  stage := fun i h => (binnedStage P G i h).stage
  length := by
    intro i h
    rw [(binnedStage P G i h).length]
    have := P.safeSize_add_errors i
    have := P.positive i
    omega

end GenLimit.HallucinationRates
