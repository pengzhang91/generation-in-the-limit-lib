import GenLimit.Paper39_DenseGeneration.MultiOrder.PatientBlocks
import GenLimit.Paper39_DenseGeneration.MultiOrder.Pairing

/-!
# Rewards in complete heads of the actual paired machines

A fresh partner is the only eligible response in its two-element group.
The block persists after creation and future blocks cannot overlap it.
Consequently the pair-counting and low-crossing estimate applies directly
to every complete head of a created target block, including its trigger.
-/

namespace GenLimit.DenseGeneration.MultiOrder

open Blocks
open scoped Classical

variable {k : ℕ}

private theorem actual_pair_reply {O : OracleFamily} (rule : Rule O) (a : ℕ → ℕ)
    {c : ℕ} {B : Groups} (hc : (play rule a c).newBlock = some B)
    {S : Finset ℕ} (P : Finpartition S)
    (hB : ∀ L, L ∈ B ↔ ∃ G ∈ P.parts, groupOrder G (Equiv.refl _) = L)
    {G : Finset ℕ} (hG : G ∈ P.parts) (h2 : G.card = 2) :
    RepliesToPair a (output rule a) G := by
  intro t hx y hy hne hadv hout
  let L := groupOrder G (Equiv.refl _)
  have hL : L ∈ B := (hB L).mpr ⟨G,hG,rfl⟩
  have hxL : a t ∈ L := (mem_groupOrder _ _ _).mpr hx
  have huniq (H : List ℕ) (hH : H ∈ B) (hax : a t ∈ H) : H = L := by
    obtain ⟨Q,hQ,rfl⟩ := (hB H).mp hH
    have he := P.eq_of_mem_parts hQ hG ((mem_groupOrder _ _ _).mp hax) hx
    subst Q
    rfl
  let banned := sample a (t+1) ∪ (run rule a t).used
  have hban : y ∉ banned := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨v,hv,he⟩ := mem_sample_iff.mp h
      rcases lt_or_eq_of_le (show v ≤ t by omega) with hlt | rfl
      · exact hadv v hlt he
      · exact hne he.symm
    · rw [used_eq] at h
      obtain ⟨v,hv,he⟩ := Finset.mem_image.mp h
      exact hout v (Finset.mem_range.mp hv) he
  have he : G = {a t,y} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact hx
      · exact (Finset.mem_singleton.mp hv).symm ▸ hy
    · simp [h2,hne.symm]
  apply output_of_reply rule a
  rw [reply_in_group rule a hc hL hxL huniq]
  change L.find? (fun x => x ∉ banned) = some y
  cases hf : L.find? (fun x => x ∉ banned) with
  | none =>
    have hall := List.find?_eq_none.mp hf y ((mem_groupOrder _ _ _).mpr hy)
    simp [hban] at hall
  | some x =>
    have hm := (mem_groupOrder _ _ _).mp (List.mem_of_find?_eq_some hf)
    have hn : x ∉ banned := by simpa using List.find?_some hf
    rw [he] at hm
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact (hn (Finset.mem_union_left _ (value_mem_sample (by omega)))).elim
    · rfl

/-- The per-creation inequality with the paper's complete-head condition.
The numeric cutoff is in the `i`th coordinate. On a sparse target one can
choose the cutoff at the next target element to obtain each target prefix. -/
def PairedCredit (O : OracleFamily) (orders : Fin (k+1) → Equiv.Perm ℕ) (w : ℕ → ℕ)
    (hw : ∀ m, 0 < m → 0 < w m) : Prop :=
  let rule := pairedRule O orders w hw
  ∀ (a : ℕ → ℕ) (c : ℕ) (B : Groups), (play rule a c).newBlock = some B →
    let A := eligibleAt rule a c
    let b := w (leastRank orders (O.language (decision rule a c).focus) A)
    let S := padded orders A b 2
    let C := withTrigger rule a c S
    (S : Set ℕ) ⊆ Set.range a → ∀ (i : Fin (k+1)) (n : ℕ),
      (∀ x ∈ finiteHead (orders i) S b, (orders i).symm x < n) →
      (1/2 : ℝ) * pairedFactor (k+1) b * (C.filter (fun x => (orders i).symm x < n)).card ≤
        ((S.filter (fun x => (orders i).symm x < n ∧ x ∈ GeneratorFirst a (output rule a))).card : ℝ)

theorem paired_credit (O : OracleFamily) (orders : Fin (k+1) → Equiv.Perm ℕ)
    (w : ℕ → ℕ) (hw : ∀ m, 0 < m → 0 < w m) : PairedCredit O orders w hw := by
  unfold PairedCredit
  intro rule a c B hc A b S C hvisit i n hcomplete
  let F := O.language (decision rule a c).focus
  have hA := eligibleAt_infinite rule a c
  have hb : 0 < b := hw _ (leastRank_pos orders F A)
  let P := partition orders hA hb (s := 2) (by decide)
  have hp := partition_spec orders hA hb (s := 2) (by decide)
  have hs := padded_size_bounds orders hA (b := b) (s := 2) (by decide)
  have hresponse := paired_creation orders w hw a c hc
  apply paired_block_estimate (Nat.succ_pos k) hb (fun j => (orders j).symm.toEmbedding)
    P hp.2.1 hp.2.2 (Nat.le_of_lt_succ hs.2)
    (trigger_loss rule a c S) hvisit (fun G hg => actual_pair_reply rule a hc P hresponse hg (hp.2.1 G hg)) i n
  rw [← head_card (orders i) hA b]
  apply Finset.card_le_card
  intro x hx
  apply Finset.mem_filter.mpr
  refine ⟨subset_withTrigger rule a c S (heads_subset_padded orders A b 2 (head_subset_heads orders A b i hx)),?_⟩
  exact hcomplete x (by rwa [finiteHead_padded orders hA b 2 i])

/-- Lemma 5.6 for every fixed positive head width. -/
theorem lemma_5_6 (O : OracleFamily) (orders : Fin (k+1) → Equiv.Perm ℕ) (m : ℕ) (hm : 0 < m) :
    PairedCredit O orders (fun _ => m) (fun _ _ => hm) :=
  paired_credit _ _ _ _

/-- Lemma D.4 for the width recomputed at each creation. -/
theorem lemma_D_4 (O : OracleFamily) (orders : Fin (k+1) → Equiv.Perm ℕ) :
    PairedCredit O orders variableWidth variableWidth_pos :=
  paired_credit _ _ _ _

end GenLimit.DenseGeneration.MultiOrder
