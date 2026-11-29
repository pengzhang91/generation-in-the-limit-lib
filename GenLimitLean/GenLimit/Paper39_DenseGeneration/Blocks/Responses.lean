import GenLimit.Paper39_DenseGeneration.Blocks.Machine

/-!
# Responses to elements of a reserved group

A new block is disjoint from all older blocks and from the observed prefix.
It stays in the machine forever. Consequently an input in a previously
created group probes exactly that group's ordered list. This applies even
when other intervening rounds create new blocks or change focus.
-/

namespace GenLimit.DenseGeneration.Blocks

open scoped Classical

variable {O : OracleFamily} (rule : Rule O) (a : ℕ → ℕ)

noncomputable def bannedAt (t : ℕ) : Finset ℕ :=
  sample a (t+1) ∪ (run rule a t).used ∪ reserved (run rule a t).blocks

def eligibleAt (t : ℕ) : Language :=
  O.language (decision rule a t).focus \ (bannedAt rule a t : Set ℕ)

theorem eligibleAt_infinite (t : ℕ) : (eligibleAt rule a t).Infinite :=
  (O.infinite' _).diff (bannedAt rule a t).finite_toSet

/-- The trigger is the input at creation exactly when that input had
not previously been reserved. -/
noncomputable def withTrigger (c : ℕ) (S : Finset ℕ) : Finset ℕ :=
  if a c ∈ reserved (run rule a c).blocks then S else insert (a c) S

theorem subset_withTrigger (c : ℕ) (S : Finset ℕ) : S ⊆ withTrigger rule a c S := by
  unfold withTrigger
  split <;> simp

theorem trigger_loss (c : ℕ) (S : Finset ℕ) : ((withTrigger rule a c S) \ S).card ≤ 1 := by
  unfold withTrigger
  split
  · simp
  · apply (Finset.card_le_card (t := {a c}) _).trans (by simp)
    intro x hx
    obtain ⟨h,hn⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_singleton.mpr ((Finset.mem_insert.mp h).resolve_right hn)

theorem created_eq {t : ℕ} {B : Groups} (h : (play rule a t).newBlock = some B) :
    let old := run rule a t
    let banned := sample a (t+1) ∪ old.used ∪ reserved old.blocks
    let R := rule old.blocks.length (decision rule a t).focus banned
    B = R.groups ∧ (play rule a t).output = R.first := by
  unfold play move at *
  cases he : reply (run rule a t).blocks (a t) (sample a (t+1) ∪ (run rule a t).used) with
  | none => simpa [he] using (show _ = B from Option.some.inj (by simpa [he] using h)).symm
  | some y => simp [he] at h

theorem created_eligible {t : ℕ} {B : Groups} (h : (play rule a t).newBlock = some B)
    {x : ℕ} (hx : x ∈ B.flatten) :
    x ∈ O.language (decision rule a t).focus ∧
      x ∉ sample a (t+1) ∪ (run rule a t).used ∪ reserved (run rule a t).blocks := by
  have he := (created_eq rule a h).1
  exact (rule _ _ _).eligible x (he ▸ hx)

theorem mem_later {t u : ℕ} (htu : t ≤ u) {B : Groups} (h : B ∈ (run rule a t).blocks) :
    B ∈ (run rule a u).blocks := by
  induction u,htu using Nat.le_induction with
  | base => exact h
  | succ u _ ih => rw [blocks_step]; exact List.mem_append_right _ ih

theorem mem_after_creation {c t : ℕ} (hct : c < t) {B : Groups}
    (h : (play rule a c).newBlock = some B) : B ∈ (run rule a t).blocks := by
  apply mem_later rule a (t := c+1) hct
  rw [blocks_step,h]
  simp

private theorem mem_reserved {bs : List Groups} {B : Groups} {x : ℕ}
    (hB : B ∈ bs) (hx : x ∈ B.flatten) : x ∈ reserved bs :=
  List.mem_toFinset.mpr (by
    obtain ⟨g,hg,hy⟩ := List.mem_flatten.mp hx
    exact List.mem_flatten.mpr ⟨g,List.mem_flatten.mpr ⟨B,hB,hg⟩,hy⟩)

theorem observed_after_creation {c t : ℕ} {B : Groups} (h : (play rule a c).newBlock = some B)
    (hx : a t ∈ B.flatten) : c < t := by
  by_contra! hle
  exact (created_eligible rule a h hx).2 (Finset.mem_union_left _
    (Finset.mem_union_left _ (value_mem_sample (by omega))))

theorem only_block {c t : ℕ} (hct : c < t) {B : Groups} (hc : (play rule a c).newBlock = some B)
    {x : ℕ} (hx : x ∈ B.flatten) {H : Groups} (hH : H ∈ (run rule a t).blocks) (hy : x ∈ H.flatten) :
    H = B := by
  induction t,hct using Nat.le_induction with
  | base =>
    rw [blocks_step,hc] at hH
    rcases List.mem_cons.mp hH with h | h
    · exact h
    · exact ((created_eligible rule a hc hx).2 (Finset.mem_union_right _ (mem_reserved h hy))).elim
  | succ t ht ih =>
    rw [blocks_step] at hH
    rcases List.mem_append.mp hH with h | h
    · have he : (play rule a t).newBlock = some H := by simpa using h
      exact ((created_eligible rule a he hy).2 (Finset.mem_union_right _
        (mem_reserved (mem_after_creation rule a ht hc) hx))).elim
    · exact ih h

private theorem find_flat {L : List (List ℕ)} (G : List ℕ) (p : ℕ → Bool)
    (hall : ∀ H ∈ L, H = G) : L.flatten.find? p = if L = [] then none else G.find? p := by
  induction L with
  | nil => simp
  | cons H L ih =>
    have he := hall H (by simp)
    subst H
    simp only [List.flatten_cons,List.find?_append,List.cons_ne_nil,if_false]
    rw [ih (fun H h => hall _ (List.mem_cons_of_mem _ h))]
    cases h : G.find? p <;> simp

/-- When the input hits a group of a created partition, the first unannounced
entry of its own priority list is exactly the old-block reply. -/
theorem reply_in_group_banned (ban : Finset ℕ) {c t : ℕ} {B : Groups} {G : List ℕ}
    (hc : (play rule a c).newBlock = some B) (hG : G ∈ B) (hx : a t ∈ G)
    (hunique : ∀ H ∈ B, a t ∈ H → H = G) :
    let old := run rule a t
    reply old.blocks (a t) ban = G.find? (fun y => y ∉ ban) := by
  let bs := (run rule a t).blocks
  let L := bs.flatten.filter (fun g => a t ∈ g)
  have hflat := List.mem_flatten.mpr ⟨G,hG,hx⟩
  have hct := observed_after_creation rule a hc hflat
  have hmem : G ∈ L := List.mem_filter.mpr ⟨List.mem_flatten.mpr
    ⟨B,mem_after_creation rule a hct hc,hG⟩,by simpa using hx⟩
  have hall (H : List ℕ) (hH : H ∈ L) : H = G := by
    obtain ⟨hbs,hh⟩ := List.mem_filter.mp hH
    have hh' : a t ∈ H := by simpa using hh
    obtain ⟨D,hD,hd⟩ := List.mem_flatten.mp hbs
    have hDB := only_block rule a hct hc hflat hD (List.mem_flatten.mpr ⟨H,hd,hh'⟩)
    exact hunique H (hDB ▸ hd) hh'
  change L.flatten.find? _ = _
  rw [find_flat G _ hall,if_neg (List.ne_nil_of_mem hmem)]

theorem reply_in_group {c t : ℕ} {B : Groups} {G : List ℕ}
    (hc : (play rule a c).newBlock = some B) (hG : G ∈ B) (hx : a t ∈ G)
    (hunique : ∀ H ∈ B, a t ∈ H → H = G) :
    let old := run rule a t
    let banned := sample a (t+1) ∪ old.used
    reply old.blocks (a t) banned = G.find? (fun y => y ∉ banned) := reply_in_group_banned rule a _ hc hG hx hunique

theorem output_of_reply {t y : ℕ}
    (h : reply (run rule a t).blocks (a t) (sample a (t+1) ∪ (run rule a t).used) = some y) :
    output rule a t = y := by simp [output,play,move,h]

end GenLimit.DenseGeneration.Blocks
