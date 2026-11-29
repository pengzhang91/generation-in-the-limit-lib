import GenLimit.Paper39_DenseGeneration.MultiOrder.Heads
import GenLimit.Paper39_DenseGeneration.Blocks.Ownership

/-!
# Paired and grouped multi-order machines

The fixed and variable paired machines use the union of the order heads,
one padding element if needed, and the balanced pairing from Theorem 2.5.
Appendix E uses the same construction with its specified head and group
sizes, and an independent priority permutation can be supplied for every
group. Validity holds for every realization of these permutations.
-/

namespace GenLimit.DenseGeneration.MultiOrder

open Blocks Filter
open scoped Classical

variable {k : ℕ}

abbrev Priorities := (r : ℕ) → (G : Finset ℕ) → Equiv.Perm (Fin G.card)

noncomputable def groupOrder (G : Finset ℕ) (π : Equiv.Perm (Fin G.card)) : List ℕ :=
  List.ofFn (fun i => ((G.orderIsoOfFin rfl) (π i)).val)

theorem mem_groupOrder (G : Finset ℕ) (π : Equiv.Perm (Fin G.card)) (x : ℕ) :
    x ∈ groupOrder G π ↔ x ∈ G := by
  rw [groupOrder,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩
    exact ((G.orderIsoOfFin rfl) (π i)).property
  · intro hx
    refine ⟨π.symm ((G.orderIsoOfFin rfl).symm ⟨x,hx⟩),?_⟩
    simp

theorem groupOrder_nodup (G : Finset ℕ) (π : Equiv.Perm (Fin G.card)) :
    (groupOrder G π).Nodup := by
  apply List.nodup_ofFn_ofInjective
  exact Subtype.val_injective.comp ((G.orderIsoOfFin rfl).injective.comp π.injective)

private noncomputable def partsStartingWith {S : Finset ℕ} (P : Finpartition S) (G : Finset ℕ) : List (Finset ℕ) :=
  G :: (P.parts.erase G).toList

private theorem mem_partsStartingWith {S G H : Finset ℕ} {P : Finpartition S} (hG : G ∈ P.parts) :
    H ∈ partsStartingWith P G ↔ H ∈ P.parts := by
  simp only [partsStartingWith,List.mem_cons,Finset.mem_toList,Finset.mem_erase]
  by_cases he : H = G <;> simp [he,hG]

/-- The group containing the first-order minimum is indexed first. Group
labels are arbitrary in the source. Paired creation announces that minimum;
grouped creation announces the first priority in group one. -/
private noncomputable def arrange (F : Language) (banned S : Finset ℕ)
    (hS : (S : Set ℕ) ⊆ F \ (banned : Set ℕ)) (P : Finpartition S)
    (x : ℕ) (hx : x ∈ S) (π : (G : Finset ℕ) → Equiv.Perm (Fin G.card)) (paired : Bool) :
    Reservation F banned := by
  classical
  let G := P.part x
  have hG : G ∈ P.parts := P.part_mem.mpr hx
  have hpos : 0 < G.card := Finset.card_pos.mpr (P.nonempty_of_mem_parts hG)
  let first := if paired then x else ((G.orderIsoOfFin rfl) (π G ⟨0,hpos⟩)).val
  let groups := (partsStartingWith P G).map fun H => groupOrder H (π H)
  have hgroup : first ∈ G := by
    dsimp only [first]
    split
    · exact P.mem_part hx
    · exact ((G.orderIsoOfFin rfl) (π G ⟨0,hpos⟩)).property
  refine ⟨groups,first,?_,?_⟩
  · apply List.mem_flatten.mpr ⟨groupOrder G (π G),?_,(mem_groupOrder _ _ _).mpr hgroup⟩
    exact List.mem_map.mpr ⟨G,(mem_partsStartingWith hG).mpr hG,rfl⟩
  · intro y hy
    obtain ⟨L,hL,hy⟩ := List.mem_flatten.mp hy
    obtain ⟨H,hH,rfl⟩ := List.mem_map.mp hL
    exact hS (P.subset ((mem_partsStartingWith hG).mp hH) ((mem_groupOrder _ _ _).mp hy))

private theorem arrange_groups (F : Language) (banned S : Finset ℕ)
    (hS : (S : Set ℕ) ⊆ F \ (banned : Set ℕ)) (P : Finpartition S)
    (x : ℕ) (hx : x ∈ S) (π : (G : Finset ℕ) → Equiv.Perm (Fin G.card)) (paired : Bool) (L : List ℕ) :
    L ∈ (arrange F banned S hS P x hx π paired).groups ↔
      ∃ G ∈ P.parts, groupOrder G (π G) = L := by
  unfold arrange
  dsimp only
  simp only [List.mem_map,mem_partsStartingWith (P.part_mem.mpr hx)]

noncomputable def makeRule (O : OracleFamily) (orders : Fin (k+1) → Equiv.Perm ℕ)
    (sizes : ℕ → ℕ × ℕ) (hsizes : ∀ m, 0 < m → 0 < (sizes m).1 ∧ 0 < (sizes m).2)
    (π : Priorities) (paired : Bool) : Rule O := by
  intro r f banned
  let F := O.language f
  let A := F \ (banned : Set ℕ)
  have hA : A.Infinite := (O.infinite' f).diff banned.finite_toSet
  let m := leastRank orders F A
  let b := (sizes m).1
  let s := (sizes m).2
  have hz := hsizes m (leastRank_pos orders F A)
  exact arrange F banned (padded orders A b s) (padded_subset orders hA b s)
    (partition orders hA hz.1 hz.2) (orderedAt (orders 0) A 0) (first_mem_padded orders A hz.1 s) (π r) paired

/-- With the discrete history fixed, only the priorities of the finitely
many parts of its partition can affect the reservation. -/
theorem makeRule_local (O : OracleFamily) (orders : Fin (k+1) → Equiv.Perm ℕ)
    (sizes : ℕ → ℕ × ℕ) (hs : ∀ m, 0 < m → 0 < (sizes m).1 ∧ 0 < (sizes m).2)
    (paired : Bool) (r f : ℕ) (ban : Finset ℕ) :
    let F := O.language f
    let A := F \ (ban : Set ℕ)
    let m := leastRank orders F A
    let hA := (O.infinite' f).diff ban.finite_toSet
    let P := partition orders hA (hs m (leastRank_pos orders F A)).1 (hs m (leastRank_pos orders F A)).2
    ∀ π π' : Priorities, (∀ G ∈ P.parts, π r G = π' r G) →
      makeRule O orders sizes hs π paired r f ban = makeRule O orders sizes hs π' paired r f ban := by
  intro F A m hA P π π' he
  let x := orderedAt (orders 0) A 0
  let G := P.part x
  have hG : G ∈ P.parts := P.part_mem.mpr (first_mem_padded orders A (hs m (leastRank_pos orders F A)).1 _)
  have hg := List.map_congr_left (l := partsStartingWith P G)
    (fun H hH => congrArg (groupOrder H) (he H ((mem_partsStartingWith hG).mp hH)))
  have hfirst := he G hG
  unfold makeRule arrange
  dsimp only
  congr 1
  dsimp only [G,x,P,A,F,m] at hfirst
  rw [hfirst]

theorem makeRule_groups (O : OracleFamily) (orders : Fin (k+1) → Equiv.Perm ℕ)
    (sizes : ℕ → ℕ × ℕ) (hs : ∀ m, 0 < m → 0 < (sizes m).1 ∧ 0 < (sizes m).2)
    (π : Priorities) (paired : Bool) (r f : ℕ) (ban : Finset ℕ) :
    let F := O.language f
    let A := F \ (ban : Set ℕ)
    let m := leastRank orders F A
    let P := partition orders ((O.infinite' f).diff ban.finite_toSet)
      (hs m (leastRank_pos orders F A)).1 (hs m (leastRank_pos orders F A)).2
    ∀ L, L ∈ (makeRule O orders sizes hs π paired r f ban).groups ↔
      ∃ G ∈ P.parts, groupOrder G (π r G) = L := by
  intro F A m P L
  let sz := sizes m
  have hA : A.Infinite := (O.infinite' f).diff ban.finite_toSet
  exact arrange_groups F ban (padded orders A sz.1 sz.2) (padded_subset orders hA sz.1 sz.2)
    P (orderedAt (orders 0) A 0) (first_mem_padded orders A (hs m (leastRank_pos orders F A)).1 sz.2) (π r) paired L

/-- The union of all the groups actually recorded at a creation is the
padded union of order heads from its eligible focus. -/
theorem blockSet_makeRule {O : OracleFamily} (orders : Fin (k+1) → Equiv.Perm ℕ)
    (sizes : ℕ → ℕ × ℕ) (hsizes : ∀ m, 0 < m → 0 < (sizes m).1 ∧ 0 < (sizes m).2)
    (π : Priorities) (paired : Bool) (a : ℕ → ℕ) (c : ℕ)
    (hc : tick (makeRule O orders sizes hsizes π paired) a c = true) :
    let rule := makeRule O orders sizes hsizes π paired
    let A := eligibleAt rule a c
    let F := O.language (decision rule a c).focus
    let sz := sizes (leastRank orders F A)
    blockSet rule a c = padded orders A sz.1 sz.2 := by
  intro rule A F sz
  obtain ⟨B,hB⟩ := Option.isSome_iff_exists.mp hc
  change (play rule a c).newBlock = some B at hB
  have hA := eligibleAt_infinite rule a c
  have hz := hsizes _ (leastRank_pos orders F A)
  let P := partition orders hA hz.1 hz.2
  have hgroups (L : List ℕ) : L ∈ B ↔ ∃ G ∈ P.parts, groupOrder G (π (run rule a c).blocks.length G) = L := by
    rw [(created_eq rule a hB).1]
    exact arrange_groups F (bannedAt rule a c) _ (padded_subset orders hA sz.1 sz.2) P
      _ (first_mem_padded orders A hz.1 sz.2) _ paired L
  ext x
  simp only [blockSet,hB,List.mem_toFinset,List.mem_flatten]
  constructor
  · rintro ⟨L,hL,hx⟩
    obtain ⟨G,hG,rfl⟩ := (hgroups L).mp hL
    exact P.subset hG ((mem_groupOrder _ _ _).mp hx)
  · intro hx
    obtain ⟨G,hG,hxG⟩ := P.exists_mem hx
    exact ⟨_,(hgroups _).mpr ⟨G,hG,rfl⟩,(mem_groupOrder _ _ _).mpr hxG⟩

noncomputable def pairedRule (O : OracleFamily) (orders : Fin (k+1) → Equiv.Perm ℕ)
    (width : ℕ → ℕ) (hw : ∀ m, 0 < m → 0 < width m) : Rule O :=
  makeRule O orders (fun m => (width m,2)) (fun m hm => ⟨hw m hm,show 0 < 2 by decide⟩)
    (fun _ _ => Equiv.refl _) true

noncomputable def fixedPairedRule (O : OracleFamily) (orders : Fin (k+1) → Equiv.Perm ℕ)
    (b : ℕ) (hb : 0 < b) : Rule O :=
  pairedRule O orders (fun _ => b) (fun _ _ => hb)

noncomputable def variableWidth (m : ℕ) : ℕ := ⌈Real.sqrt m⌉₊

theorem variableWidth_pos (m : ℕ) (hm : 0 < m) : 0 < variableWidth m :=
  Nat.ceil_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hm))

noncomputable def variablePairedRule (O : OracleFamily) (orders : Fin (k+1) → Equiv.Perm ℕ) : Rule O :=
  pairedRule O orders variableWidth variableWidth_pos

/-- The recorded groups of a creation are precisely the actual partition parts. -/
theorem paired_creation {O : OracleFamily} (orders : Fin (k+1) → Equiv.Perm ℕ)
    (w : ℕ → ℕ) (hw : ∀ m, 0 < m → 0 < w m) (a : ℕ → ℕ) (c : ℕ) {B : Groups}
    (hB : (play (pairedRule O orders w hw) a c).newBlock = some B) :
    let rule := pairedRule O orders w hw
    let A := eligibleAt rule a c
    let F := O.language (decision rule a c).focus
    let b := w (leastRank orders F A)
    let P := partition orders (eligibleAt_infinite rule a c)
      (b := b) (hw _ (leastRank_pos orders F A)) (s := 2) (by decide)
    ∀ L, L ∈ B ↔ ∃ G ∈ P.parts, groupOrder G (Equiv.refl _) = L := by
  intro rule A F b P L
  rw [(created_eq rule a hB).1]
  exact arrange_groups F (bannedAt rule a c) (padded orders A b 2)
    (padded_subset orders (eligibleAt_infinite rule a c) b 2) P (orderedAt (orders 0) A 0)
    (first_mem_padded orders A (hw _ (leastRank_pos orders F A)) 2) (fun _ => Equiv.refl _) true L

noncomputable def groupedSizes (m : ℕ) : ℕ × ℕ :=
  (⌈(m : ℝ)^(2/3 : ℝ)⌉₊, ⌈(m : ℝ)^(1/3 : ℝ)⌉₊)

theorem groupedSizes_pos (m : ℕ) (hm : 0 < m) : 0 < (groupedSizes m).1 ∧ 0 < (groupedSizes m).2 :=
  ⟨Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hm) _),
   Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hm) _)⟩

noncomputable def groupedRule (O : OracleFamily) (orders : Fin (k+1) → Equiv.Perm ℕ)
    (π : Priorities) : Rule O :=
  makeRule O orders groupedSizes groupedSizes_pos π false

/-- The conclusion in the validity lemmas includes output novelty and freshness
relative to every observation through the current round. -/
def ValidRun (out a : ℕ → ℕ) (K : Language) : Prop :=
  (∀ᶠ t in atTop, out t ∈ K) ∧
  ∀ t, (∀ s ≤ t, a s ≠ out t) ∧ (∀ s < t, out s ≠ out t)

theorem lemma_5_4 (O : OracleFamily) (orders : Fin (k+1) → Equiv.Perm ℕ) (b : ℕ) (hb : 0 < b)
    {a : ℕ → ℕ} {z : ℕ} (hp : Presents a (O.language z)) :
    ValidRun (Blocks.output (fixedPairedRule O orders b hb) a) a (O.language z) :=
  validity _ _ hp

theorem lemma_D_1 (O : OracleFamily) (orders : Fin (k+1) → Equiv.Perm ℕ)
    {a : ℕ → ℕ} {z : ℕ} (hp : Presents a (O.language z)) :
    ValidRun (Blocks.output (variablePairedRule O orders) a) a (O.language z) :=
  validity _ _ hp

theorem lemma_E_1 (O : OracleFamily) (orders : Fin (k+1) → Equiv.Perm ℕ) (π : Priorities)
    {a : ℕ → ℕ} {z : ℕ} (hp : Presents a (O.language z)) :
    ValidRun (Blocks.output (groupedRule O orders π) a) a (O.language z) :=
  validity _ _ hp

end GenLimit.DenseGeneration.MultiOrder
