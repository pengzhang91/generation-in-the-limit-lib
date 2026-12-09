import GenLimit.FiniteWitness.Width.CoverConditions

/-!
# Finite unions of EUC classes

Theorem 42 of Li--Raman--Tewari: a finite union of classes with eventually unbounded closure
(EUC) is generatable in the limit. An anchor of a piece is a finite set with infinite closure in
that piece. The generator reads only the input set: for each piece it takes the closure of the
least-code anchor inside the sample, scores it by the least code of an unobserved element, and
outputs an unobserved element of a top-scoring closure.

Fix a target `L` in some piece. Once the sample contains, for each piece, the least-code anchor
inside `L`, every piece uses that anchor. A piece whose anchor closure leaves `L` contains a
fixed point outside `L`, so its score never exceeds that point's code. The target's anchor
closure lies in `L`, and its score exceeds all these codes once its low-code elements have been
observed; so the top-scoring closure lies in `L`.
-/

namespace GenLimit.FiniteWitness

open Encodable

variable {α : Type*}

namespace FiniteEUCUnion

/-- Finite subsets of `A` with infinite closure in `K`. -/
def anchors (K : Set (Set α)) (A : Set α) : Set (Finset α) :=
  {F | (↑F : Set α) ⊆ A ∧ (positiveClosure K F).Infinite}

theorem anchors_mono {K : Set (Set α)} {A B : Set α} (hAB : A ⊆ B) :
    anchors K A ⊆ anchors K B :=
  fun _ hF => ⟨hF.1.trans hAB, hF.2⟩

variable [Encodable α]

/-- The closure in `K` of the least-code anchor inside `A`; empty when there is none. -/
noncomputable def anchorClosure (K : Set (Set α)) (A : Set α) : Set α := by
  classical
  exact if h : ∃ F, F ∈ anchors K A then
    positiveClosure K (leastCode (fun F => F ∈ anchors K A) h) else ∅

theorem anchorClosure_of_exists {K : Set (Set α)} {A : Set α} (h : ∃ F, F ∈ anchors K A) :
    anchorClosure K A = positiveClosure K (leastCode (fun F => F ∈ anchors K A) h) := by
  unfold anchorClosure
  exact dif_pos h

theorem anchorClosure_of_not_exists {K : Set (Set α)} {A : Set α}
    (h : ¬ ∃ F, F ∈ anchors K A) : anchorClosure K A = ∅ := by
  unfold anchorClosure
  exact dif_neg h

/-- The least-code anchor of `B` stays least in any `A ⊆ B` that contains it. -/
theorem anchorClosure_eq_of_subset {K : Set (Set α)} {A B : Set α} (hAB : A ⊆ B)
    (hB : ∃ F, F ∈ anchors K B)
    (hA : (↑(leastCode (fun F => F ∈ anchors K B) hB) : Set α) ⊆ A) :
    anchorClosure K A = positiveClosure K (leastCode (fun F => F ∈ anchors K B) hB) := by
  have hmem : leastCode (fun F => F ∈ anchors K B) hB ∈ anchors K A :=
    ⟨hA, (leastCode_spec _ hB).2⟩
  have hA' : ∃ F, F ∈ anchors K A := ⟨_, hmem⟩
  rw [anchorClosure_of_exists hA']
  congr 1
  apply encode_injective
  exact le_antisymm (leastCode_le _ hA' hmem)
    (leastCode_le _ hB (anchors_mono hAB (leastCode_spec _ hA')))

/-- A set with an anchor has one that is used by every sample between it and the set. -/
theorem exists_stable_anchor {K : Set (Set α)} {L : Set α} (hB : ∃ F, F ∈ anchors K L) :
    ∃ G ∈ anchors K L, ∀ S : Finset α, G ⊆ S → (↑S : Set α) ⊆ L →
      anchorClosure K ↑S = positiveClosure K G :=
  ⟨_, leastCode_spec _ hB, fun _ hGS hSL =>
    anchorClosure_eq_of_subset hSL hB (Finset.coe_subset.mpr hGS)⟩

/-- The least code of an element of `Z` outside `S`; zero when `Z ⊆ S`. -/
noncomputable def score (Z : Set α) (S : Finset α) : ℕ :=
  sInf (encode '' (Z \ ↑S))

theorem score_le {Z : Set α} {S : Finset α} {x : α} (hx : x ∈ Z) (hxS : x ∉ S) :
    score Z S ≤ encode x :=
  Nat.sInf_le ⟨x, ⟨hx, hxS⟩, rfl⟩

theorem exists_encode_eq_score {Z : Set α} {S : Finset α} (h : (Z \ ↑S).Nonempty) :
    ∃ x ∈ Z, x ∉ S ∧ encode x = score Z S := by
  obtain ⟨x, ⟨hx, hxS⟩, hcode⟩ := Nat.sInf_mem (h.image encode)
  exact ⟨x, hx, hxS, hcode⟩

/-- Among finitely many sets with an unobserved element, pick one of maximal score and output
an unobserved element of it. -/
theorem exists_selector [Nonempty α] {ι : Type*} [Finite ι] (Z : ι → Finset α → Set α) :
    ∃ g : Finset α → α, ∀ S c, (Z c S \ ↑S).Nonempty →
      ∃ i, score (Z c S) S ≤ score (Z i S) S ∧ g S ∈ Z i S ∧ g S ∉ S := by
  have h : ∀ S : Finset α, ∃ x : α, ∀ c, (Z c S \ ↑S).Nonempty →
      ∃ i, score (Z c S) S ≤ score (Z i S) S ∧ x ∈ Z i S ∧ x ∉ S := by
    intro S
    by_cases hS : ∃ c, (Z c S \ ↑S).Nonempty
    · obtain ⟨i, ⟨x, hxZ, hxS⟩, hmax⟩ := Set.exists_max_image {i | (Z i S \ ↑S).Nonempty}
        (fun i => score (Z i S) S) (Set.toFinite _) hS
      exact ⟨x, fun c hc => ⟨i, hmax c hc, hxZ, hxS⟩⟩
    · exact ⟨Classical.arbitrary α, fun c hc => absurd ⟨c, hc⟩ hS⟩
  choose g hg using h
  exact ⟨g, hg⟩

/-- Once enough of `L` is observed, a piece either has its anchor closure inside `L` or scores
below every unobserved element of a fixed `Z ⊆ L`. -/
theorem piece_eventually_harmless (K : Set (Set α)) {L Z : Set α} (hZL : Z ⊆ L) :
    ∃ W : Finset α, (↑W : Set α) ⊆ L ∧ ∀ S : Finset α, W ⊆ S → (↑S : Set α) ⊆ L →
      anchorClosure K ↑S ⊆ L ∨ ∀ x ∈ Z, x ∉ S → score (anchorClosure K ↑S) S < encode x := by
  classical
  by_cases hB : ∃ F, F ∈ anchors K L
  · obtain ⟨G, hG, hstab⟩ := exists_stable_anchor hB
    by_cases hgood : positiveClosure K G ⊆ L
    · refine ⟨G, hG.1, fun S hGS hSL => Or.inl ?_⟩
      rw [hstab S hGS hSL]
      exact hgood
    · obtain ⟨b, hb, hbL⟩ := Set.not_subset.mp hgood
      refine ⟨G ∪ (belowCodes α (encode b + 1)).filter (· ∈ Z), ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hx | hx
        · exact hG.1 hx
        · exact hZL (Finset.mem_filter.mp hx).2
      · intro S hWS hSL
        right
        intro x hxZ hxS
        rw [hstab S (Finset.union_subset_left hWS) hSL]
        have h1 := score_le (S := S) hb (fun h => hbL (hSL h))
        have h2 : encode b < encode x := by
          by_contra hle
          exact hxS (Finset.union_subset_right hWS (Finset.mem_filter.mpr
            ⟨mem_belowCodes.mpr (by omega), hxZ⟩))
        omega
  · refine ⟨∅, by simp, fun S _ hSL => Or.inl ?_⟩
    rw [anchorClosure_of_not_exists (fun ⟨F, hF⟩ => hB ⟨F, anchors_mono hSL hF⟩)]
    exact Set.empty_subset L

end FiniteEUCUnion

open FiniteEUCUnion

/-- Every member of a finite union of EUC classes is infinite. -/
theorem IsFiniteEUCUnion.uus {H : Set (Set α)} (h : IsFiniteEUCUnion H) : Generic.UUS H := by
  obtain ⟨k, K, hcover, hEUC⟩ := h
  intro L hL
  rw [hcover] at hL
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hL
  exact euc_uus (hEUC i) L hi

/-- One input-set generator locks on every member of a finite union of EUC classes.
`Nonempty α` is needed: the empty class is such a union, yet over an empty type there is no
function `Finset α → α`. -/
theorem IsFiniteEUCUnion.locks [Countable α] [Nonempty α] {H : Set (Set α)}
    (h : IsFiniteEUCUnion H) : ∃ g : Finset α → α, ∀ L, L ∈ H → Locks g L := by
  classical
  letI : Encodable α := Encodable.ofCountable α
  obtain ⟨k, K, hcover, hEUC⟩ := h
  obtain ⟨g, hg⟩ := exists_selector fun i (S : Finset α) => anchorClosure (K i) ↑S
  refine ⟨g, fun L hL => ?_⟩
  rw [hcover] at hL
  obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hL
  obtain ⟨F, hFL, hFinf⟩ := hEUC c L hc
  obtain ⟨G, hG, hstab⟩ := exists_stable_anchor (K := K c) ⟨F, hFL, hFinf⟩
  have hZL : positiveClosure (K c) G ⊆ L := fun x hx => hx L hc hG.1
  choose W hWL hW using fun i => piece_eventually_harmless (K i) hZL
  refine ⟨G ∪ Finset.univ.biUnion W, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hx | hx
    · exact hG.1 hx
    · obtain ⟨i, -, hxi⟩ := Finset.mem_biUnion.mp hx
      exact hWL i hxi
  · intro S hTS hSL
    have hcS := hstab S (Finset.union_subset_left hTS) hSL
    have hne : (anchorClosure (K c) ↑S \ ↑S).Nonempty := by
      rw [hcS]
      obtain ⟨x, hx, hxS⟩ := hG.2.exists_notMem_finset S
      exact ⟨x, hx, hxS⟩
    obtain ⟨i, hscore, hgZ, hgS⟩ := hg S c hne
    have hWS : W i ⊆ S := fun x hx => hTS (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩))
    rcases hW i S hWS hSL with hgood | hbad
    · exact ⟨hgood hgZ, hgS⟩
    · rw [hcS] at hne hscore
      obtain ⟨x, hx, hxS, hcode⟩ := exists_encode_eq_score hne
      have := hbad x hx hxS
      omega

/-- The finite-witness condition for a finite union of EUC classes; over an empty type the
class itself is empty. -/
theorem IsFiniteEUCUnion.hasFiniteWitnesses [Countable α] {H : Set (Set α)}
    (h : IsFiniteEUCUnion H) : HasFiniteWitnesses H := by
  rcases isEmpty_or_nonempty α with hα | hα
  · refine ⟨fun _ => ∅, fun L _ => by simp, fun S hS => ?_⟩
    obtain ⟨L, hL, -⟩ := hS
    obtain ⟨x, -⟩ := (h.uus L hL).nonempty
    exact isEmptyElim x
  · exact locks_imply_finiteWitnesses h.locks

/-- Theorem 42 of Li--Raman--Tewari. -/
theorem IsFiniteEUCUnion.generatable [Countable α] [Infinite α] {H : Set (Set α)}
    (h : IsFiniteEUCUnion H) : Generic.GeneratableInLimit H :=
  (ordinary_iff_finiteWitnesses H h.uus).mpr h.hasFiniteWitnesses

end GenLimit.FiniteWitness
