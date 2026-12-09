import GenLimit.Paper37_GloballyConsistentColoring.Definitions
import GenLimit.Support.AlmostDisjointFamily
import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Paper 37 proofs: the transfinite recursion of Theorem 5 (pp. 12–13)

Instead of an initial ordinal `κ` and a bijection `κ → C`, we use a well-order
`r` on `Set ℕ` of order type `ord #(Set ℕ)` (`Cardinal.ord_eq`). Every initial
segment `{b | r b a}` then has cardinality `< 𝔠` (`Cardinal.card_typein_lt`).
The recursion is `WellFounded.fix` for `r`:

* `J_a` is a member of the almost-disjoint family `M_a` of equation (2)
  (`GenLimit.Support.AlmostDisjoint.exists_family`) that is not forbidden by
  any earlier
  `b` (`Forbidden`, Cases 1 and 2 of the paper).
* Each earlier `b` forbids at most one member (`forbiddenBy_unique`).
* The family is indexed injectively by `ℕ → Bool`, a set of size
  `𝔠 > #{b | r b a}`, so some member is allowed (`exists_not_forbidden`).

Finite sets take part in the well-order but are never forbidding: their
`M_a` is empty and they get `J_a = ∅`.
-/

namespace GenLimit.GloballyConsistentColoring

namespace RedSets

open Cardinal

/-- The almost-disjoint family `M_L`, chosen once for every infinite `L`
(the constant family `∅` for finite `L`). -/
noncomputable def adFam (L : Set ℕ) : (ℕ → Bool) → Set ℕ := by
  classical
  exact if h : L.Infinite then
      Classical.choose (GenLimit.Support.AlmostDisjoint.exists_family L h)
    else fun _ => ∅

theorem adFam_spec {L : Set ℕ} (hL : L.Infinite) :
    Function.Injective (adFam L) ∧ (∀ r, adFam L r ⊆ L ∧ (adFam L r).Infinite) ∧
      ∀ r s, r ≠ s → (adFam L r ∩ adFam L s).Finite := by
  classical
  unfold adFam
  rw [dif_pos hL]
  exact Classical.choose_spec (GenLimit.Support.AlmostDisjoint.exists_family L hL)

theorem adFam_subset (L : Set ℕ) (r : ℕ → Bool) : adFam L r ⊆ L := by
  classical
  by_cases hL : L.Infinite
  · exact ((adFam_spec hL).2.1 r).1
  · unfold adFam
    rw [dif_neg hL]
    exact Set.empty_subset L

/-- Cases 1 and 2 of the recursion: the candidate `X` for `J_a` is forbidden by
the earlier infinite language `b` with red set `J_b`. -/
def ForbiddenBy (a b Jb X : Set ℕ) : Prop :=
  b.Infinite ∧ ((b ⊂ a ∧ Jb.Infinite ∧ X ∩ b = Jb) ∨ (a ⊂ b ∧ Jb ∩ a = X))

/-- `X` is forbidden by some `b` earlier than `a` in the well-order `r`, given
the red sets `prev b` already chosen. -/
def Forbidden (r : Set ℕ → Set ℕ → Prop) (a : Set ℕ) (prev : ∀ b, r b a → Set ℕ)
    (X : Set ℕ) : Prop :=
  ∃ b, ∃ hb : r b a, ForbiddenBy a b (prev b hb) X

/-- One step of the recursion: an allowed member of `M_a`, if there is one. -/
noncomputable def redStep (r : Set ℕ → Set ℕ → Prop) (a : Set ℕ) (prev : ∀ b, r b a → Set ℕ) :
    Set ℕ := by
  classical
  exact if h : ∃ s, ¬ Forbidden r a prev (adFam a s) then adFam a (Classical.choose h) else ∅

/-- The red sets `J_L`, by well-founded recursion along `r`. -/
noncomputable def redSets (r : Set ℕ → Set ℕ → Prop) [IsWellOrder (Set ℕ) r] :
    Set ℕ → Set ℕ :=
  (IsWellFounded.wf : WellFounded r).fix (redStep r)

theorem redSets_eq (r : Set ℕ → Set ℕ → Prop) [IsWellOrder (Set ℕ) r] (a : Set ℕ) :
    redSets r a = redStep r a (fun b _ => redSets r b) :=
  WellFounded.fix_eq _ _ _

/-- One earlier language forbids at most one member of `M_a` (Cases 1 and 2:
`|F_{α,β}| ≤ 1`). -/
theorem forbiddenBy_unique {a b Jb : Set ℕ} (ha : a.Infinite) {s s' : ℕ → Bool}
    (h : ForbiddenBy a b Jb (adFam a s)) (h' : ForbiddenBy a b Jb (adFam a s')) : s = s' := by
  obtain ⟨hinj, -, hfin⟩ := adFam_spec ha
  by_contra hne
  obtain ⟨-, h1 | h1⟩ := h <;> obtain ⟨-, h2 | h2⟩ := h'
  · -- Case 1 twice: `J_b ⊆ X ∩ X'`, infinite, against almost-disjointness
    obtain ⟨-, hJinf, hX⟩ := h1
    obtain ⟨-, -, hX'⟩ := h2
    apply hJinf
    refine (hfin s s' hne).subset fun z hz => ⟨?_, ?_⟩
    · rw [← hX] at hz
      exact hz.1
    · rw [← hX'] at hz
      exact hz.1
  · exact absurd h2.1 (ssubset_asymm h1.1)
  · exact absurd h2.1 (ssubset_asymm h1.1)
  · -- Case 2 twice: `X = J_b ∩ a = X'`
    exact hne (hinj (h1.2.symm.trans h2.2))

/-- Fewer than `𝔠` earlier languages cannot forbid every member of `M_a`
(`|F_α| ≤ |α| < 𝔠 = |M_α|`). -/
theorem exists_not_forbidden (r : Set ℕ → Set ℕ → Prop) [IsWellOrder (Set ℕ) r]
    (hr : (#(Set ℕ)).ord = Ordinal.type r) {a : Set ℕ} (ha : a.Infinite)
    (prev : ∀ b, r b a → Set ℕ) : ∃ s, ¬ Forbidden r a prev (adFam a s) := by
  classical
  by_contra hall
  push_neg at hall
  choose b hb hB using hall
  -- each forbidden index `s` is charged to its forbidding language `b s`, injectively
  let g : (ℕ → Bool) → {y // r y a} := fun s => ⟨b s, hb s⟩
  have ginj : Function.Injective g := by
    intro s s' hss'
    have hbb : b s = b s' := congrArg Subtype.val hss'
    have hprev : ∀ (y₁ y₂ : Set ℕ) (h₁ : r y₁ a) (h₂ : r y₂ a), y₁ = y₂ →
        prev y₁ h₁ = prev y₂ h₂ := by
      rintro y₁ y₂ h₁ h₂ rfl
      rfl
    have h1 := hB s
    rw [hprev _ _ (hb s) (hb s') hbb, hbb] at h1
    exact forbiddenBy_unique ha h1 (hB s')
  have h1 : #(ℕ → Bool) ≤ #{y // r y a} := Cardinal.mk_le_of_injective ginj
  have h2 : #{y // r y a} < #(Set ℕ) := by
    rw [Ordinal.card_typein]
    exact Cardinal.card_typein_lt r a hr
  have h3 : #(Set ℕ) = #(ℕ → Bool) :=
    Cardinal.mk_congr (Equiv.arrowCongr (Equiv.refl ℕ) Equiv.propEquivBool : Set ℕ ≃ (ℕ → Bool))
  exact absurd (h1.trans_lt (h2.trans_eq h3)) (lt_irrefl _)

theorem redSets_spec (r : Set ℕ → Set ℕ → Prop) [IsWellOrder (Set ℕ) r]
    (hr : (#(Set ℕ)).ord = Ordinal.type r) {a : Set ℕ} (ha : a.Infinite) :
    ∃ s, redSets r a = adFam a s ∧ ¬ Forbidden r a (fun b _ => redSets r b) (adFam a s) := by
  classical
  rw [redSets_eq]
  unfold redStep
  have hex := exists_not_forbidden r hr ha (fun b _ => redSets r b)
  rw [dif_pos hex]
  exact ⟨_, rfl, Classical.choose_spec hex⟩

theorem redSets_subset (r : Set ℕ → Set ℕ → Prop) [IsWellOrder (Set ℕ) r] (a : Set ℕ) :
    redSets r a ⊆ a := by
  classical
  rw [redSets_eq]
  unfold redStep
  split
  · exact adFam_subset a _
  · exact Set.empty_subset a

theorem redSets_infinite (r : Set ℕ → Set ℕ → Prop) [IsWellOrder (Set ℕ) r]
    (hr : (#(Set ℕ)).ord = Ordinal.type r) {a : Set ℕ} (ha : a.Infinite) :
    (redSets r a).Infinite := by
  obtain ⟨s, hs, -⟩ := redSets_spec r hr ha
  rw [hs]
  exact ((adFam_spec ha).2.1 s).2

/-- The combined invariant of the recursion: for `L' ⊊ L` infinite,
`J_L ∩ L' ≠ J_{L'}` (Case 1 if `L'` comes first in `r`, Case 2 otherwise). -/
theorem redSets_distinguish (r : Set ℕ → Set ℕ → Prop) [IsWellOrder (Set ℕ) r]
    (hr : (#(Set ℕ)).ord = Ordinal.type r) {L L' : Set ℕ} (hL : L.Infinite)
    (hL' : L'.Infinite) (hss : L' ⊂ L) : redSets r L ∩ L' ≠ redSets r L' := by
  intro heq
  rcases trichotomous_of r L' L with hlt | heql | hgt
  · obtain ⟨s, hs, hnf⟩ := redSets_spec r hr hL
    exact hnf ⟨L', hlt, hL', Or.inl ⟨hss, redSets_infinite r hr hL', hs ▸ heq⟩⟩
  · exact hss.ne heql
  · obtain ⟨s, hs, hnf⟩ := redSets_spec r hr hL'
    exact hnf ⟨L, hgt, hL, Or.inr ⟨hss, heq.trans hs⟩⟩

/-- The transfinite recursion of Theorem 5. -/
theorem exists_red_sets' : ∃ J : Set ℕ → Set ℕ, (∀ L, J L ⊆ L) ∧
    ∀ L L', L.Infinite → L'.Infinite → L' ⊂ L → J L ∩ L' ≠ J L' := by
  obtain ⟨r, wo, hr⟩ := Cardinal.ord_eq (Set ℕ)
  exact ⟨redSets r, redSets_subset r, fun L L' hL hL' hss => redSets_distinguish r hr hL hL' hss⟩

end RedSets

end GenLimit.GloballyConsistentColoring
