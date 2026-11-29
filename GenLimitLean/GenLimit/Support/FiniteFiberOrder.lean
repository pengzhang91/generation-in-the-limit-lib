import GenLimit.Support.FiniteBlocks
import GenLimit.Core.NaturalDensity
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Sum

/-!
# Fixed ambient orders from finite rank fibers

A surjective rank map with finite fibers can be refined to an enumeration
of the whole universe. On a target with exactly one point of each rank,
this ambient enumeration induces precisely the intended rank ordering.
-/

namespace GenLimit.Support.FiniteFiberOrder

open GenLimit.KleinbergWei

variable {α : Type*} (rank : α → ℕ)
  (hfinite : ∀ n, {a | rank a = n}.Finite) (hsurj : Function.Surjective rank)

noncomputable def fiberSize (n : ℕ) : ℕ :=
  @Fintype.card {a // rank a = n} (hfinite n).fintype

include hsurj in
theorem fiberSize_pos (n : ℕ) : 0 < fiberSize rank hfinite n := by
  obtain ⟨a, ha⟩ := hsurj n
  exact @Fintype.card_pos {a // rank a = n} (hfinite n).fintype ⟨⟨a, ha⟩⟩

noncomputable def toBlocks : α ≃ (Σ n, Fin (fiberSize rank hfinite n)) :=
  (Equiv.sigmaFiberEquiv rank).symm.trans (Equiv.sigmaCongrRight fun n =>
    @Fintype.equivFin {a // rank a = n} (hfinite n).fintype)

@[simp] theorem toBlocks_index (a : α) : (toBlocks rank hfinite a).1 = rank a := rfl

/-- A single ordering of the universe, independent of the target. -/
noncomputable def order : α ≃ ℕ :=
  (toBlocks rank hfinite).trans (FiniteBlocks.equivNat (fiberSize rank hfinite)
    (fiberSize_pos rank hfinite hsurj))

theorem order_lt_of_rank_lt {a b : α} (h : rank a < rank b) :
    order rank hfinite hsurj a < order rank hfinite hsurj b :=
  FiniteBlocks.encode_lt_of_index_lt _ (toBlocks rank hfinite a) (toBlocks rank hfinite b) h

/-- The increasing enumeration of a strictly increasing range is the
original enumeration. This identifies the induced target order exactly. -/
theorem nth_range_eq {f : ℕ → ℕ} (hf : StrictMono f) (n : ℕ) :
    Nat.nth (· ∈ Set.range f) n = f n := by
  classical
  have hinf := Set.infinite_range_of_injective hf.injective
  have h := Nat.nth_comp_of_strictMono (p := (· ∈ Set.range f)) (n := n) hf
    (fun _ h => h) (fun hfin => False.elim (hinf hfin))
  have htrue : (fun i => f i ∈ Set.range f) = (fun _ : ℕ => True) := by
    funext i
    exact propext (iff_true_intro ⟨i, rfl⟩)
  rw [htrue] at h
  simpa using h.symm

theorem selected_strictMono (select : ℕ → α) (hselect : ∀ n, rank (select n) = n) :
    StrictMono (fun n => order rank hfinite hsurj (select n)) := by
  intro a b hab
  apply order_lt_of_rank_lt
  simpa only [hselect] using hab

theorem selected_nth (select : ℕ → α) (hselect : ∀ n, rank (select n) = n) (n : ℕ) :
    Nat.nth (· ∈ Set.range (fun k => order rank hfinite hsurj (select k))) n =
      order rank hfinite hsurj (select n) :=
  nth_range_eq (selected_strictMono rank hfinite hsurj select hselect) n

/-- A strictly increasing embedding also preserves the increasing order
of every infinite subset of its domain. -/
theorem nth_image_eq {f : ℕ → ℕ} (hf : StrictMono f) (K : Set ℕ) (hK : K.Infinite) (n : ℕ) :
    Nat.nth (· ∈ f '' K) n = f (Nat.nth (· ∈ K) n) := by
  classical
  have hInf := hK.image hf.injective.injOn
  have h := Nat.nth_comp_of_strictMono (p := (· ∈ f '' K)) (n := n) hf
    (by rintro k ⟨i, _, hi⟩; exact ⟨i, hi⟩) (fun hfin => False.elim (hInf hfin))
  have he : (fun i => f i ∈ f '' K) = (fun i => i ∈ K) := by
    funext i
    apply propext
    constructor
    · rintro ⟨j, hj, hji⟩
      exact hf.injective hji ▸ hj
    · exact fun hi => ⟨i, hi, rfl⟩
  rw [he] at h
  exact h.symm

end GenLimit.Support.FiniteFiberOrder
