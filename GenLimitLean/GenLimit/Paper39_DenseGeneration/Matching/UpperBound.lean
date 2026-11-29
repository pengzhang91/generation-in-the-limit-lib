import GenLimit.Paper39_DenseGeneration.Matching.HardOrder
import Mathlib.Data.List.Nodup

/-!
# Theorem 2.4: an oblivious strict triangular instance

A randomized online matcher observes only the list of revealed rows and
one seed for the run. A proposal outside the current row is ignored.
Counting distinct accepted columns permits skips and repeated proposals.
Strict triangular rows for the order `[x₀,…,xₘ₋₁]` consist of the tails
`{x₁,…,xₘ₋₁}, …, ∅`.
-/

namespace GenLimit.DenseGeneration.Matching.Triangular

open MeasureTheory Filter
open scoped Classical Topology

variable {Ω : Type*} [MeasurableSpace Ω]

structure Matcher (Ω : Type*) [MeasurableSpace Ω] where
  propose : List (Finset ℕ) → Ω → ℕ
  measurable_propose : ∀ h, Measurable (propose h)

/-- Event that a column is matched in this continuation. -/
def matched (M : Matcher Ω) (h rows : List (Finset ℕ)) (y : ℕ) : Set Ω :=
  match rows with
  | [] => ∅
  | R::rs => (if y ∈ R then M.propose (h++[R]) ⁻¹' {y} else ∅) ∪ matched M (h++[R]) rs y

def strictRows : List ℕ → List (Finset ℕ)
  | [] => []
  | _::xs => xs.toFinset :: strictRows xs

@[simp] theorem length_strictRows (L : List ℕ) : (strictRows L).length = L.length := by
  induction L <;> simp [strictRows, *]

theorem strictRows_get (L : List ℕ) (t : ℕ) (ht : t < (strictRows L).length) :
    (strictRows L)[t] = (L.drop (t+1)).toFinset := by
  induction L generalizing t with
  | nil => simp at ht
  | cons x xs ih =>
    cases t with
    | zero => rfl
    | succ t => exact ih _ _

private def exposed (S : Finset ℕ) (L : List ℕ) : List (Finset ℕ) :=
  match L with
  | [] => []
  | x::xs => S.erase x :: exposed (S.erase x) xs

private def remaining (S : Finset ℕ) (h : List ℕ) : Finset ℕ :=
  h.foldl Finset.erase S

private theorem exposed_append (S : Finset ℕ) (h L : List ℕ) :
    exposed S (h++L) = exposed S h ++ exposed (remaining S h) L := by
  induction h generalizing S with
  | nil => rfl
  | cons x h ih => simp only [List.cons_append,exposed,ih,remaining,List.foldl_cons]

private theorem remaining_snoc (S : Finset ℕ) (h : List ℕ) (x : ℕ) :
    remaining S (h++[x]) = (remaining S h).erase x := by simp [remaining]

private def deletionPolicy (M : Matcher Ω) (S : Finset ℕ) : Policy Ω where
  action h := M.propose (exposed S h)
  measurable_action _ := M.measurable_propose _

private theorem matched_exposed_eq_empty (M : Matcher Ω) (S : Finset ℕ) (h : List (Finset ℕ))
    (L : List ℕ) {y : ℕ} (hy : y ∉ S) : matched M h (exposed S L) y = ∅ := by
  induction L generalizing S h with
  | nil => rfl
  | cons x xs ih =>
    have hyr : y ∉ S.erase x := fun hm => hy (Finset.erase_subset _ _ hm)
    simp only [exposed,matched,if_neg hyr,Set.empty_union]
    exact ih _ _ hyr

private theorem matched_exposed_eq_wins (M : Matcher Ω) (S : Finset ℕ) (h L : List ℕ)
    {y : ℕ} (hy : y ∈ remaining S h) :
    matched M (exposed S h) (exposed (remaining S h) L) y = winsDuring (deletionPolicy M S) h L y := by
  induction L generalizing h with
  | nil => rfl
  | cons x L ih =>
    simp only [exposed,matched,winsDuring]
    by_cases hxy : x = y
    · subst x
      simp [matched_exposed_eq_empty]
    · have hy' := Finset.mem_erase.mpr ⟨Ne.symm hxy,hy⟩
      rw [if_pos hy',if_neg hxy]
      have hx : exposed S (h++[x]) = exposed S h ++ [(remaining S h).erase x] := by
        rw [exposed_append]; rfl
      have hnext := ih (h++[x]) (remaining_snoc S h x ▸ hy')
      rw [remaining_snoc,hx] at hnext
      rw [hnext]
      simp only [hit,deletionPolicy,hx]

private theorem exposed_eq_strict (L : List ℕ) (h : L.Nodup) :
    exposed L.toFinset L = strictRows L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp h
    simp [exposed,strictRows,hx,ih hn]

/-- A matching of size `r` assigns distinct legal columns to distinct rows. -/
def HasMatching (rows : List (Finset ℕ)) (r : ℕ) : Prop :=
  ∃ (u : Fin r ↪ Fin rows.length) (v : Fin r ↪ ℕ), ∀ i, v i ∈ rows[(u i).val]

theorem strictRows_optimum (L : List ℕ) (hn : L.Nodup) :
    HasMatching (strictRows L) (L.length-1) ∧
      ∀ r, HasMatching (strictRows L) r → r ≤ L.length-1 := by
  have hlen := length_strictRows L
  constructor
  · let u : Fin (L.length-1) ↪ Fin (strictRows L).length :=
      Fin.castLEEmb (by omega)
    let v : Fin (L.length-1) ↪ ℕ :=
      ⟨fun i => L[i.val+1]'(by have := i.isLt; omega), by
        intro i j heq
        apply Fin.ext
        have hh := (List.nodup_iff_injective_get.mp hn)
          (a₁ := ⟨i.val+1,by have := i.isLt; omega⟩)
          (a₂ := ⟨j.val+1,by have := j.isLt; omega⟩) heq
        exact Nat.add_right_cancel (congrArg Fin.val hh)⟩
    refine ⟨u,v,fun i => ?_⟩
    rw [strictRows_get]
    apply List.mem_toFinset.mpr
    have hi : 0 < (L.drop (i.val+1)).length := by simp; omega
    simpa [v,u,List.getElem_drop] using (List.getElem_mem hi)
  · rintro r ⟨u,v,hedge⟩
    have hbound (i : Fin r) : (u i).val < L.length-1 := by
      have hm := hedge i
      rw [strictRows_get] at hm
      by_contra! hh
      have he : L.drop ((u i).val+1) = [] := List.drop_eq_nil_of_le (by omega)
      simp [he] at hm
    let f : Fin r → Fin (L.length-1) := fun i => ⟨(u i).val,hbound i⟩
    have hf : Function.Injective f := by
      intro i j he
      have hh := congrArg Fin.val he
      exact u.injective (Fin.ext hh)
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf

/-- Theorem 2.4, finite hard instance. The order is chosen once for the
distribution of the matcher. The graph has exactly the strict triangular
rows, with offline optimum `m-1`. -/
theorem theorem_2_4 (M : Matcher Ω) (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ℕ) :
    ∃ L : List ℕ, L.Nodup ∧ L.toFinset = Finset.range m ∧ L.length = m ∧
      HasMatching (strictRows L) (m-1) ∧
      (∀ r, HasMatching (strictRows L) r → r ≤ m-1) ∧
      ∑ y ∈ Finset.range m, μ.real (matched M [] (strictRows L) y) ≤ cap m := by
  let S := Finset.range m
  obtain ⟨L,hn,he,hb⟩ := hard_order (deletionPolicy M S) μ S []
  have hlen : L.length = m := by simpa [S,List.toFinset_card_of_nodup hn] using congrArg Finset.card he
  obtain ⟨hex,hmax⟩ := strictRows_optimum L hn
  rw [hlen] at hex hmax
  refine ⟨L,hn,he,hlen,hex,hmax,?_⟩
  have heq : exposed S L = strictRows L := he ▸ exposed_eq_strict L hn
  calc
    _ = ∑ y ∈ S, μ.real (winsDuring (deletionPolicy M S) [] L y) := by
      apply Finset.sum_congr rfl
      intro y hy
      have hh := matched_exposed_eq_wins M S [] L (y := y) hy
      change matched M [] (exposed S L) y = _ at hh
      rw [heq] at hh
      rw [hh]
    _ ≤ _ := by simpa [S] using hb

/-- Dividing by the actual offline optimum yields the limiting competitive
upper bound in Theorem 2.4. -/
theorem tendsto_competitive_cap :
    Tendsto (fun m : ℕ => cap m / ((m-1 : ℕ) : ℝ)) atTop (𝓝 Randomized.optimalRatio) := by
  have hrat : Tendsto (fun m : ℕ => (m : ℝ) / ((m-1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    have hz : Tendsto (fun m : ℕ => (1 : ℝ)/m) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    apply (show Tendsto (fun m : ℕ => 1 + (1 : ℝ)/m) _ (𝓝 1) by simpa using tendsto_const_nhds.add hz).congr'
    filter_upwards [eventually_gt_atTop 0] with m hm
    rw [add_div,div_self (by positivity)]
  have h := tendsto_cap_ratio.mul hrat
  apply (show Tendsto _ _ (𝓝 Randomized.optimalRatio) by simpa only [mul_one] using h).congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  exact div_mul_div_cancel₀ (by positivity)

end GenLimit.DenseGeneration.Matching.Triangular
