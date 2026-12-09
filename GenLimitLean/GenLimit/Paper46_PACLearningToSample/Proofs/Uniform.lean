import GenLimit.Paper46_PACLearningToSample.Proofs.TV

/-!
# P46 proofs: uniform laws on finite sets (blueprint UN1–UN11)

Probabilities and total variation of `uniformOn`, Proposition A.1, the
remark after Definition 11, Remark 1 (memorizer) and the freshness bridge.
-/

namespace GenLimit.PACLearningToSample.Proofs

open GenLimit.DiscreteIID GenLimit.PACLearningToSample
open scoped ENNReal NNReal

noncomputable section

universe u v

variable {α : Type u} {β : Type v}

/-- UN1. -/
theorem support_uniformOn [Inhabited α] (s : Finset α) (hs : s.Nonempty) :
    (uniformOn s).support = ↑s := by
  rw [uniformOn, dif_pos hs, PMF.support_uniformOfFinset]

/-- UN2. -/
theorem uniformOn_apply_toReal [DecidableEq α] [Inhabited α] (s : Finset α) (hs : s.Nonempty) (x : α) :
    (uniformOn s x).toReal = if x ∈ s then 1 / (s.card : ℝ) else 0 := by
  rw [uniformOn, dif_pos hs, PMF.uniformOfFinset_apply]
  split_ifs <;> simp [ENNReal.toReal_inv]

/-- UN3. -/
theorem probability_uniformOn [Inhabited α] (s : Finset α) (hs : s.Nonempty) (E : Set α)
    [DecidablePred (· ∈ E)] :
    probability (uniformOn s) E = ((s.filter (· ∈ E)).card : ℝ) / s.card := by
  unfold probability
  rw [uniformOn, dif_pos hs, PMF.toOuterMeasure_uniformOfFinset_apply, ENNReal.toReal_div]
  simp only [ENNReal.toReal_natCast]
  congr

/-- UN4. -/
theorem probability_uniformOn_finset [DecidableEq α] [Inhabited α] (s t : Finset α)
    (hs : s.Nonempty) : probability (uniformOn s) ↑t = ((s ∩ t).card : ℝ) / s.card := by
  classical
  rw [probability_uniformOn s hs]
  congr 2

/-- `tvDist p q = 1 − ∑ min(p, q)`. -/
theorem tvDist_eq_one_sub_tsum_min (p q : PMF α) :
    tvDist p q = 1 - ∑' x, min (p x).toReal (q x).toReal := by
  have hp := toReal_summable p
  have hq := toReal_summable q
  have hm : Summable fun x => min (p x).toReal (q x).toReal :=
    Summable.of_nonneg_of_le (fun x => le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (fun x => min_le_left _ _) hp
  have key : ∀ x, |(p x).toReal - (q x).toReal| =
      (p x).toReal + (q x).toReal - 2 * min (p x).toReal (q x).toReal := by
    intro x
    rcases le_total (p x).toReal (q x).toReal with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
  unfold tvDist
  rw [tsum_congr key, Summable.tsum_sub (hp.add hq) (hm.mul_left 2), Summable.tsum_add hp hq,
    tsum_mul_left, tsum_toReal, tsum_toReal]
  ring

/-- UN5 (`tvDist_uniformOn`). -/
theorem tvDist_uniformOn' [DecidableEq α] [Inhabited α] (S L : Finset α) (hS : S.Nonempty)
    (hL : L.Nonempty) :
    tvDist (uniformOn S) (uniformOn L) =
      max (1 - ((S ∩ L).card : ℝ) / S.card) (1 - ((S ∩ L).card : ℝ) / L.card) := by
  rw [tvDist_eq_one_sub_tsum_min]
  have hm : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hl : (0 : ℝ) < L.card := by exact_mod_cast hL.card_pos
  have hsum : ∑' x, min (uniformOn S x).toReal (uniformOn L x).toReal =
      ∑ _x ∈ S ∩ L, min (1 / (S.card : ℝ)) (1 / L.card) := by
    rw [tsum_eq_sum (s := S ∩ L)]
    · apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.mem_inter] at hx
      rw [uniformOn_apply_toReal S hS, uniformOn_apply_toReal L hL, if_pos hx.1, if_pos hx.2]
    · intro x hx
      rw [Finset.mem_inter, not_and_or] at hx
      rw [uniformOn_apply_toReal S hS, uniformOn_apply_toReal L hL]
      rcases hx with h | h
      · rw [if_neg h]; split_ifs <;> simp [hl.le]
      · rw [if_neg h]; split_ifs <;> simp [hm.le]
  rw [hsum, Finset.sum_const, nsmul_eq_mul]
  have ha : (0 : ℝ) ≤ (S ∩ L).card := Nat.cast_nonneg _
  rcases le_total (S.card : ℝ) L.card with h | h
  · rw [min_eq_right (one_div_le_one_div_of_le hm h)]
    rw [max_eq_right]
    · ring
    · have : ((S ∩ L).card : ℝ) / L.card ≤ (S ∩ L).card / S.card :=
        div_le_div_of_nonneg_left ha hm h
      linarith
  · rw [min_eq_left (one_div_le_one_div_of_le hl h)]
    rw [max_eq_left]
    · ring
    · have : ((S ∩ L).card : ℝ) / S.card ≤ (S ∩ L).card / L.card :=
        div_le_div_of_nonneg_left ha hl h
      linarith

/-- UN6 (`mass_eq_probability`). -/
theorem mass_eq_probability' [Fintype α] [Nonempty α] (s : Finset α) :
    mass s = probability (PMF.uniformOfFintype α) ↑s := by
  classical
  unfold probability mass
  rw [PMF.toOuterMeasure_uniformOfFintype_apply, ENNReal.toReal_div]
  simp

/-- UN7 (`remark_1_memorizer`). -/
theorem remark_1_memorizer' [DecidableEq α] [Inhabited α] (S L : Finset α) (hS : S.Nonempty)
    (hSL : S ⊆ L) : tvDist (uniformOn S) (uniformOn L) = 1 - (S.card : ℝ) / L.card := by
  have hL : L.Nonempty := hS.mono hSL
  have hm : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hl : (0 : ℝ) < L.card := by exact_mod_cast hL.card_pos
  have hle : (S.card : ℝ) ≤ L.card := by exact_mod_cast Finset.card_le_card hSL
  rw [tvDist_uniformOn' S L hS hL, Finset.inter_eq_left.mpr hSL, div_self hm.ne']
  rw [max_eq_right]
  have : (S.card : ℝ) / L.card ≤ 1 := (div_le_one hl).mpr hle
  linarith

/-- UN8 (`fresh_probability_ge`). -/
theorem fresh_probability_ge' [DecidableEq α] [Inhabited α] (μ : PMF α) (L S : Finset α)
    (hL : L.Nonempty) (hS : S ⊆ L) (ε : ℝ) (hμ : tvDist μ (uniformOn L) ≤ ε) :
    1 - ε - (S.card : ℝ) / L.card ≤ probability μ ↑(L \ S) := by
  have h1 := abs_probability_sub_le_tvDist' μ (uniformOn L) ↑(L \ S)
  rw [probability_uniformOn_finset L (L \ S) hL] at h1
  have hl : (0 : ℝ) < L.card := by exact_mod_cast hL.card_pos
  have hc : ((L ∩ (L \ S)).card : ℝ) / L.card = 1 - S.card / L.card := by
    rw [Finset.inter_eq_right.mpr Finset.sdiff_subset, Finset.card_sdiff_of_subset hS,
      Nat.cast_sub (Finset.card_le_card hS)]
    field_simp
  rw [hc] at h1
  linarith [(abs_le.mp (h1.trans hμ)).1]

/-- UN9 (`proposition_A_1`). -/
theorem proposition_A_1' [Fintype α] [DecidableEq α] [Inhabited α] (μ : PMF α) (L : Finset α)
    (hL : L.Nonempty) (hbal : IsBalanced μ) (ε ε' : ℝ) (hbr : 1 - ε ≤ breadth μ L)
    (hcons : 1 - ε' ≤ consistency μ L) : tvDist μ (uniformOn L) ≤ max ε ε' := by
  obtain ⟨S, hS, rfl⟩ := hbal
  have hbr' : breadth (uniformOn S) L = ((L ∩ S).card : ℝ) / L.card := by
    unfold breadth
    rw [support_uniformOn S hS, probability_uniformOn_finset L S hL]
  have hcons' : consistency (uniformOn S) L = ((S ∩ L).card : ℝ) / S.card := by
    unfold consistency
    rw [probability_uniformOn_finset S L hS]
  rw [hbr', Finset.inter_comm] at hbr
  rw [hcons'] at hcons
  rw [tvDist_uniformOn' S L hS hL]
  exact max_le (le_max_of_le_right (by linarith)) (le_max_of_le_left (by linarith))

/-- UN10: the law `D` of the generation specification is within `δ/2` of
uniform. -/
theorem tvDist_genSpec_law_le [Inhabited α] (s : Finset α) (hs : s.Nonempty) (D : PMF α)
    (δ : ℝ) (hδ : 0 < δ) (hsupp : ∀ x, x ∉ s → D x = 0)
    (hb : ∀ x ∈ s, 1 / (1 + δ) / s.card ≤ (D x).toReal ∧ (D x).toReal ≤ (1 + δ) / s.card) :
    tvDist D (uniformOn s) ≤ δ / 2 := by
  classical
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hpt : ∀ x, |(D x).toReal - (uniformOn s x).toReal| ≤ if x ∈ s then δ / s.card else 0 := by
    intro x
    rw [uniformOn_apply_toReal s hs]
    by_cases hx : x ∈ s
    · simp only [hx, if_true]
      obtain ⟨h1, h2⟩ := hb x hx
      have h3 : 1 - δ ≤ 1 / (1 + δ) := by
        rw [le_div_iff₀ (by linarith)]; nlinarith
      have h4 : (1 - δ) / s.card ≤ 1 / (1 + δ) / s.card := div_le_div_of_nonneg_right h3 hc.le
      have e1 : (1 + δ) / s.card = 1 / s.card + δ / s.card := by rw [add_div]
      have e2 : (1 - δ) / s.card = 1 / s.card - δ / s.card := by rw [sub_div]
      rw [abs_sub_le_iff]
      constructor <;> linarith
    · simp [hx, hsupp x hx]
  have hsr : Summable fun x => if x ∈ s then δ / (s.card : ℝ) else 0 :=
    summable_of_ne_finset_zero (s := s) (fun x hx => by simp [hx])
  unfold tvDist
  calc (1 / 2) * ∑' x, |(D x).toReal - (uniformOn s x).toReal|
      ≤ (1 / 2) * ∑' x, (if x ∈ s then δ / (s.card : ℝ) else 0) :=
        mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum hpt (absDiff_summable _ _) hsr)
          (by norm_num)
    _ = δ / 2 := by
        rw [tsum_eq_sum (s := s) (fun x hx => by simp [hx])]
        rw [Finset.sum_congr rfl (fun x hx => if_pos hx), Finset.sum_const, nsmul_eq_mul]
        field_simp

/-- UN11 (`genSpec_failure_replaced`). -/
theorem genSpec_failure_replaced' [Inhabited α] (s : Finset α) (hs : s.Nonempty)
    (out : PMF (Option α)) (δ : ℝ) (hδ : 0 < δ) (h : GenSpec s out δ) (x₀ : α) :
    tvDist (out.map fun o => o.getD x₀) (uniformOn s) ≤ δ := by
  obtain ⟨D, hsupp, hb, hnone, hsome⟩ := h
  have hD := tvDist_genSpec_law_le s hs D δ hδ hsupp hb
  apply tvDist_le_of_forall
  intro E
  -- the law of the output, event by event
  have hpre : (fun o : Option α => o.getD x₀) ⁻¹' E ⊆ {none} ∪ some '' E := by
    intro o ho
    cases o with
    | none => exact Or.inl rfl
    | some x => exact Or.inr ⟨x, ho, rfl⟩
  have hmap : probability (out.map fun o => o.getD x₀) E ≤
      probability out {none} + probability out (some '' E) := by
    unfold probability
    rw [PMF.toOuterMeasure_map_apply]
    exact (ENNReal.toReal_mono (by
        exact ENNReal.add_ne_top.mpr ⟨event_ne_top _ _, event_ne_top _ _⟩)
      ((out.toOuterMeasure.mono hpre).trans (MeasureTheory.measure_union_le _ _))).trans_eq
      (ENNReal.toReal_add (event_ne_top _ _) (event_ne_top _ _))
  have hsomeE : probability out (some '' E) ≤ probability D E := by
    unfold probability
    apply ENNReal.toReal_mono (event_ne_top _ _)
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    rw [← Function.Injective.tsum_eq (Option.some_injective α)]
    · apply ENNReal.tsum_le_tsum
      intro x
      by_cases hx : x ∈ E
      · have hx' : some x ∈ some '' E := ⟨x, hx, rfl⟩
        rw [Set.indicator_of_mem hx', Set.indicator_of_mem hx, hsome x]
        exact mul_le_of_le_one_left (zero_le _) tsub_le_self
      · have hx' : some x ∉ some '' E := by
          rintro ⟨y, hy, hyx⟩
          exact hx (Option.some_injective α hyx ▸ hy)
        simp [Set.indicator, hx, hx']
    · intro o ho
      cases o with
      | none =>
        exfalso
        apply ho
        simp [Set.indicator]
      | some x => exact ⟨x, rfl⟩
  have hn : probability out {none} = (out none).toReal := by
    unfold probability
    rw [PMF.toOuterMeasure_apply_singleton]
  have hDE := probability_sub_le_tvDist D (uniformOn s) E
  linarith

/-- UN12: an injective map from a finite type onto `s` pushes the uniform law
to `U⁺_s`. -/
theorem map_uniformOfFintype_eq_uniformOn [Fintype β] [Nonempty β] [Inhabited α]
    (g : β → α) (hg : Function.Injective g) (s : Finset α) (hs : Set.range g = ↑s) :
    (PMF.uniformOfFintype β).map g = uniformOn s := by
  classical
  have hsimg : s = Finset.univ.image g := by
    ext x
    rw [← Finset.mem_coe, ← hs]
    simp
  have hcard : Fintype.card β = s.card := by
    rw [hsimg, Finset.card_image_of_injective _ hg, Finset.card_univ]
  have hsne : s.Nonempty := by
    rw [hsimg]; exact Finset.univ_nonempty.image g
  ext x
  rw [PMF.map_apply]
  by_cases hx : x ∈ s
  · have hx' : x ∈ Set.range g := by rw [hs]; exact hx
    obtain ⟨b, rfl⟩ := hx'
    rw [tsum_eq_single b]
    · rw [if_pos rfl, PMF.uniformOfFintype_apply, uniformOn, dif_pos hsne,
        PMF.uniformOfFinset_apply_of_mem hsne hx, hcard]
    · intro b' hb'
      rw [if_neg]
      intro h
      exact hb' (hg h).symm
  · have : ∀ b, x ≠ g b := by
      intro b hb
      apply hx
      rw [← Finset.mem_coe, ← hs]
      exact ⟨b, hb.symm⟩
    simp only [this, if_false, tsum_zero]
    rw [uniformOn, dif_pos hsne, PMF.uniformOfFinset_apply_of_notMem hsne hx]

end

end GenLimit.PACLearningToSample.Proofs
