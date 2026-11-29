import GenLimit.Paper39_DenseGeneration.Randomized.HardBlock

/-!
# Theorem 4.4 and Remark 4.13

Concatenate hard orders of consecutive blocks of natural numbers. If the
preceding prefix has length `s`, the next block has `(s+1)^2` elements.
This choice ensures that the earlier prefix and all preannounced elements
are negligible compared with the next block. Both the previous prefix and
the law of the strategy are fixed when the next permutation is chosen.
-/

namespace GenLimit.DenseGeneration.Randomized.Oblivious

open Matching.Triangular MeasureTheory Filter PatientScope
open scoped Topology Classical

/-- Left endpoint of block `i`. -/
def endpoint : ℕ → ℕ
  | 0 => 0
  | i+1 => endpoint i + (endpoint i + 1)^2

def blockSize (i : ℕ) := (endpoint i + 1)^2
def block (i : ℕ) := Finset.Ico (endpoint i) (endpoint (i+1))

@[simp] theorem endpoint_succ (i : ℕ) : endpoint (i+1) = endpoint i + blockSize i := rfl

theorem blockSize_pos (i : ℕ) : 0 < blockSize i := by unfold blockSize; positivity

@[simp] theorem card_block (i : ℕ) : (block i).card = blockSize i := by simp [block]

theorem index_le_endpoint (i : ℕ) : i ≤ endpoint i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [endpoint_succ]; have := blockSize_pos i; omega

/-- A deterministic choice of the next block permutation after each history. -/
structure BlockOrders where
  order : List ℕ → ℕ → List ℕ
  nodup : ∀ h i, (order h i).Nodup
  values : ∀ h i, (order h i).toFinset = block i

namespace BlockOrders
variable (B : BlockOrders)

theorem order_length (h : List ℕ) (i : ℕ) : (B.order h i).length = blockSize i := by
  have hn := B.nodup h i
  have he := B.values h i
  simpa only [List.toFinset_card_of_nodup hn,card_block] using congrArg Finset.card he

noncomputable def history : ℕ → List ℕ
  | 0 => []
  | i+1 => history i ++ B.order (history i) i

@[simp] theorem length_history (i : ℕ) : (history B i).length = endpoint i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [history,ih,order_length]

theorem range_union_block (i : ℕ) :
    Finset.range (endpoint i) ∪ block i = Finset.range (endpoint (i+1)) := by
  ext x
  simp only [Finset.mem_union,Finset.mem_range,block,Finset.mem_Ico,endpoint_succ]
  omega

@[simp] theorem history_values (i : ℕ) : (history B i).toFinset = Finset.range (endpoint i) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [history,List.toFinset_append,ih,B.values _ i,range_union_block]

theorem history_nodup (i : ℕ) : (history B i).Nodup := by
  induction i with
  | zero => exact List.nodup_nil
  | succ i ih =>
    apply List.Nodup.append ih (B.nodup _ i)
    intro x hx hy
    have hprev : x ∈ (history B i).toFinset := List.mem_toFinset.mpr hx
    rw [history_values] at hprev
    have hblock := List.mem_toFinset.mpr hy
    rw [B.values _ i] at hblock
    exact (Nat.not_lt_of_ge (Finset.mem_Ico.mp hblock).1) (Finset.mem_range.mp hprev)

theorem history_prefix {i j : ℕ} (hij : i ≤ j) : (history B i).IsPrefix (history B j) := by
  induction j, hij using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ j _ ih => exact ih.trans ⟨_,rfl⟩

/-- The single fixed hard presentation, independent of the realized seed. -/
noncomputable def stream (t : ℕ) : ℕ :=
  (history B (t+1))[t]'(by rw [length_history]; have := index_le_endpoint (t+1); omega)

theorem stream_eq_get {i t : ℕ} (ht : t < (history B i).length) :
    stream B t = (history B i)[t] := by
  unfold stream
  rcases le_total (t+1) i with h | h
  · exact (history_prefix B h).getElem _
  · exact ((history_prefix B h).getElem ht).symm

theorem inputPrefix_stream (i : ℕ) : inputPrefix (stream B) (endpoint i) = history B i := by
  apply List.ext_getElem
  · simp
  · intro t _ ht
    simpa [inputPrefix] using stream_eq_get B ht

theorem stream_bijective : Function.Bijective (stream B) := by
  constructor
  · intro s t heq
    let i := max s t + 1
    have hs : s < (history B i).length := by simp only [length_history]; exact lt_of_lt_of_le (by dsimp [i]; omega) (index_le_endpoint i)
    have ht : t < (history B i).length := by simp only [length_history]; exact lt_of_lt_of_le (by dsimp [i]; omega) (index_le_endpoint i)
    rw [stream_eq_get B hs,stream_eq_get B ht] at heq
    exact (history_nodup B i).getElem_inj_iff.mp heq
  · intro x
    have hx : x ∈ (history B (x+1)).toFinset := by
      rw [history_values,Finset.mem_range]
      exact lt_of_lt_of_le (Nat.lt_succ_self _) (index_le_endpoint _)
    have hx' := List.mem_toFinset.mp hx
    rw [← inputPrefix_stream] at hx'
    obtain ⟨s,_,hs⟩ := List.mem_map.mp hx'
    exact ⟨s,hs⟩

end BlockOrders

/-- A bound along the common block endpoints implies a bound on the full liminf. -/
theorem lowerDensity_le_of_endpoints {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a : ℕ → ℕ) (out : ℕ → Ω → ℕ) (C : ℝ) (hC : 0 ≤ C) (bound : ℕ → ℝ) (γ : ℝ)
    (hlimiting : Tendsto (fun n : ℕ => bound n / n) atTop (𝓝 γ))
    (hprefix : ∀ i, expectedCount a out μ (Finset.range (endpoint (i+1))) ≤ C*(endpoint i : ℝ)+bound (blockSize i)) :
    lowerDensity a out μ Set.univ ≤ γ := by
  let u (n : ℕ) := expectedCount a out μ (Finset.range n) / (n : ℝ)
  have hnon (n : ℕ) : 0 ≤ u n := div_nonneg (expectedCount_mem_Icc _ _ _ _).1 (by positivity)
  have he : Tendsto endpoint atTop atTop := tendsto_atTop_mono index_le_endpoint tendsto_id
  have hs : Tendsto blockSize atTop atTop := by
    apply tendsto_atTop_mono (f := endpoint) _ he
    intro i
    dsimp [blockSize]
    nlinarith
  have hlim : Tendsto (fun i : ℕ => C / ((endpoint i : ℝ)+1) + bound (blockSize i) / (blockSize i : ℝ))
      atTop (𝓝 γ) := by
    have hzero := (tendsto_const_nhds (x := C)).div_atTop
      ((tendsto_natCast_atTop_atTop.comp he).atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    simpa only [zero_add,Function.comp_apply] using hzero.add (hlimiting.comp hs)
  have hbound (i : ℕ) : u (endpoint (i+1)) ≤
      C/((endpoint i : ℝ)+1) + bound (blockSize i)/(blockSize i : ℝ) := by
    have hsize : (0 : ℝ) < blockSize i := by exact_mod_cast blockSize_pos i
    have hsum : (blockSize i : ℝ) ≤ endpoint (i+1) := by rw [endpoint_succ,Nat.cast_add]; linarith [Nat.cast_nonneg (α := ℝ) (endpoint i)]
    have hpen : C * (endpoint i : ℝ) / (blockSize i : ℝ) ≤ C / ((endpoint i : ℝ)+1) := by
      rw [div_le_div_iff₀ hsize (by positivity)]
      simp only [blockSize,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
      nlinarith [mul_nonneg hC (Nat.cast_nonneg (α := ℝ) (endpoint i))]
    calc
      _ ≤ expectedCount a out μ (Finset.range (endpoint (i+1))) / (blockSize i : ℝ) :=
        div_le_div_of_nonneg_left (expectedCount_mem_Icc _ _ _ _).1 hsize hsum
      _ ≤ _ := (div_le_div_of_nonneg_right (hprefix i) hsize.le).trans (by rw [add_div]; linarith)
  have hsub : Tendsto (fun i => endpoint (i+1)) atTop atTop := he.comp (tendsto_add_atTop_nat 1)
  unfold lowerDensity
  simp only [prefixFinset,prefixCount,Set.mem_univ,Finset.filter_true,Finset.card_range]
  apply liminf_le_of_le (isBoundedUnder_of ⟨0,hnon⟩)
  intro c hc
  exact ge_of_tendsto hlim ((hsub.eventually hc).mono fun i hi => hi.trans (hbound i))

variable {Ω : Type*} [MeasurableSpace Ω]
variable (G : Strategy Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]

noncomputable def order (h : List ℕ) (i : ℕ) : List ℕ := (lemma_4_12 G μ h (block i)).choose

theorem order_spec (h : List ℕ) (i : ℕ) :
    (order G μ h i).Nodup ∧ (order G μ h i).toFinset = block i ∧
      ∀ a : ℕ → ℕ, inputPrefix a (h.length + (order G μ h i).length) = h++order G μ h i →
        expectedCount a (G.output a) μ (block i) ≤
          (∑ y ∈ block i, μ.real (winsDuring G.policy [] h y)) + cap (block i).card :=
  (lemma_4_12 G μ h (block i)).choose_spec

noncomputable def blockOrders : BlockOrders where
  order := order G μ
  nodup h i := (order_spec G μ h i).1
  values h i := (order_spec G μ h i).2.1

theorem order_length (h : List ℕ) (i : ℕ) : (order G μ h i).length = blockSize i :=
  (blockOrders G μ).order_length h i

noncomputable abbrev history := (blockOrders G μ).history
noncomputable abbrev stream := (blockOrders G μ).stream

@[simp] theorem length_history (i : ℕ) : (history G μ i).length = endpoint i := (blockOrders G μ).length_history i
@[simp] theorem history_values (i : ℕ) : (history G μ i).toFinset = Finset.range (endpoint i) := (blockOrders G μ).history_values i
theorem history_nodup (i : ℕ) : (history G μ i).Nodup := (blockOrders G μ).history_nodup i
theorem history_prefix {i j : ℕ} (h : i ≤ j) : (history G μ i).IsPrefix (history G μ j) := (blockOrders G μ).history_prefix h
theorem stream_eq_get {i t : ℕ} (h : t < (history G μ i).length) : stream G μ t = (history G μ i)[t] := (blockOrders G μ).stream_eq_get h
theorem inputPrefix_stream (i : ℕ) : inputPrefix (stream G μ) (endpoint i) = history G μ i := (blockOrders G μ).inputPrefix_stream i
theorem stream_bijective : Function.Bijective (stream G μ) := (blockOrders G μ).stream_bijective

private theorem prefix_upper (i : ℕ) : expectedCount (stream G μ) (G.output (stream G μ)) μ
    (Finset.range (endpoint (i+1))) ≤ 2 * (endpoint i : ℝ) + cap (blockSize i) := by
  let a := stream G μ
  let h := history G μ i
  let L := order G μ h i
  have hlen : h.length + L.length = endpoint (i+1) := by rw [length_history,order_length,endpoint_succ]
  have hprefix : inputPrefix a (h.length + L.length) = h ++ L := by
    rw [hlen]
    exact inputPrefix_stream G μ (i+1)
  have hblock := (order_spec G μ h i).2.2 a hprefix
  have hearly := expected_wins_le_rounds G.policy μ (block i) [] h
  rw [length_history] at hearly
  rw [card_block] at hblock
  have hprev := (expectedCount_mem_Icc a (G.output a) μ (Finset.range (endpoint i))).2
  rw [Finset.card_range] at hprev
  have hdis : Disjoint (Finset.range (endpoint i)) (block i) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Nat.not_lt_of_ge (Finset.mem_Ico.mp hy).1) (Finset.mem_range.mp hx)
  rw [← BlockOrders.range_union_block i,expectedCount,Finset.sum_union hdis]
  change expectedCount a (G.output a) μ _ + expectedCount a (G.output a) μ _ ≤ _
  linarith

/-- The sharp expected upper density against an oblivious presentation of
the single target `ℕ`. Quantification over seeds occurs inside each
finite-prefix expectation in Definition 4.1. -/
theorem theorem_4_4 :
    Function.Bijective (stream G μ) ∧
      lowerDensity (stream G μ) (G.output (stream G μ)) μ Set.univ ≤ optimalRatio := by
  refine ⟨stream_bijective G μ,?_⟩
  let a := stream G μ
  exact lowerDensity_le_of_endpoints μ a (G.output a) 2 (by norm_num) cap optimalRatio
    tendsto_cap_ratio (prefix_upper G μ)

end GenLimit.DenseGeneration.Randomized.Oblivious
