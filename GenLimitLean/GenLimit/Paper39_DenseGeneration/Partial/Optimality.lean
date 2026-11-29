import GenLimit.Paper39_DenseGeneration.Optimality.Main
import GenLimit.Paper39_DenseGeneration.Recap.Example39

/-!
# Optimality of the partial-enumeration coefficient

The same stream can present an infinite language exactly, or present it as
a subset of the full universe. Eventual validity for the smaller target
allows only finitely many announcements outside it. Running the deterministic
hard presentation on the ranks inside it bounds the remaining wins.
-/

namespace GenLimit.DenseGeneration.PartialOptimality

open Filter PatientScope Optimality
open scoped Topology Classical

/-- A deterministic strategy reads the entire observation prefix, including
the current observation. Its earlier responses can be reconstructed recursively. -/
def respond (g : List ℕ → ℕ) (a : ℕ → ℕ) (t : ℕ) : ℕ :=
  g ((List.range (t+1)).map a)

private theorem prefixCount_eq_count (E : Language) (n : ℕ) :
    prefixCount E n = Nat.count (· ∈ E) n := (Nat.count_eq_card_filter_range _ _).symm

private theorem frequency_exists (α : ℝ) (ha : α ∈ Set.Icc 0 1) :
    ∃ E : Language, E.Infinite ∧ Tendsto (fun n : ℕ => (prefixCount E n : ℝ) / n) atTop (𝓝 α) := by
  classical
  let S := Set.range (fun i : ℕ => 2^(i+1))
  have hinf : S.Infinite := Set.infinite_range_of_injective (by
    intro i j h
    exact Nat.add_right_cancel ((Nat.pow_right_injective (by decide : 1 < 2)) h))
  have hS (n : ℕ) : prefixCount S n ≤ Nat.log2 n+1 := by
    simpa only [Recap.Example39.generatorFirst_eq_range] using Recap.Example39.output_prefix_le_log n
  let b (n : ℕ) := ⌊(n : ℝ)*α⌋₊
  let A : Language := {n | b n < b (n+1)}
  have hc (n : ℕ) : prefixCount A n = b n := by
    rw [prefixCount_eq_count]
    induction n with
    | zero => simp [b]
    | succ n ih =>
      rw [Nat.count_succ,ih]
      have hlow : b n ≤ b (n+1) := Nat.floor_mono (by push_cast; linarith [ha.1])
      have hhigh : b (n+1) ≤ b n+1 := by
        dsimp [b]
        rw [← Nat.floor_add_one (mul_nonneg (Nat.cast_nonneg n) ha.1)]
        apply Nat.floor_mono
        push_cast
        linarith [ha.2]
      by_cases hn : n ∈ A
      · rw [if_pos hn]
        change b n < b (n+1) at hn
        omega
      · rw [if_neg hn]
        change ¬ b n < b (n+1) at hn
        omega
  have hone : Tendsto (fun n : ℕ => (1 : ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have herr : Tendsto (fun n : ℕ => ((Nat.log2 n+1 : ℕ) : ℝ) / n) atTop (𝓝 0) := by
    simpa only [Nat.cast_add,Nat.cast_one,add_div,zero_add] using GenLimit.tendsto_natLog2_div.add hone
  refine ⟨A ∪ S,hinf.mono Set.subset_union_right,?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n : ℕ => α - 1/n) (h := fun n : ℕ => α + ((Nat.log2 n+1 : ℕ) : ℝ)/n)
  · simpa using (tendsto_const_nhds (x := α)).sub hone
  · simpa using (tendsto_const_nhds (x := α)).add herr
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hp : (0:ℝ) < n := by exact_mod_cast hn
    have hl := Nat.lt_floor_add_one ((n:ℝ)*α)
    have hh := prefixCount_mono (B := A ∪ S) Set.subset_union_left n
    rw [hc] at hh
    rw [le_div_iff₀ hp,sub_mul,div_mul_cancel₀ _ hp.ne']
    change (n:ℝ)*α < (b n:ℝ)+1 at hl
    linarith [show (b n:ℝ) ≤ prefixCount (A ∪ S) n by exact_mod_cast hh]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hp : (0:ℝ) < n := by exact_mod_cast hn
    have hu : prefixFinset (A ∪ S) n = prefixFinset A n ∪ prefixFinset S n := by
      ext x
      simp only [mem_prefixFinset,Set.mem_union,Finset.mem_union]
      tauto
    have hh : prefixCount (A ∪ S) n ≤ b n + (Nat.log2 n+1) := by
      rw [← hc]
      exact (show (prefixFinset (A ∪ S) n).card ≤ _ from hu ▸ Finset.card_union_le _ _).trans
        (Nat.add_le_add_left (hS n) _)
    rw [div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
    have hb : (b n : ℝ) ≤ (n:ℝ)*α := Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) ha.1)
    linarith [show (prefixCount (A ∪ S) n : ℝ) ≤ (b n : ℝ) + ((Nat.log2 n + 1 : ℕ) : ℝ) by exact_mod_cast hh]

private noncomputable def rankStrategy (g : List ℕ → ℕ) (E : Language) : Generator :=
  fun xs _ x => Nat.count (· ∈ E) (g ((xs++[x]).map (Nat.nth (· ∈ E))))

private theorem count_hard (g : List ℕ → ℕ) (E : Language) (hE : E.Infinite) :
    ∃ a : ℕ → ℕ, Function.Injective a ∧ Presents a E ∧
      ∀ T, (∀ t, T ≤ t → respond g a t ∈ E) → ∀ n,
        2 * prefixCount (GeneratorFirst a (respond g a)) n ≤
          prefixCount E n + 2*(T + Nat.log2 n + 1) := by
  classical
  let p := rankStrategy g E
  let e := Nat.nth (· ∈ E)
  let b := adversary p
  let a := e ∘ b
  let o := respond g a
  have hrank (t : ℕ) : output p t = Nat.count (· ∈ E) (o t) := by
    change Nat.count (· ∈ E) (g (((run p t).observations++[b t]).map e)) = _
    simp [observations_eq, o, respond, a, b, List.range_succ, List.map_map]
  refine ⟨a,(Nat.nth_injective hE).comp (adversary_injective p),?_,?_⟩
  · change Set.range (e ∘ b) = E
    rw [Set.range_comp,show Set.range b = Set.univ from presents p,Set.image_univ]
    exact Nat.range_nth_of_infinite hE
  intro T hT n
  let k := Nat.count (· ∈ E) n
  have hk : k = prefixCount E n := Nat.count_eq_card_filter_range _ _
  have hsub : prefixFinset (GeneratorFirst a o) n ⊆
      (Finset.range T).image o ∪ (credits p k).image e := by
    intro y hy
    obtain ⟨hyn,t,hy,hfirst⟩ := mem_prefixFinset.mp hy
    by_cases hs : t < T
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t,Finset.mem_range.mpr hs,hy⟩)
    · have hyE : y ∈ E := hy ▸ hT t (by omega)
      let j := Nat.count (· ∈ E) y
      have hej : e j = y := Nat.nth_count hyE
      apply Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,?_,hej⟩)
      apply mem_prefixFinset.mpr
      refine ⟨Nat.count_strict_mono hyE hyn,t,(hrank t).trans (congrArg (Nat.count (· ∈ E)) hy),?_⟩
      intro s hst heq
      apply hfirst s hst
      exact (congrArg e heq).trans hej
  have hc : prefixCount (GeneratorFirst a o) n ≤ T + (credits p k).card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (Finset.card_image_le.trans (Finset.card_range T).le) Finset.card_image_le))
  have hlog : Nat.log2 k ≤ Nat.log2 n := by
    rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
    exact Nat.log_monotone (Nat.count_le _)
  have hh := finite_upper_bound p k
  change 2 * prefixCount (GeneratorFirst a o) n ≤ prefixCount E n + _
  omega

/-- Sharpness of the Appendix B guarantee, attributed in Section 3 to Kleinberg
and Wei. For each prescribed fraction, the family can contain just the two
targets `E` and `ℕ`. A strategy valid for `E` on the constructed presentation
has density at most `α/2` when the true target is `ℕ` on that very presentation. -/
theorem partial_upper_bound (α : ℝ) (ha : α ∈ Set.Icc 0 1) :
    ∃ E : Language, E.Infinite ∧ relativeLowerDensity E Set.univ Set.infinite_univ = α ∧
      ∀ g : List ℕ → ℕ, ∃ a : ℕ → ℕ, Function.Injective a ∧ Presents a E ∧
        ((∀ᶠ t in atTop, respond g a t ∈ E) →
          relativeLowerDensity (GeneratorFirst a (respond g a)) Set.univ Set.infinite_univ ≤ α/2) := by
  obtain ⟨E,hE,hfreq⟩ := frequency_exists α ha
  have hd (D : Language) : relativeLowerDensity D Set.univ Set.infinite_univ =
      liminf (fun n : ℕ => (prefixCount D n : ℝ) / n) atTop := by
    rw [relativeLowerDensity_eq_liminf _ _ _ (Set.subset_univ _)]
    simp only [prefixCount,prefixFinset,Set.mem_univ,Finset.filter_true,Finset.card_range]
  refine ⟨E,hE,(hd E).trans hfreq.liminf_eq,?_⟩
  intro g
  obtain ⟨a,hi,hp,hcount⟩ := count_hard g E hE
  refine ⟨a,hi,hp,?_⟩
  rintro hgen
  obtain ⟨T,hT⟩ := eventually_atTop.mp hgen
  let D := GeneratorFirst a (respond g a)
  have hlim : Tendsto (fun n : ℕ => (prefixCount E n : ℝ)/n/2 +
      ((T + Nat.log2 n + 1 : ℕ) : ℝ)/n) atTop (𝓝 (α/2)) := by
    have hz := GenLimit.tendsto_countingError_div (T+1)
    simpa only [add_zero,show ∀ n, T + Nat.log2 n + 1 = T+1 + Nat.log2 n by intro n; omega]
      using (hfreq.div_const 2).add hz
  rw [hd]
  apply (liminf_le_liminf (v := fun n : ℕ => (prefixCount E n : ℝ)/n/2 +
    ((T + Nat.log2 n + 1 : ℕ) : ℝ)/n) _
    (isBoundedUnder_of ⟨0,fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩)
    hlim.isCoboundedUnder_ge).trans hlim.liminf_eq.le
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have hh : 2 * (prefixCount D n : ℝ) ≤ prefixCount E n + 2 * ((T+Nat.log2 n+1 : ℕ) : ℝ) := by
    exact_mod_cast hcount T hT n
  change (prefixCount D n : ℝ)/n ≤ _
  field_simp
  linarith

end GenLimit.DenseGeneration.PartialOptimality
