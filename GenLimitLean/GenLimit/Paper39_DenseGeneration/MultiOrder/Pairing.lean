import GenLimit.Paper39_DenseGeneration.MultiOrder.Partition
import GenLimit.Support.TurnTaking.Announcements
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Prefix credits for paired blocks

Section 5.1 and Lemmas 5.6 and D.4 use the same argument inside each
reserved block. The response rule at the first adversary visit guarantees
one generator-first element per pair. Crossing pairs can cost one prefix
element each. A creation trigger can cost one further element.
-/

namespace GenLimit.DenseGeneration.MultiOrder

open Filter
open scoped Classical Topology

/-- Whenever the adversary visits a pair and the other member is still fresh,
the generator immediately outputs that member. -/
def RepliesToPair (a g : ℕ → ℕ) (G : Finset ℕ) : Prop :=
  ∀ t, a t ∈ G → ∀ y ∈ G, y ≠ a t →
    (∀ u < t, a u ≠ y) → (∀ u < t, g u ≠ y) → g t = y

private theorem win_of_earlier_visit {a g : ℕ → ℕ} {G : Finset ℕ}
    (reply : RepliesToPair a g G) {x y : ℕ} (hx : x ∈ G) (hy : y ∈ G)
    (hne : y ≠ x) (hxr : x ∈ Set.range a) (hyr : y ∈ Set.range a)
    (hlt : firstAnnouncementTime a x < firstAnnouncementTime a y) :
    y ∈ GeneratorFirst a g := by
  let t := firstAnnouncementTime a x
  have hax : a t = x := firstAnnouncementTime_spec hxr
  have hno (u : ℕ) (hu : u ≤ t) : a u ≠ y := fun h =>
    (Nat.not_lt_of_ge (firstAnnouncementTime_min hyr h)) (lt_of_le_of_lt hu hlt)
  by_cases hg : ∃ u < t, g u = y
  · obtain ⟨u,hu,heq⟩ := hg
    exact ⟨u,heq,fun r hr => hno r (hr.trans hu.le)⟩
  · push_neg at hg
    exact ⟨t, reply t (hax ▸ hx) y hy (hax ▸ hne) (fun u hu => hno u hu.le) hg, hno⟩

theorem pair_has_win {a g : ℕ → ℕ} {G : Finset ℕ} (hc : G.card = 2)
    (hr : (G : Set ℕ) ⊆ Set.range a) (reply : RepliesToPair a g G) :
    ∃ x ∈ G, x ∈ GeneratorFirst a g := by
  obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp hc
  have hx : x ∈ ({x,y} : Finset ℕ) := by simp
  have hy : y ∈ ({x,y} : Finset ℕ) := by simp
  rcases lt_trichotomy (firstAnnouncementTime a x) (firstAnnouncementTime a y) with h | h | h
  · exact ⟨y,hy,win_of_earlier_visit reply hx hy hxy.symm (hr hx) (hr hy) h⟩
  · exact (hxy ((firstAnnouncementTime_spec (hr hx)).symm.trans
      ((congrArg a h).trans (firstAnnouncementTime_spec (hr hy))))).elim
  · exact ⟨x,hx,win_of_earlier_visit reply hy hx hxy (hr hy) (hr hx) h⟩

private theorem card_filter_partition {A : Finset ℕ} (P : Finpartition A) (p : ℕ → Prop) [DecidablePred p] :
    (A.filter p).card = ∑ G ∈ P.parts, (G.filter p).card := by
  classical
  conv_lhs => rw [← P.biUnion_parts, Finset.filter_biUnion]
  apply Finset.card_biUnion
  intro X hX Y hY hne
  exact (P.disjoint hX hY hne).mono (Finset.filter_subset ..) (Finset.filter_subset ..)

/-- The finite prefix inequality before charging for the optional trigger. -/
theorem pair_prefix_count {A : Finset ℕ} (P : Finpartition A) (rank : ℕ → ℕ)
    (D : Set ℕ) (n : ℕ) (hp : ∀ G ∈ P.parts, G.card = 2)
    (hw : ∀ G ∈ P.parts, ∃ x ∈ G, x ∈ D) :
    (A.filter (fun x => rank x < n)).card ≤
      2 * (A.filter (fun x => rank x < n ∧ x ∈ D)).card + crossingNumber P rank n := by
  classical
  rw [card_filter_partition P (fun x => rank x < n),
    card_filter_partition P (fun x => rank x < n ∧ x ∈ D), Finset.mul_sum,
    crossingNumber, Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro G hG
  obtain ⟨w,hwG,hwD⟩ := hw G hG
  obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp (hp G hG)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hwG
  rcases hwG with hwG | hwG <;> subst w <;>
    by_cases hx : rank x < n <;> by_cases hy : rank y < n <;>
    simp_all [Crossed, Finset.filter_insert, Finset.filter_singleton] <;>
    split_ifs <;> simp_all

/-- The loss factor in the fixed and variable paired-block estimates. -/
noncomputable def pairedFactor (k m : ℕ) : ℝ :=
  1 - (4 * ((k : ℝ) * m + 1) ^ (1 - 1/(k : ℝ)) + 1) / m

/-- The convergence assertion for the loss factor of Theorem 5.3. -/
theorem tendsto_pairedFactor {k : ℕ} (hk : 0 < k) :
    Filter.Tendsto (pairedFactor k) Filter.atTop (nhds 1) := by
  let b (m : ℕ) : ℝ := (k : ℝ)*m + 1
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hb : Filter.Tendsto b Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_add (Filter.Tendsto.const_mul_atTop hkR tendsto_natCast_atTop_atTop)
      tendsto_const_nhds
  have hpow := (tendsto_rpow_neg_atTop (y := (1 : ℝ)/k) (by positivity)).comp hb
  have hinv : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / (m : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hrat : Filter.Tendsto (fun m : ℕ => b m / m) Filter.atTop (nhds (k : ℝ)) := by
    apply (show Filter.Tendsto (fun m : ℕ => (k : ℝ) + 1 / m) _ _ by
      simpa using tendsto_const_nhds.add hinv).congr'
    filter_upwards [Filter.eventually_gt_atTop 0] with m hm
    dsimp [b]
    field_simp
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (((hpow.mul hrat).const_mul 4).add hinv)
  apply (show Filter.Tendsto (fun m : ℕ =>
    1 - (4 * (b m ^ (-(1 / (k : ℝ))) * (b m / m)) + 1 / m)) _ (nhds 1) by
      simpa only [Function.comp_apply, zero_mul, mul_zero, add_zero, sub_zero] using hlim).congr'
  apply Filter.Eventually.of_forall
  intro m
  have hbpos : 0 < b m := by dsimp [b]; positivity
  change _ = 1 - (4 * b m ^ (1 - 1/(k : ℝ)) + 1) / m
  rw [sub_eq_add_neg (1 : ℝ) (1/(k : ℝ)), Real.rpow_add hbpos, Real.rpow_one]
  ring

/-- Lemma 5.6's block estimate (also D.4 with `m` equal to the local
head size). The head condition is used through the resulting cardinality
bound. `C` contains the block and at most one additional trigger. -/
theorem paired_block_estimate {A C : Finset ℕ} {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (rank : Fin k → ℕ ↪ ℕ) (P : Finpartition A)
    (hp : ∀ G ∈ P.parts, G.card = 2)
    (hc : ∀ i : Fin k, ∀ n, (crossingNumber P (rank i) n : ℝ) ≤
      4 * ((A.card / 2 : ℕ) : ℝ) ^ (1 - 1/(k : ℝ)))
    (hsize : A.card ≤ k*m+1) (htrigger : (C \ A).card ≤ 1)
    {a g : ℕ → ℕ} (hvisit : (A : Set ℕ) ⊆ Set.range a)
    (hresponse : ∀ G ∈ P.parts, RepliesToPair a g G)
    (i : Fin k) (n : ℕ) (hhead : m ≤ (C.filter (fun x => rank i x < n)).card) :
    (1/2 : ℝ) * pairedFactor k m * (C.filter (fun x => rank i x < n)).card ≤
      ((A.filter (fun x => rank i x < n ∧ x ∈ GeneratorFirst a g)).card : ℝ) := by
  classical
  let T : ℕ → Prop := fun x => rank i x < n
  let W : ℕ → Prop := fun x => T x ∧ x ∈ GeneratorFirst a g
  let z : ℝ := 1 - 1/(k : ℝ)
  let E := 4 * ((k : ℝ)*m + 1)^z + 1
  have hz : 0 ≤ z := sub_nonneg.mpr ((div_le_one (by exact_mod_cast hk)).2 (by exact_mod_cast hk))
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hpfx : (A.filter T).card ≤ 2 * (A.filter W).card + crossingNumber P (rank i) n :=
    pair_prefix_count P _ _ n hp (fun G hG =>
      pair_has_win (hp G hG) (fun _ hx => hvisit (P.subset hG hx)) (hresponse G hG))
  have hsub : C.filter T ⊆ A.filter T ∪ (C \ A) := by
    intro x hx
    obtain ⟨hxC,hxT⟩ := Finset.mem_filter.mp hx
    by_cases hxA : x ∈ A
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxA,hxT⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxC,hxA⟩)
  have hC := (Finset.card_le_card hsub).trans (Finset.card_union_le ..)
  have hcount : ((C.filter T).card : ℝ) ≤ 2 * (A.filter W).card + crossingNumber P (rank i) n + 1 := by
    exact_mod_cast (show (C.filter T).card ≤ 2*(A.filter W).card + crossingNumber P (rank i) n + 1 by omega)
  have hbase : ((A.card/2 : ℕ) : ℝ) ≤ (k : ℝ)*m+1 := by
    exact_mod_cast (Nat.div_le_self _ _).trans hsize
  have hbound : (crossingNumber P (rank i) n : ℝ) + 1 ≤ E := by
    dsimp only [E]
    linarith [hc i n, Real.rpow_le_rpow (by positivity) hbase hz]
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hheadR : (m : ℝ) ≤ (C.filter T).card := by exact_mod_cast hhead
  have hpen : E ≤ (E / m) * (C.filter T).card := by
    calc
      E = E / m * m := (div_mul_cancel₀ _ hmR.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hheadR (div_nonneg hE hmR.le)
  change 1/2 * (1-E/m) * ((C.filter T).card : ℝ) ≤ ((A.filter W).card : ℝ)
  linarith

end GenLimit.DenseGeneration.MultiOrder
