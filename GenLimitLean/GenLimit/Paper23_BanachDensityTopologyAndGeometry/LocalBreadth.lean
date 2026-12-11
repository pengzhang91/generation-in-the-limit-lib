import GenLimit.Paper23_BanachDensityTopologyAndGeometry.FixedShapeDensity
import GenLimit.Paper23_BanachDensityTopologyAndGeometry.MovingCubes

/-! The finite-rank near-half theorem of Jon Kleinberg and Fan Wei's later
paper *Characterizing Local Breadth in Language Generation*
(arXiv:2611.14887v1, Theorem 8.2), stated as a named proposition in this
library's notation. It is not proved here. It is taken as an explicit
hypothesis by the log-power cases of P23 Theorem 5.5 and Corollary 5.6 and by
the corrected Corollary 5.7 in `Results/Additional.lean`. The authors'
released Lean proof is replayed separately by
`scripts/check_p23_power_filter.py` (see `External/Paper23PowerFilter.lean`). -/
namespace GenLimit.KleinbergWei.Banach.LocalBreadth

open Set Filter Real
open scoped Classical ENNReal
noncomputable section

/-- Definition 1.4 of arXiv:2611.14887v1 with threshold
`h_τ(V) = log^(1+τ)(2+V)`. Rectangles are nonempty lattice boxes, possibly
with singleton sides, and `V` counts their lattice sites. The level `s` runs
over the natural numbers. The inner infimum is monotone in `s`, so the
supremum is the source limit. An empty infimum is `⊤` here and `1` in the
source; both satisfy every lower bound at most one. -/
def filteredDensity {d : ℕ} (τ : ℝ) (O K : Set (Lattice d)) : ℝ≥0∞ :=
  ⨆ n : ℕ, ⨅ Q : {Q : Lattice d × Lattice d // (∀ i, Q.1 i ≤ Q.2 i) ∧
      (n:ℝ) * (LogPowerCriterion.logSites Q)^(1+τ) ≤ (Rectangles.box K Q.1 Q.2).card},
    ((Rectangles.box (O ∩ K) Q.val.1 Q.val.2).card : ℝ≥0∞) / (Rectangles.box K Q.val.1 Q.val.2).card

/-- The member `C z` has a finite Cantor–Bendixson point rank in the
finite-evidence topology on the family `range C`. -/
def HasFinitePointRank (C : LanguageFamily) (z : ℕ) : Prop :=
  ∃ r, (⟨C z, mem_range_self z⟩ : TowerTopology.Point (range C)) ∈ TowerTopology.cbLevel (range C) r

/-- **Theorem 8.2** of Jon Kleinberg and Fan Wei, *Characterizing Local
Breadth in Language Generation*, arXiv:2611.14887v1 (finite-rank near-half
guarantee). Fix `d ≥ 2`, `τ > 0`, `0 < ε < 1/2`, and a nonempty countable
family `X` of infinite subsets of `ℤ^d`. There is one generator that is
universally eventually valid on `X` such that every target `K ∈ X` of finite
Cantor–Bendixson point rank has `δ_{h_τ}(O, K) ≥ 1/2 − ε` on every full
enumeration. No common bound on the ranks is required.

Encoding. The family is `X = {e '' C z}` for an injective `e : ℕ → ℤ^d`;
taking `e` bijective gives every countable family. As `e` is injective, the
finite-evidence topology and point ranks of `X` are those of `range C`. A
full enumeration has range exactly the target and may repeat. Following the
source's model conventions, every output is fresh against all earlier inputs
and outputs, and all but finitely many outputs lie in the target. -/
def Theorem82 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ τ ε : ℝ, 0 < τ → 0 < ε → ε < 1/2 →
  ∀ e : ℕ → Lattice d, Function.Injective e →
  ∀ C : LanguageFamily, (∀ z, (C z).Infinite) →
  ∃ G : List (Lattice d) → Lattice d, ∀ z (s : ℕ → Lattice d), range s = e '' C z →
    (∀ t, (∀ i ≤ t, s i ≠ cubePlay G s t) ∧ ∀ i < t, cubePlay G s i ≠ cubePlay G s t) ∧
    (∃ T, ∀ t ≥ T, cubePlay G s t ∈ e '' C z) ∧
    (HasFinitePointRank C z →
      ENNReal.ofReal (1/2-ε) ≤ filteredDensity τ (range (cubePlay G s)) (e '' C z))

/-- A family of finite Cantor–Bendixson rank gives every member a finite
point rank. -/
theorem hasFinitePointRank_of_finiteRank {C : LanguageFamily} {R : ℕ}
    (rank : TowerTopology.FiniteRankAtMost (range C) R) (z : ℕ) : HasFinitePointRank C z := by
  let p : TowerTopology.Point (range C) := ⟨C z, mem_range_self z⟩
  have ex : ∃ n, p ∉ TowerTopology.cbDerivative (range C) n :=
    ⟨R, by simp [show TowerTopology.cbDerivative (range C) R = ∅ from rank]⟩
  have least : ∀ m < Nat.find ex, p ∈ TowerTopology.cbDerivative (range C) m :=
    fun m hm => not_not.mp (Nat.find_min ex hm)
  rcases h : Nat.find ex with _ | r
  · exact absurd (by simp : p ∈ TowerTopology.cbDerivative (range C) 0) (h ▸ Nat.find_spec ex)
  · exact ⟨r, least r (by omega), h ▸ Nat.find_spec ex⟩

private theorem logSites_pos {d : ℕ} (Q : Lattice d × Lattice d) :
    0 < LogPowerCriterion.logSites Q := by
  unfold LogPowerCriterion.logSites
  apply Real.log_pos
  have : (0:ℝ) ≤ ((Finset.Icc Q.1 Q.2).card:ℝ) := Nat.cast_nonneg _
  linarith

/-- A lower bound on the later density gives the level estimates used by
`FixedShape.rectangular_of_site_power_tests`. -/
theorem levels {d : ℕ} {τ a : ℝ} {O K : Set (Lattice d)}
    (lower : ENNReal.ofReal a ≤ filteredDensity τ O K) :
    ∀ b : ℝ, 0 ≤ b → b < a → ∃ c : ℝ, 0 < c ∧ ∀ Q : Lattice d × Lattice d,
      (∀ i, Q.1 i < Q.2 i) →
      c*(LogPowerCriterion.logSites Q)^(1+τ) ≤ (Rectangles.box K Q.1 Q.2).card →
      b ≤ ((Rectangles.box (O ∩ K) Q.1 Q.2).card:ℝ)/(Rectangles.box K Q.1 Q.2).card := by
  intro b hb ba
  have lt : ENNReal.ofReal b < filteredDensity τ O K :=
    lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr ba) lower
  obtain ⟨n, hn⟩ := lt_iSup_iff.mp lt
  refine ⟨n+1, by positivity, fun Q wide heavy => ?_⟩
  have hpos : 0 < (LogPowerCriterion.logSites Q)^(1+τ) := Real.rpow_pos_of_pos (logSites_pos Q) _
  have adm : (∀ i, Q.1 i ≤ Q.2 i) ∧
      (n:ℝ) * (LogPowerCriterion.logSites Q)^(1+τ) ≤ (Rectangles.box K Q.1 Q.2).card :=
    ⟨fun i => (wide i).le, le_trans (by nlinarith) heavy⟩
  have h1 := lt_of_lt_of_le hn (iInf_le _ ⟨Q, adm⟩)
  have ypos : (0:ℝ) < (Rectangles.box K Q.1 Q.2).card :=
    lt_of_lt_of_le (by positivity) heavy
  have eq : ((Rectangles.box (O ∩ K) Q.1 Q.2).card : ℝ≥0∞) / (Rectangles.box K Q.1 Q.2).card =
      ENNReal.ofReal (((Rectangles.box (O ∩ K) Q.1 Q.2).card:ℝ)/(Rectangles.box K Q.1 Q.2).card) := by
    rw [ENNReal.ofReal_div_of_pos ypos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  rw [eq] at h1
  exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb).mp h1).le

/-- Under the later theorem, one generator in any dimension at least two
attains `1/2 − ε` for every source filter dominating a fixed positive power
of the logarithm, on every finite-rank family. -/
theorem generation_power (later : Theorem82) {d : ℕ} (hd : 2 ≤ d) (e : ℕ → Lattice d)
    (inj : Function.Injective e) (C : LanguageFamily) (inf : ∀ z, (C z).Infinite)
    {n : ℕ} (rank : TowerTopology.FiniteRankAtMost (range C) n)
    {τ ε : ℝ} (ht : 0 < τ) (he : 0 < ε) :
    ∃ G : List (Lattice d) → Lattice d, ∀ z s, range s = e '' C z →
      cubeValid G s (e '' C z) ∧ ∀ (f : ℕ → ℝ) (B : ℝ),
        (∀ᶠ V : ℕ in atTop, (log V)^τ ≤ B*f V) →
        ENNReal.ofReal (1/2-ε) ≤ filteredRectangularDensity f (range (cubePlay G s)) (e '' C z) := by
  let q := min (ε/2) (1/4)
  have qp : 0 < q := lt_min (by linarith) (by norm_num)
  have qe : q ≤ ε := (min_le_left ..).trans (by linarith)
  have small : q < 1/2 := lt_of_le_of_lt (min_le_right ..) (by norm_num)
  obtain ⟨G, works⟩ := later d hd τ q ht qp small e inj C inf
  refine ⟨G, fun z s full => ?_⟩
  obtain ⟨fresh, ⟨T, member⟩, dens⟩ := works z s full
  refine ⟨⟨T, fun t ht => ⟨member t ht, (fresh t).1, (fresh t).2⟩⟩, fun f B dom => ?_⟩
  have lower := dens (hasFinitePointRank_of_finiteRank rank z)
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans
    (FixedShape.rectangular_of_site_power_tests _ _ f ht.le dom (levels lower))

end
end GenLimit.KleinbergWei.Banach.LocalBreadth
