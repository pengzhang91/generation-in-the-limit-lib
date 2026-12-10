import GenLimit.Paper48_BeyondAdversarialGeneration.Proofs.Transport
import GenLimit.Support.EnumerationProgress
import GenLimit.Core.NaturalDensity
import GenLimit.Support.Asymptotics.SparseSquares

/-!
# Beyond adversarial generation: signalling by descents (Theorems 3.1, D.2, D.3, Lemma B.4) and Appendix C

The generator of Theorem 3.1 and Lemma B.4 reads only the times at which the
example sequence decreases. Started at time `k`, it outputs `g` of the first
`k` examples until the first descent; afterwards, if the last two descents
are at paper times `d' < d`, it outputs `d - d' - 2` (with `d' = k` before
the second descent). The paper outputs `d - d' - 1`; the extra `1` makes every
stage contain at least one rising example, so that a signal `0` can also be
sent.

The adversary of the active model sends a target string `s` by a stage of
`s + 1` increasing padding strings followed by the previous signal, which is
smaller than all of them. Taking the padding from a sparse part of the target
(positions `2^j` of its increasing enumeration) makes the signals a set of
lower density `1` (Appendix D).

Appendix C: an injective choice of one signal string per language identifies
the language from the first example (Theorem C.2), and then the generator can
list the rest of the language without repetition.
-/

namespace GenLimit.BeyondAdversarialGeneration.Proofs

open GenLimit.BeyondAdversarialGeneration GenLimit.Support

universe u

variable {α : Type u}

/-- Paper time `j ≥ 2` of the history `xs` is a descent: `x_j < x_{j-1}`
(zero-based `xs (j - 1) < xs (j - 2)`). -/
def IsDescentAt {t : ℕ} (xs : Fin t → ℕ) (j : ℕ) : Prop :=
  ∃ h : j - 1 < t, 2 ≤ j ∧ xs ⟨j - 1, h⟩ < xs ⟨j - 2, by omega⟩

/-- The largest descent time `j` with `k < j ≤ n`, or `0` if there is none. -/
noncomputable def lastDescent (k : ℕ) {t : ℕ} (xs : Fin t → ℕ) (n : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (fun j => k < j ∧ IsDescentAt xs j) n

/-- The descent-signalling generator started at time `k` with initial guess `g`. -/
noncomputable def descentGenerator (k : ℕ) (g : (Fin k → ℕ) → ℕ) : Generic.Generator ℕ :=
  fun t xs =>
    if hkt : k ≤ t then
      if lastDescent k xs t = 0 then g fun i => xs ⟨i, lt_of_lt_of_le i.2 hkt⟩
      else
        lastDescent k xs t -
          (if lastDescent k xs (lastDescent k xs t - 1) = 0 then k
            else lastDescent k xs (lastDescent k xs t - 1)) - 2
    else 0

/-- A staged stream for `descentGenerator k`: stage `i + 1` ends at paper time
`d (i + 1) = d i + s (i + 1) + 2`, and the descents after time `k` are exactly
the stage ends. -/
structure IsStaged (k : ℕ) (x : Generic.Stream ℕ) (d s : ℕ → ℕ) : Prop where
  d_zero : d 0 = k
  d_succ : ∀ i, d (i + 1) = d i + s (i + 1) + 2
  descent_iff : ∀ j, k < j → (x (j - 1) < x (j - 2) ↔ ∃ i, j = d (i + 1))

theorem IsStaged.d_strictMono {k : ℕ} {x : Generic.Stream ℕ} {d s : ℕ → ℕ}
    (hx : IsStaged k x d s) : StrictMono d :=
  strictMono_nat_of_lt_succ fun i => by rw [hx.d_succ]; omega

/-- On a staged stream, the descents after time `k` up to time `t` are the stage ends. -/
theorem isDescent_staged_iff {k : ℕ} (hk : 1 ≤ k) {x : Generic.Stream ℕ} {d s : ℕ → ℕ}
    (hx : IsStaged k x d s) {t j : ℕ} (hjt : j ≤ t) :
    (k < j ∧ IsDescentAt (fun i : Fin t => x i) j) ↔ (k < j ∧ ∃ i, j = d (i + 1)) := by
  constructor
  · rintro ⟨hkj, _, _, hlt⟩
    exact ⟨hkj, (hx.descent_iff j hkj).mp hlt⟩
  · rintro ⟨hkj, h⟩
    exact ⟨hkj, by omega, by omega, (hx.descent_iff j hkj).mpr h⟩

theorem lastDescent_staged_eq {k : ℕ} (hk : 1 ≤ k) {x : Generic.Stream ℕ} {d s : ℕ → ℕ}
    (hx : IsStaged k x d s) {t n i : ℕ} (hnt : n ≤ t) (h1 : d (i + 1) ≤ n) (h2 : n < d (i + 2)) :
    lastDescent k (fun i : Fin t => x i) n = d (i + 1) := by
  classical
  have hmono := hx.d_strictMono
  unfold lastDescent
  rw [Nat.findGreatest_eq_iff]
  refine ⟨h1, fun _ => ?_, fun j hj hjn => ?_⟩
  · refine (isDescent_staged_iff hk hx (h1.trans hnt)).mpr ⟨?_, i, rfl⟩
    have := hmono (Nat.zero_lt_succ i)
    rw [hx.d_zero] at this
    exact this
  · rw [isDescent_staged_iff hk hx (hjn.trans hnt)]
    rintro ⟨-, i', rfl⟩
    have a := hmono.lt_iff_lt.mp hj
    have b := hmono.lt_iff_lt.mp (lt_of_le_of_lt hjn h2)
    omega

theorem lastDescent_staged_zero {k : ℕ} (hk : 1 ≤ k) {x : Generic.Stream ℕ} {d s : ℕ → ℕ}
    (hx : IsStaged k x d s) {t n : ℕ} (hnt : n ≤ t) (h : n < d 1) :
    lastDescent k (fun i : Fin t => x i) n = 0 := by
  classical
  have hmono := hx.d_strictMono
  unfold lastDescent
  rw [Nat.findGreatest_eq_zero_iff]
  intro j _ hjn
  rw [isDescent_staged_iff hk hx (hjn.trans hnt)]
  rintro ⟨-, i', rfl⟩
  have : d 1 ≤ d (i' + 1) := hmono.monotone (by omega)
  omega

/-- SG1: the outputs of the descent generator on a staged stream. -/
theorem descentGenerator_output_staged {k : ℕ} (hk : 1 ≤ k) (g : (Fin k → ℕ) → ℕ)
    {x : Generic.Stream ℕ} {d s : ℕ → ℕ} (hx : IsStaged k x d s) :
    (∀ t, k ≤ t → t < d 1 → Generic.output (descentGenerator k g) x t = g fun i => x i) ∧
      ∀ i t, d (i + 1) ≤ t → t < d (i + 2) →
        Generic.output (descentGenerator k g) x t = s (i + 1) := by
  have hmono := hx.d_strictMono
  constructor
  · intro t hkt ht
    simp only [Generic.output, descentGenerator, dif_pos hkt,
      lastDescent_staged_zero hk hx le_rfl ht, if_true]
  · intro i t h1 h2
    have hkt : k ≤ t := by
      have := hmono.monotone (Nat.zero_le (i + 1))
      rw [hx.d_zero] at this
      omega
    have hd1 : k < d (i + 1) := by
      have := hmono (Nat.zero_lt_succ i)
      rwa [hx.d_zero] at this
    have hL := lastDescent_staged_eq hk hx le_rfl h1 h2
    simp only [Generic.output, descentGenerator, dif_pos hkt, hL]
    rw [if_neg (by omega)]
    rcases i with _ | i
    · simp only [zero_add] at h1 h2 hd1 ⊢
      have hd2 : d 1 < d 2 := hmono (by norm_num)
      have e1 : d 1 = k + s 1 + 2 := by
        have := hx.d_succ 0
        rw [hx.d_zero] at this
        simpa using this
      rw [lastDescent_staged_zero hk hx (t := t) (n := d 1 - 1) (by omega) (by omega), if_pos rfl]
      omega
    · have e2 : d (i + 2) = d (i + 1 + 1) := rfl
      have hlt : d (i + 1) < d (i + 1 + 1) := hmono (by omega)
      have hprev := lastDescent_staged_eq hk hx (t := t) (n := d (i + 1 + 1) - 1) (i := i)
        (by omega) (by omega) (by omega)
      have hne : d (i + 1) ≠ 0 := by
        have := hmono (show 0 < i + 1 by omega)
        rw [hx.d_zero] at this
        omega
      rw [hprev, if_neg hne]
      have := hx.d_succ (i + 1)
      omega

/-! ### Stages: decomposing positions by consecutive block lengths -/

theorem exists_stage (a : ℕ → ℕ) (ha : ∀ i, 1 ≤ a i) (n : ℕ) :
    ∃ i r, r < a i ∧ n = ∑ l ∈ Finset.range i, a l + r := by
  induction n with
  | zero => exact ⟨0, 0, ha 0, by simp⟩
  | succ n ih =>
    obtain ⟨i, r, hr, rfl⟩ := ih
    by_cases h : r + 1 < a i
    · exact ⟨i, r + 1, h, by ring⟩
    · refine ⟨i + 1, 0, ha (i + 1), ?_⟩
      rw [Finset.sum_range_succ]
      omega

theorem sum_range_lt_of_lt (a : ℕ → ℕ) {i i' r : ℕ} (hr : r < a i) (h : i < i') :
    ∑ l ∈ Finset.range i, a l + r < ∑ l ∈ Finset.range i', a l := by
  have h1 : ∑ l ∈ Finset.range (i + 1), a l ≤ ∑ l ∈ Finset.range i', a l :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (show i + 1 ≤ i' by omega))
  rw [Finset.sum_range_succ] at h1
  omega

theorem stage_unique (a : ℕ → ℕ) {i r i' r' : ℕ} (hr : r < a i) (hr' : r' < a i')
    (h : ∑ l ∈ Finset.range i, a l + r = ∑ l ∈ Finset.range i', a l + r') : i = i' ∧ r = r' := by
  rcases lt_trichotomy i i' with hi | rfl | hi
  · have := sum_range_lt_of_lt a hr hi
    omega
  · exact ⟨rfl, by omega⟩
  · have := sum_range_lt_of_lt a hr' hi
    omega

/-! ### A sparse set of padding strings -/

theorem upperDensity_squarePositions_zero {K : Set ℕ} (hK : K.Infinite) (F : Set ℕ)
    (hF : ∀ v ∈ F, ∃ j, Nat.nth (· ∈ K) (j * j) = v) :
    (KleinbergWei.OrderedLanguage.increasing K hK).upperDensity F = 0 := by
  classical
  let Kord := KleinbergWei.OrderedLanguage.increasing K hK
  have hbound : ∀ n, Kord.prefixRatio F n ≤ ((Nat.sqrt n : ℝ) + 1) / n := by
    intro n
    by_cases hn : n = 0
    · simp [hn]
    rw [KleinbergWei.OrderedLanguage.prefixRatio, if_neg hn]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    have hc : Kord.prefixCount F n ≤ Nat.count SparseSquares.IsSquare n := by
      rw [Nat.count_eq_card_filter_range]
      unfold KleinbergWei.OrderedLanguage.prefixCount
      apply Finset.card_le_card
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
      refine ⟨hi.1, ?_⟩
      obtain ⟨j, hj⟩ := hF _ hi.2
      exact ⟨j, Nat.nth_injective hK hj⟩
    have hc' := hc.trans (SparseSquares.count_isSquare_le_sqrt_add_one n)
    exact_mod_cast hc'
  have ht : Filter.Tendsto (fun n : ℕ => ((Nat.sqrt n : ℝ) + 1) / n) Filter.atTop (nhds 0) := by
    have h₂ : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / n) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa [add_div] using SparseSquares.natSqrt_div_self_tendsto_zero.add h₂
  exact (squeeze_zero (Kord.prefixRatio_nonneg F) hbound ht).limsup_eq

/-- SG2: every infinite `K ⊆ ℕ` has a staged enumeration extending a given
injective prefix `p` from `K`, with first signal any `s₀ ∈ K` outside the
prefix, every signal presented exactly at the end of the next stage, and the
later signals of lower density `1` in `K`. -/
theorem exists_staged_enumeration (k : ℕ) (hk : 1 ≤ k) {K : Set ℕ} (hK : K.Infinite)
    (p : Fin k → ℕ) (hp : Function.Injective p) (hpK : ∀ i, p i ∈ K) (s₀ : ℕ) (hs₀ : s₀ ∈ K)
    (hs₀p : s₀ ∉ Set.range p) :
    ∃ x d s, HallucinationRates.Enumeration x K ∧ (∀ i : Fin k, x i = p i) ∧
      IsStaged k x d s ∧ s 0 = s₀ ∧ (∀ i, s i ∈ K) ∧ (∀ i, x (d (i + 1) - 1) = s i) ∧
      1 ≤ (KleinbergWei.OrderedLanguage.increasing K hK).lowerDensity
        (Set.range fun i => s (i + 1)) := by
  classical
  -- the bound `M` and the padding set `F`
  let M := s₀ + ∑ i, p i
  have hpM : ∀ i, p i ≤ M := fun i =>
    (Finset.single_le_sum (fun j _ => Nat.zero_le (p j)) (Finset.mem_univ i)).trans
      (Nat.le_add_left _ _)
  have hs₀M : s₀ ≤ M := Nat.le_add_right _ _
  let y := Nat.nth (· ∈ K)
  have hymono : StrictMono y := Nat.nth_strictMono hK
  let F : Set ℕ := {v | M < v ∧ ∃ j, y (j * j) = v}
  have hFK : ∀ v ∈ F, v ∈ K := by
    rintro v ⟨-, j, rfl⟩
    exact Nat.nth_mem_of_infinite hK _
  have hFinf : F.Infinite := by
    have hinj : Function.Injective fun j => y ((j + M + 1) * (j + M + 1)) :=
      fun a b h => by
        have := hymono.injective h
        nlinarith
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨j, rfl⟩
    refine ⟨?_, _, rfl⟩
    have := hymono.id_le ((j + M + 1) * (j + M + 1))
    simp only [id] at this
    show M < y ((j + M + 1) * (j + M + 1))
    nlinarith
  let f := Nat.nth (· ∈ F)
  have hfmono : StrictMono f := Nat.nth_strictMono hFinf
  have hfF : ∀ j, f j ∈ F := Nat.nth_mem_of_infinite hFinf
  have hfM : ∀ j, M < f j := fun j => (hfF j).1
  -- the signal set `S`
  let S : Set ℕ := {v | v ∈ K ∧ v ∉ Set.range p ∧ v ≠ s₀ ∧ v ∉ F}
  have hSeq : S = ((KleinbergWei.OrderedLanguage.increasing K hK).carrier \ F) \ (Set.range p ∪ {s₀}) := by
    ext v
    simp only [S, Set.mem_setOf_eq, Set.mem_diff, Set.mem_union, Set.mem_singleton_iff]
    show _ ↔ (v ∈ K ∧ v ∉ F) ∧ ¬(v ∈ Set.range p ∨ v = s₀)
    tauto
  have hSdens : (KleinbergWei.OrderedLanguage.increasing K hK).lowerDensity S = 1 := by
    rw [hSeq, KleinbergWei.OrderedLanguage.lowerDensity_diff_finite _ _
      ((Set.finite_range p).union (Set.finite_singleton s₀)),
      KleinbergWei.OrderedLanguage.lowerDensity_diff,
      upperDensity_squarePositions_zero hK F (fun v hv => hv.2)]
    ring
  have hSinf : S.Infinite := by
    intro hfin
    have := (KleinbergWei.OrderedLanguage.increasing K hK).lowerDensity_eq_zero_of_finite hfin
    rw [hSdens] at this
    norm_num at this
  let σ := Nat.nth (· ∈ S)
  have hσmono : StrictMono σ := Nat.nth_strictMono hSinf
  have hσS : ∀ i, σ i ∈ S := Nat.nth_mem_of_infinite hSinf
  let s : ℕ → ℕ := fun i => if i = 0 then s₀ else σ (i - 1)
  have hs0 : s 0 = s₀ := if_pos rfl
  have hsσ : ∀ i, s (i + 1) = σ i := fun i => by simp [s]
  -- stage lengths and positions
  let a : ℕ → ℕ := fun i => s (i + 1) + 2
  let b : ℕ → ℕ := fun i => s (i + 1) + 1
  let d : ℕ → ℕ := fun i => k + ∑ l ∈ Finset.range i, a l
  let c : ℕ → ℕ := fun i => ∑ l ∈ Finset.range i, b l
  have hd_succ : ∀ i, d (i + 1) = d i + s (i + 1) + 2 := fun i => by
    simp only [d, a, Finset.sum_range_succ]
    ring
  have hc_succ : ∀ i, c (i + 1) = c i + s (i + 1) + 1 := fun i => by
    simp only [c, b, Finset.sum_range_succ]
    ring
  have hdmono : StrictMono d := strictMono_nat_of_lt_succ fun i => by rw [hd_succ]; omega
  choose st rr hrr hst using exists_stage a (fun i => by simp [a])
  have hdecode : ∀ i r, r < a i → st (∑ l ∈ Finset.range i, a l + r) = i ∧
      rr (∑ l ∈ Finset.range i, a l + r) = r := fun i r hr =>
    stage_unique a (hrr _) hr (hst _).symm
  let val : ℕ → ℕ → ℕ := fun i r => if r ≤ s (i + 1) then f (c i + r) else s i
  let x : Generic.Stream ℕ := fun n =>
    if h : n < k then p ⟨n, h⟩ else val (st (n - k)) (rr (n - k))
  have hxval : ∀ i r, r < a i → x (d i + r) = val i r := by
    intro i r hr
    have h1 : ¬ d i + r < k := by simp only [d]; omega
    have h2 : d i + r - k = ∑ l ∈ Finset.range i, a l + r := by simp only [d]; omega
    simp only [x, dif_neg h1, h2, (hdecode i r hr).1, (hdecode i r hr).2]
  have hxpos : ∀ n, k ≤ n → ∃ i r, r < a i ∧ n = d i + r := fun n hn =>
    ⟨st (n - k), rr (n - k), hrr _, by have := hst (n - k); simp only [d]; omega⟩
  -- bounds
  have hs_inj : Function.Injective s := by
    intro i j h
    rcases i with _ | i <;> rcases j with _ | j
    · rfl
    · rw [hs0, hsσ] at h
      exact absurd h.symm (hσS j).2.2.1
    · rw [hs0, hsσ] at h
      exact absurd h (hσS i).2.2.1
    · rw [hsσ, hsσ] at h
      rw [hσmono.injective h]
  have hsK : ∀ i, s i ∈ K := by
    intro i
    rcases i with _ | i
    · rw [hs0]; exact hs₀
    · rw [hsσ]; exact (hσS i).1
  have hsF : ∀ i j, s i ≠ f j := by
    intro i j h
    rcases i with _ | i
    · have := hfM j
      rw [hs0] at h
      omega
    · rw [hsσ] at h
      exact (hσS i).2.2.2 (h ▸ hfF j)
  have hpF : ∀ i j, p i ≠ f j := fun i j h => by have := hpM i; have := hfM j; omega
  have hps : ∀ i j, p i ≠ s j := by
    intro i j h
    rcases j with _ | j
    · rw [hs0] at h
      exact hs₀p ⟨i, h⟩
    · rw [hsσ] at h
      exact (hσS j).2.1 ⟨i, h⟩
  have hB1 : ∀ i, s i < f (c i + s (i + 1)) := by
    intro i
    rcases i with _ | i
    · rw [hs0]
      exact lt_of_le_of_lt hs₀M (hfM _)
    · have h1 : s (i + 1) < s (i + 1 + 1) := by rw [hsσ, hsσ]; exact hσmono (Nat.lt_succ_self i)
      have h2 := hfmono.id_le (c (i + 1) + s (i + 1 + 1))
      simp only [id] at h2
      omega
  have hB2 : ∀ i, s i < f (c (i + 1)) := by
    intro i
    have := hfmono (show c i + s (i + 1) < c (i + 1) by rw [hc_succ]; omega)
    exact (hB1 i).trans this
  have hval_inj : ∀ i r i' r', r < a i → r' < a i' → val i r = val i' r' → i = i' ∧ r = r' := by
    intro i r i' r' hr hr' h
    simp only [val] at h
    split_ifs at h with h1 h2 h2
    · have h' := hfmono.injective h
      exact stage_unique b (show r < b i by simp only [b]; omega)
        (show r' < b i' by simp only [b]; omega) h'
    · exact absurd h.symm (hsF _ _)
    · exact absurd h (hsF _ _)
    · have := hs_inj h
      subst this
      simp only [a] at hr hr'
      exact ⟨rfl, by omega⟩
  -- the enumeration
  have hxinj : Function.Injective x := by
    intro u v h
    by_cases hu : u < k <;> by_cases hv : v < k
    · simp only [x, dif_pos hu, dif_pos hv] at h
      exact congrArg Fin.val (hp h)
    · obtain ⟨i, r, hr, rfl⟩ := hxpos v (by omega)
      rw [hxval i r hr] at h
      simp only [x, dif_pos hu, val] at h
      split_ifs at h
      · exact absurd h (hpF _ _)
      · exact absurd h (hps _ _)
    · obtain ⟨i, r, hr, rfl⟩ := hxpos u (by omega)
      rw [hxval i r hr] at h
      simp only [x, dif_pos hv, val] at h
      split_ifs at h
      · exact absurd h.symm (hpF _ _)
      · exact absurd h.symm (hps _ _)
    · obtain ⟨i, r, hr, rfl⟩ := hxpos u (by omega)
      obtain ⟨i', r', hr', rfl⟩ := hxpos v (by omega)
      rw [hxval i r hr, hxval i' r' hr'] at h
      obtain ⟨rfl, rfl⟩ := hval_inj i r i' r' hr hr' h
      rfl
  have hxsig : ∀ i, x (d (i + 1) - 1) = s i := by
    intro i
    have : d (i + 1) - 1 = d i + (s (i + 1) + 1) := by rw [hd_succ]; omega
    rw [this, hxval i _ (by simp only [a]; omega)]
    simp only [val, if_neg (show ¬ s (i + 1) + 1 ≤ s (i + 1) by omega)]
  have hxrange : Set.range x = K := by
    apply Set.Subset.antisymm
    · rintro _ ⟨n, rfl⟩
      by_cases hn : n < k
      · simp only [x, dif_pos hn]; exact hpK _
      · obtain ⟨i, r, hr, rfl⟩ := hxpos n (by omega)
        rw [hxval i r hr]
        simp only [val]
        split_ifs
        · exact hFK _ (hfF _)
        · exact hsK i
    · intro v hv
      by_cases hvp : v ∈ Set.range p
      · obtain ⟨i, rfl⟩ := hvp
        exact ⟨i, by simp [x, i.2]⟩
      by_cases hvs : v = s₀
      · exact ⟨d 1 - 1, by rw [hxsig 0, hs0, hvs]⟩
      by_cases hvF : v ∈ F
      · obtain ⟨i, r, hr, hj⟩ := exists_stage b (fun i => by simp [b]) (Nat.count (· ∈ F) v)
        refine ⟨d i + r, ?_⟩
        rw [hxval i r (by simp only [a, b] at hr ⊢; omega)]
        simp only [val, if_pos (show r ≤ s (i + 1) by simp only [b] at hr; omega)]
        show f (∑ l ∈ Finset.range i, b l + r) = v
        rw [← hj]
        exact Nat.nth_count hvF
      · have hvS : v ∈ S := ⟨hv, hvp, hvs, hvF⟩
        refine ⟨d (Nat.count (· ∈ S) v + 1 + 1) - 1, ?_⟩
        rw [hxsig, hsσ]
        exact Nat.nth_count hvS
  refine ⟨x, d, s, ⟨hxinj, hxrange⟩, fun i => by simp [x, i.2], ⟨by simp [d], hd_succ, ?_⟩,
    hs0, hsK, hxsig, ?_⟩
  · -- descents are exactly the stage ends
    intro j hj
    obtain ⟨i, r, hr, hn⟩ := hxpos (j - 1) (by omega)
    have hj1 : j - 1 = d i + r := hn
    by_cases hsig : r = s (i + 1) + 1
    · -- the signal at the end of stage `i + 1`
      subst hsig
      have hjd : j = d (i + 1) := by rw [hd_succ]; omega
      have hprev : j - 2 = d i + s (i + 1) := by omega
      rw [hj1, hprev, hxval i _ hr, hxval i _ (by simp only [a]; omega)]
      simp only [val, if_neg (show ¬ s (i + 1) + 1 ≤ s (i + 1) by omega), le_refl, if_true]
      exact ⟨fun _ => ⟨i, hjd⟩, fun _ => hB1 i⟩
    · have hrle : r ≤ s (i + 1) := by simp only [a] at hr; omega
      have hnot : ¬ ∃ i', j = d (i' + 1) := by
        rintro ⟨i', hi'⟩
        have h1 : d i < d (i' + 1) := by rw [← hi']; omega
        have h2 : d (i' + 1) < d (i + 1) := by rw [← hi', hd_succ]; omega
        have := hdmono.lt_iff_lt.mp h1
        have := hdmono.lt_iff_lt.mp h2
        omega
      simp only [hnot, iff_false, not_lt]
      rw [hj1, hxval i r hr]
      simp only [val, if_pos hrle]
      rcases Nat.eq_zero_or_pos r with hr0 | hr0
      · subst hr0
        rcases i with _ | i
        · have hk2 : j - 2 = k - 1 := by simp only [d] at hj1; simp at hj1; omega
          rw [hk2]
          simp only [x, dif_pos (show k - 1 < k by omega)]
          exact (hpM _).trans (hfM _).le
        · have hprev : j - 2 = d i + (s (i + 1) + 1) := by rw [hd_succ] at hj1; omega
          rw [hprev, hxval i _ (by simp only [a]; omega)]
          simp only [val, if_neg (show ¬ s (i + 1) + 1 ≤ s (i + 1) by omega), add_zero]
          exact (hB2 i).le
      · have hprev : j - 2 = d i + (r - 1) := by omega
        rw [hprev, hxval i _ (by omega)]
        simp only [val, if_pos (show r - 1 ≤ s (i + 1) by omega)]
        exact (hfmono (show c i + (r - 1) < c i + r by omega)).le
  · -- density of the signals
    have hrange : (Set.range fun i => s (i + 1)) = S := by
      simp only [hsσ]
      exact Nat.range_nth_of_infinite hSinf
    rw [hrange, hSdens]

/-- Every time after `d 1` lies in some stage `[d (i + 1), d (i + 2))`. -/
theorem exists_stage_of_le {d : ℕ → ℕ} (hd : StrictMono d) {t : ℕ} (ht : d 1 ≤ t) :
    ∃ i, d (i + 1) ≤ t ∧ t < d (i + 2) := by
  classical
  have hex : ∃ i, t < d (i + 2) := ⟨t, lt_of_lt_of_le (show t < t + 2 by omega) (hd.id_le (t + 2))⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases h : Nat.find hex with _ | i
  · simpa using ht
  · have := Nat.find_min hex (show i < Nat.find hex by omega)
    push_neg at this
    exact this

/-- An output equal to a later example of an enumeration is correct. -/
theorem correctAt_of_output_eq {G : Generic.Generator ℕ} {K : Set ℕ} {x : Generic.Stream ℕ}
    (hx : HallucinationRates.Enumeration x K) {t m : ℕ} (h : Generic.output G x t = x m)
    (hm : t ≤ m) : Generic.CorrectAt G K x t := by
  refine ⟨h ▸ hx.2 ▸ Set.mem_range_self m, ?_⟩
  rw [h, Generic.mem_sample_iff]
  rintro ⟨s, hs, hsm⟩
  have := hx.1 hsm
  omega

/-- On a staged enumeration, the descent generator is correct from time `d 1` on. -/
theorem staged_correct_late {k : ℕ} (hk : 1 ≤ k) (g : (Fin k → ℕ) → ℕ) {K : Set ℕ}
    {x : Generic.Stream ℕ} {d s : ℕ → ℕ} (hx : HallucinationRates.Enumeration x K)
    (hst : IsStaged k x d s) (hxs : ∀ i, x (d (i + 1) - 1) = s i) {t : ℕ} (ht : d 1 ≤ t) :
    Generic.CorrectAt (descentGenerator k g) K x t := by
  obtain ⟨i, h1, h2⟩ := exists_stage_of_le hst.d_strictMono ht
  refine correctAt_of_output_eq hx (m := d (i + 2) - 1) ?_ (by omega)
  rw [(descentGenerator_output_staged hk g hst).2 i t h1 h2]
  exact (hxs (i + 1)).symm

/-- The signals `s (i + 1)` are outputs of the descent generator. -/
theorem staged_signals_subset_outputSet {k : ℕ} (hk : 1 ≤ k) (g : (Fin k → ℕ) → ℕ)
    {x : Generic.Stream ℕ} {d s : ℕ → ℕ} (hst : IsStaged k x d s) :
    (Set.range fun i => s (i + 1)) ⊆ outputSet (descentGenerator k g) x := by
  rintro _ ⟨i, rfl⟩
  have hmono := hst.d_strictMono
  have hpos : 1 ≤ d (i + 1) := by
    have := hmono (show 0 < i + 1 by omega)
    rw [hst.d_zero] at this
    omega
  refine ⟨d (i + 1) - 1, ?_⟩
  simp only
  rw [Nat.sub_add_cancel hpos]
  exact (descentGenerator_output_staged hk g hst).2 i (d (i + 1)) le_rfl (hmono (by omega))

/-- SG3: Theorem D.2 on `ℕ` for one explicit generator. -/
theorem descentGenerator_activelyGeneratesWithLowerDensity (C : Generic.LanguageClass ℕ)
    (hU : Generic.UUS C) :
    ActivelyGeneratesWithLowerDensity (descentGenerator 1 fun _ => 0) C 1 := by
  intro K hKC
  have hK := hU K hKC
  have hyK := Nat.nth_mem_of_infinite hK
  have hyinj := Nat.nth_injective hK
  obtain ⟨x, d, s, hx, -, hst, -, -, hxs, hdens⟩ :=
    exists_staged_enumeration 1 le_rfl hK (fun _ => Nat.nth (· ∈ K) 0)
      (fun a b _ => Subsingleton.elim a b) (fun _ => hyK 0) (Nat.nth (· ∈ K) 1) (hyK 1)
      (by rintro ⟨_, h⟩; exact absurd (hyinj h) (by norm_num))
  refine ⟨hK, x, hx, ⟨d 1, fun t ht => staged_correct_late le_rfl _ hx hst hxs ht⟩, ?_⟩
  exact hdens.trans (KleinbergWei.OrderedLanguage.lowerDensity_mono _
    (staged_signals_subset_outputSet le_rfl _ hst))

/-- SG4: Theorem D.3 (and Lemma B.4) on `ℕ` for one explicit generator. -/
theorem descentGenerator_activelyKGeneratesWithLowerDensity (k : ℕ) (hk : 1 ≤ k)
    {C : Generic.LanguageClass ℕ} (hU : Generic.UUS C) (g : (Fin k → ℕ) → ℕ)
    (hg : ∀ L ∈ C, ∃ y : Fin k → ℕ, Function.Injective y ∧ (∀ i, y i ∈ L) ∧
      g y ∈ L ∧ g y ∉ Set.range y) :
    ActivelyKGeneratesWithLowerDensity k (descentGenerator k g) C 1 := by
  intro K hKC
  have hK := hU K hKC
  obtain ⟨y, hyinj, hyK, hgK, hgy⟩ := hg K hKC
  obtain ⟨x, d, s, hx, hxp, hst, hs0, -, hxs, hdens⟩ :=
    exists_staged_enumeration k hk hK y hyinj hyK (g y) hgK hgy
  have hxy : (fun i : Fin k => x i) = y := funext hxp
  refine ⟨hK, x, hx, fun t hkt => ?_, ?_⟩
  · by_cases ht : d 1 ≤ t
    · exact staged_correct_late hk g hx hst hxs ht
    · refine correctAt_of_output_eq hx (m := d 1 - 1) ?_ (by omega)
      rw [(descentGenerator_output_staged hk g hst).1 t hkt (by omega), hxs 0, hs0, hxy]
  · exact hdens.trans (KleinbergWei.OrderedLanguage.lowerDensity_mono _
      (staged_signals_subset_outputSet hk g hst))

/-- SG5: Theorem 3.1. -/
theorem theorem_3_1_proof [Countable α] [Infinite α] (C : Generic.LanguageClass α)
    (hU : Generic.UUS C) : ActivelyGeneratable .R C := by
  obtain ⟨e⟩ : Nonempty (α ≃ ℕ) := nonempty_equiv_of_countable
  rw [← activelyGeneratable_rename_iff e]
  refine ⟨descentGenerator 1 fun _ => 0, fun L hL => ?_⟩
  obtain ⟨-, x, hx, hc, -⟩ := descentGenerator_activelyGeneratesWithLowerDensity _
    ((renameLanguageClass_uus_iff e C).mpr hU) L hL
  exact ⟨x, hx, hc⟩

/-- SG6: Lemma B.4. -/
theorem lemma_B_4_proof [Countable α] [Infinite α] (k : ℕ) (hk : 1 ≤ k)
    {C : Generic.LanguageClass α} (hU : Generic.UUS C) (g : (Fin k → α) → α)
    (hg : ∀ L ∈ C, ∃ y : Fin k → α, Function.Injective y ∧ (∀ i, y i ∈ L) ∧
      g y ∈ L ∧ g y ∉ Set.range y) :
    ActivelyKGeneratable .R k C := by
  obtain ⟨e⟩ : Nonempty (α ≃ ℕ) := nonempty_equiv_of_countable
  rw [← activelyKGeneratable_rename_iff e]
  let g' : (Fin k → ℕ) → ℕ := fun y => e (g fun i => e.symm (y i))
  have hg' : ∀ L ∈ renameLanguageClass e C, ∃ y : Fin k → ℕ, Function.Injective y ∧
      (∀ i, y i ∈ L) ∧ g' y ∈ L ∧ g' y ∉ Set.range y := by
    rintro _ ⟨L, hL, rfl⟩
    obtain ⟨y, hyinj, hyL, hgL, hgy⟩ := hg L hL
    refine ⟨fun i => e (y i), e.injective.comp hyinj, fun i => ⟨y i, hyL i, rfl⟩, ?_, ?_⟩
    · simp only [g', Equiv.symm_apply_apply]
      exact ⟨_, hgL, rfl⟩
    · rintro ⟨i, hi⟩
      simp only [g', Equiv.symm_apply_apply] at hi
      exact hgy ⟨i, e.injective hi⟩
  refine ⟨descentGenerator k g', fun L hL => ?_⟩
  obtain ⟨-, x, hx, hc, -⟩ := descentGenerator_activelyKGeneratesWithLowerDensity k hk
    ((renameLanguageClass_uus_iff e C).mpr hU) g' hg' L hL
  exact ⟨x, hx, hc⟩

/-- SG7: Theorem D.2. -/
theorem theorem_D_2_proof (C : Generic.LanguageClass ℕ) (hU : Generic.UUS C) :
    ∃ G : Generic.Generator ℕ, ActivelyGeneratesWithLowerDensity G C 1 :=
  ⟨_, descentGenerator_activelyGeneratesWithLowerDensity C hU⟩

/-- SG8: Theorem D.3. -/
theorem theorem_D_3_proof (k : ℕ) (hk : 1 ≤ k) (C : Generic.LanguageClass ℕ)
    (hU : Generic.UUS C) (h : ActivelyKGeneratable .R k C) :
    ∃ G : Generic.Generator ℕ, ActivelyKGeneratesWithLowerDensity k G C 1 := by
  obtain ⟨G, hG⟩ := h
  refine ⟨descentGenerator k (G k),
    descentGenerator_activelyKGeneratesWithLowerDensity k hk hU (G k) fun L hL => ?_⟩
  obtain ⟨x, hx, hc⟩ := hG L hL
  obtain ⟨hmem, hfr⟩ := hc k le_rfl
  refine ⟨fun i => x i, fun a b h => Fin.ext (hx.1 h),
    fun i => hx.2 ▸ Set.mem_range_self _, hmem, ?_⟩
  rintro ⟨i, hi⟩
  exact hfr (Generic.mem_sample_iff.mpr ⟨i, i.2, hi⟩)

/-- An infinite countable language has an enumeration starting with any
given injective prefix from it. -/
theorem exists_enumeration_extending [Countable α] {L : Set α} (hL : L.Infinite) (k : ℕ)
    (p : Fin k → α) (hp : Function.Injective p) (hpL : ∀ i, p i ∈ L) :
    ∃ x : Generic.Stream α, HallucinationRates.Enumeration x L ∧ ∀ i : Fin k, x i = p i := by
  classical
  have hR : (L \ Set.range p).Infinite := hL.diff (Set.finite_range p)
  let e := infiniteEnumeration (L \ Set.range p) hR
  have he := infiniteEnumeration_injective (L \ Set.range p) hR
  have hem := infiniteEnumeration_mem (L \ Set.range p) hR
  let x : Generic.Stream α := fun n => if h : n < k then p ⟨n, h⟩ else e (n - k)
  refine ⟨x, ⟨?_, ?_⟩, fun i => by simp [x, i.2]⟩
  · intro a b hab
    simp only [x] at hab
    split_ifs at hab with ha hb hb
    · exact congrArg Fin.val (hp hab)
    · exact absurd ⟨_, hab⟩ (hem (b - k)).2
    · exact absurd ⟨_, hab.symm⟩ (hem (a - k)).2
    · have := he hab
      omega
  · apply Set.Subset.antisymm
    · rintro _ ⟨n, rfl⟩
      simp only [x]
      split_ifs
      · exact hpL _
      · exact (hem _).1
    · intro y hy
      by_cases hyp : y ∈ Set.range p
      · obtain ⟨i, rfl⟩ := hyp
        exact ⟨i, by simp [x, i.2]⟩
      · obtain ⟨m, hm⟩ := infiniteEnumeration_surjective (L \ Set.range p) hR ⟨hy, hyp⟩
        exact ⟨m + k, by simpa [x] using hm⟩

/-- SG9: signal strings of Theorem C.2: one string of each language, all distinct. -/
theorem exists_injective_signals (F : Generic.LanguageFamily α) (hF : ∀ i, (F i).Infinite) :
    ∃ s : ℕ → α, Function.Injective s ∧ ∀ i, s i ∈ F i := by
  classical
  let pick : ℕ → Finset α → α := fun n S => ((hF n).diff S.finite_toSet).nonempty.some
  have hpick : ∀ n S, pick n S ∈ F n ∧ pick n S ∉ S := fun n S =>
    ((hF n).diff S.finite_toSet).nonempty.some_mem
  let S : ℕ → Finset α := fun n =>
    Nat.rec (motive := fun _ => Finset α) ∅ (fun n S => insert (pick n S) S) n
  have hS : ∀ m n, m < n → pick m (S m) ∈ S n := by
    intro m n hmn
    induction n with
    | zero => omega
    | succ n ih =>
      show pick m (S m) ∈ insert (pick n (S n)) (S n)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hmn with h | rfl
      · exact Finset.mem_insert_of_mem (ih h)
      · exact Finset.mem_insert_self _ _
  refine ⟨fun n => pick n (S n), fun a b hab => ?_, fun n => (hpick n (S n)).1⟩
  have hab' : pick a (S a) = pick b (S b) := hab
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact (hpick b (S b)).2 (hab' ▸ hS a b h)
  · exact (hpick a (S a)).2 (hab'.symm ▸ hS b a h)

/-- SG10: Theorem C.2. -/
theorem theorem_C_2_proof [Countable α] (F : Generic.LanguageFamily α)
    (hF : ∀ i, (F i).Infinite) : ActivelyKIdentifiable F 1 := by
  obtain ⟨s, hs, hsF⟩ := exists_injective_signals F hF
  refine ⟨fun t xs => if h : 0 < t then Function.invFun s (xs ⟨0, h⟩) else 0, fun i => ?_⟩
  obtain ⟨x, hx, hx0⟩ := exists_enumeration_extending (hF i) 1 (fun _ => s i)
    (fun a b _ => Subsingleton.elim a b) (fun _ => hsF i)
  refine ⟨x, hx, fun t ht => ?_⟩
  have h0 : x 0 = s i := hx0 0
  simp only [Generic.historyOutput, dif_pos (show 0 < t by omega)]
  rw [show x ((⟨0, by omega⟩ : Fin t) : ℕ) = s i from h0, Function.leftInverse_invFun hs i]

/-- SG11: an indexed family of infinite languages is actively `1`-generatable
without repetition (the remark after Theorem C.2). -/
theorem activelyOneGeneratable_NR_of_family [Countable α] (F : Generic.LanguageFamily α)
    (hF : ∀ i, (F i).Infinite) : ActivelyKGeneratable .NR 1 (Set.range F) := by
  classical
  obtain ⟨s, hs, hsF⟩ := exists_injective_signals F hF
  have hex : ∀ i, ∃ x : Generic.Stream α, HallucinationRates.Enumeration x (F i) ∧
      ∀ j : Fin 1, x j = s i := fun i =>
    exists_enumeration_extending (hF i) 1 (fun _ => s i)
      (fun a b _ => Subsingleton.elim a b) (fun _ => hsF i)
  choose e he he0 using hex
  have : Nonempty α := ⟨s 0⟩
  refine ⟨fun t xs => if h : 0 < t then e (Function.invFun s (xs ⟨0, h⟩)) t
    else Classical.arbitrary α, ?_⟩
  rintro _ ⟨i, rfl⟩
  refine ⟨e i, he i, fun t ht => ?_⟩
  have hout : ∀ t, 1 ≤ t → Generic.output (fun t xs => if h : 0 < t then
      e (Function.invFun s (xs ⟨0, h⟩)) t else Classical.arbitrary α) (e i) t = e i t := by
    intro t ht
    simp only [Generic.output, dif_pos (show 0 < t by omega)]
    rw [show e i ((⟨0, by omega⟩ : Fin t) : ℕ) = s i from he0 i 0,
      Function.leftInverse_invFun hs i]
  refine ⟨⟨?_, ?_⟩, fun r hr hrt => ?_⟩
  · rw [hout t ht, ← (he i).2]
    exact Set.mem_range_self t
  · rw [hout t ht, Generic.mem_sample_iff]
    rintro ⟨r, hr, hre⟩
    exact absurd ((he i).1 hre) (by omega)
  · rw [hout t ht, hout r hr]
    exact fun h => absurd ((he i).1 h) (by omega)

/-- SG12: the remark after Theorem C.2. -/
theorem countable_activelyOneGeneratable_NR_proof [Countable α] [Infinite α]
    {C : Generic.LanguageClass α} (hC : C.Countable) (hU : Generic.UUS C) :
    ActivelyKGeneratable .NR 1 C := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ _ => Classical.arbitrary α, fun L hL => absurd hL (Set.notMem_empty L)⟩
  · obtain ⟨F, rfl⟩ := hC.exists_eq_range hne
    exact activelyOneGeneratable_NR_of_family F fun i => hU _ ⟨i, rfl⟩

end GenLimit.BeyondAdversarialGeneration.Proofs
