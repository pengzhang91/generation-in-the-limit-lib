import GenLimit.Paper48_BeyondAdversarialGeneration.Results.Supporting

/-!
# Beyond adversarial generation: Theorem 3.6 and Corollary 3.7 (countable unions)

The combined generator runs the generator `G i` that minimises `i + m_i(t)`,
where `m_i(t)` counts the outputs of `G i` refuted by time `t`: an output is
refuted when it was already an example, or when the ordered enumeration has
passed its rank without presenting it (and, without repetition, also when it
repeats an earlier output of `G i`). On the target's ordered enumeration a
generator with finitely many mistakes has bounded `m_i`, one with infinitely
many has `m_i → ∞`, so the selected index eventually ranges over generators
with finitely many mistakes and stabilises.
-/

namespace GenLimit.BeyondAdversarialGeneration.Proofs

open GenLimit.BeyondAdversarialGeneration GenLimit.BeyondAdversarialGeneration.Results

universe u

variable {α : Type u}

/-! ### Refutations -/

/-- The output of `g` at time `j` is refuted by time `t`: it was an example
before time `j`, or an example of larger rank has been seen before time `t`
while the output itself has not, or (without repetition) it repeats an
earlier output of `g`. -/
def refutedAt (r : Rep) (ord : GlobalOrder α) (g : Generic.Generator α) (x : Generic.Stream α)
    (j t : ℕ) : Prop :=
  (∃ s < j, x s = Generic.output g x j) ∨
  ((∃ s < t, ord (Generic.output g x j) < ord (x s)) ∧ ∀ s < t, x s ≠ Generic.output g x j) ∨
  (r = .NR ∧ ∃ h, 0 < h ∧ h < j ∧ Generic.output g x h = Generic.output g x j)

/-- The number of outputs at times `j ≤ t` refuted by time `t`. -/
noncomputable def refCount (r : Rep) (ord : GlobalOrder α) (g : Generic.Generator α)
    (x : Generic.Stream α) (t : ℕ) : ℕ := by
  classical
  exact ((Finset.range (t + 1)).filter fun j => refutedAt r ord g x j t).card

theorem output_congr' {g : Generic.Generator α} {x y : Generic.Stream α} {t : ℕ}
    (h : ∀ i < t, y i = x i) : Generic.output g y t = Generic.output g x t := by
  simp only [Generic.output]
  congr 1
  funext i
  exact h i i.2

theorem refutedAt_congr {r : Rep} {ord : GlobalOrder α} {g : Generic.Generator α}
    {x y : Generic.Stream α} {t j : ℕ} (hxy : ∀ n < t, y n = x n) (hj : j ≤ t) :
    refutedAt r ord g y j t ↔ refutedAt r ord g x j t := by
  have ho : ∀ h ≤ t, Generic.output g y h = Generic.output g x h :=
    fun h hh => output_congr' fun i hi => hxy i (by omega)
  simp only [refutedAt, ho j hj]
  constructor
  · rintro (⟨s, hs, he⟩ | ⟨⟨s, hs, hlt⟩, hne⟩ | ⟨hr, h, h0, hh, he⟩)
    · exact Or.inl ⟨s, hs, by rw [← hxy s (by omega)]; exact he⟩
    · refine Or.inr (Or.inl ⟨⟨s, hs, by rw [← hxy s hs]; exact hlt⟩, fun s' hs' => ?_⟩)
      rw [← hxy s' hs']
      exact hne s' hs'
    · exact Or.inr (Or.inr ⟨hr, h, h0, hh, by rw [← ho h (by omega)]; exact he⟩)
  · rintro (⟨s, hs, he⟩ | ⟨⟨s, hs, hlt⟩, hne⟩ | ⟨hr, h, h0, hh, he⟩)
    · exact Or.inl ⟨s, hs, by rw [hxy s (by omega)]; exact he⟩
    · refine Or.inr (Or.inl ⟨⟨s, hs, by rw [hxy s hs]; exact hlt⟩, fun s' hs' => ?_⟩)
      rw [hxy s' hs']
      exact hne s' hs'
    · exact Or.inr (Or.inr ⟨hr, h, h0, hh, by rw [ho h (by omega)]; exact he⟩)

theorem refCount_congr {r : Rep} {ord : GlobalOrder α} {g : Generic.Generator α}
    {x y : Generic.Stream α} {t : ℕ} (hxy : ∀ n < t, y n = x n) :
    refCount r ord g y t = refCount r ord g x t := by
  classical
  unfold refCount
  congr 1
  refine Finset.filter_congr fun j hj => ?_
  exact refutedAt_congr hxy (by simp at hj; omega)

theorem correctAt_of_correctIn {r : Rep} {g : Generic.Generator α} {L : Generic.Language α}
    {x : Generic.Stream α} {t : ℕ} (h : CorrectIn r g L x t) : Generic.CorrectAt g L x t := by
  cases r with
  | R => exact h
  | NR => exact h.1

/-- A correct output is never refuted. -/
theorem not_refutedAt_of_correctIn {r : Rep} {ord : GlobalOrder α} {g : Generic.Generator α}
    {K : Generic.Language α} {x : Generic.Stream α} (hx : IsOrderedEnumeration ord x K) {j : ℕ}
    (hc : CorrectIn r g K x j) (t : ℕ) : ¬ refutedAt r ord g x j t := by
  have hca := correctAt_of_correctIn hc
  rintro (⟨s, hs, he⟩ | ⟨⟨s, hs, hlt⟩, hne⟩ | ⟨hr, h, h0, hh, he⟩)
  · exact hca.2 (Generic.mem_sample_iff.mpr ⟨s, hs, he⟩)
  · have hmem := hca.1
    rw [← hx.1.2] at hmem
    obtain ⟨s', hs'⟩ := hmem
    rw [← hs'] at hlt
    have := hx.2.lt_iff_lt.mp hlt
    exact hne s' (by omega) hs'
  · subst hr
    exact hc.2 h h0 hh he

/-- An incorrect output is eventually refuted. -/
theorem refutedAt_of_not_correctIn {r : Rep} {ord : GlobalOrder α} {g : Generic.Generator α}
    {K : Generic.Language α} {x : Generic.Stream α} (hx : IsOrderedEnumeration ord x K) {j : ℕ}
    (hc : ¬ CorrectIn r g K x j) : ∃ T, ∀ t, T ≤ t → refutedAt r ord g x j t := by
  by_cases hca : Generic.CorrectAt g K x j
  · cases r with
    | R => exact absurd hca hc
    | NR =>
      have : ¬ ∀ s, 0 < s → s < j → Generic.output g x s ≠ Generic.output g x j :=
        fun h => hc ⟨hca, h⟩
      push_neg at this
      obtain ⟨h, h0, hh, he⟩ := this
      exact ⟨0, fun t _ => Or.inr (Or.inr ⟨rfl, h, h0, hh, he⟩)⟩
  · by_cases hs : Generic.output g x j ∈ Generic.sample x j
    · obtain ⟨s, hs, he⟩ := Generic.mem_sample_iff.mp hs
      exact ⟨0, fun t _ => Or.inl ⟨s, hs, he⟩⟩
    · have hK : Generic.output g x j ∉ K := fun hK => hca ⟨hK, hs⟩
      refine ⟨ord (Generic.output g x j) + 2, fun t ht => Or.inr (Or.inl ⟨⟨ord (Generic.output g x j) + 1,
        by omega, ?_⟩, fun s _ he => hK (he ▸ hx.1.2 ▸ Set.mem_range_self s)⟩)⟩
      have := hx.2.id_le (ord (Generic.output g x j) + 1)
      simp only [id] at this
      omega

/-- A generator that is eventually correct has an eventually constant, bounded count. -/
theorem refCount_eventually_const {r : Rep} {ord : GlobalOrder α} {g : Generic.Generator α}
    {K : Generic.Language α} {x : Generic.Stream α} (hx : IsOrderedEnumeration ord x K)
    (hg : EventuallyCorrect r g K x) :
    ∃ c T, (∀ t, refCount r ord g x t ≤ c) ∧ ∀ t, T ≤ t → refCount r ord g x t = c := by
  classical
  obtain ⟨T0, hT0⟩ := hg
  have hT : ∀ j, ∃ T, ¬ CorrectIn r g K x j → ∀ t, T ≤ t → refutedAt r ord g x j t := by
    intro j
    by_cases h : CorrectIn r g K x j
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨T, hT⟩ := refutedAt_of_not_correctIn hx h
      exact ⟨T, fun _ => hT⟩
  choose Tj hTj using hT
  let Bad := (Finset.range T0).filter fun j => ¬ CorrectIn r g K x j
  have hsub : ∀ t, ((Finset.range (t + 1)).filter fun j => refutedAt r ord g x j t) ⊆ Bad := by
    intro t j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    have hnc : ¬ CorrectIn r g K x j := fun hc => not_refutedAt_of_correctIn hx hc t hj.2
    simp only [Bad, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, hnc⟩
    by_contra hle
    exact hnc (hT0 j (by omega))
  refine ⟨Bad.card, max T0 (Bad.sup Tj), fun t => Finset.card_le_card (hsub t), fun t ht => ?_⟩
  unfold refCount
  congr 1
  apply Finset.Subset.antisymm (hsub t)
  intro j hj
  simp only [Bad, Finset.mem_filter, Finset.mem_range] at hj
  simp only [Finset.mem_filter, Finset.mem_range]
  have hle : Tj j ≤ Bad.sup Tj :=
    Finset.le_sup (f := Tj) (by simp only [Bad, Finset.mem_filter, Finset.mem_range]; exact hj)
  exact ⟨by omega, hTj j hj.2 t (by omega)⟩

/-- A generator that is not eventually correct has a count tending to infinity. -/
theorem refCount_unbounded {r : Rep} {ord : GlobalOrder α} {g : Generic.Generator α}
    {K : Generic.Language α} {x : Generic.Stream α} (hx : IsOrderedEnumeration ord x K)
    (hg : ¬ EventuallyCorrect r g K x) (N : ℕ) :
    ∃ T, ∀ t, T ≤ t → N ≤ refCount r ord g x t := by
  classical
  have hinf : {j | ¬ CorrectIn r g K x j}.Infinite := by
    intro hfin
    obtain ⟨M, hM⟩ := hfin.bddAbove
    exact hg ⟨M + 1, fun t ht => by
      by_contra hc
      have := hM hc
      omega⟩
  obtain ⟨F, hFsub, hFcard⟩ := hinf.exists_subset_card_eq N
  have hT : ∀ j, ∃ T, ¬ CorrectIn r g K x j → ∀ t, T ≤ t → refutedAt r ord g x j t := by
    intro j
    by_cases h : CorrectIn r g K x j
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨T, hT⟩ := refutedAt_of_not_correctIn hx h
      exact ⟨T, fun _ => hT⟩
  choose Tj hTj using hT
  refine ⟨max (F.sup id) (F.sup Tj), fun t ht => ?_⟩
  rw [← hFcard]
  unfold refCount
  apply Finset.card_le_card
  intro j hj
  have h1 : id j ≤ F.sup id := Finset.le_sup hj
  have h2 : Tj j ≤ F.sup Tj := Finset.le_sup hj
  simp only [id] at h1
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨by omega, hTj j (hFsub hj) t (by omega)⟩

/-! ### Selecting the index of least score -/

theorem exists_minimizer (f : ℕ → ℕ) : ∃ i, ∀ i', f i ≤ f i' := by
  classical
  have hex : ∃ v, ∃ i, f i = v := ⟨f 0, 0, rfl⟩
  obtain ⟨i, hi⟩ := Nat.find_spec hex
  exact ⟨i, fun i' => hi ▸ Nat.find_min' hex ⟨i', rfl⟩⟩

/-- The least index of least score. -/
noncomputable def selIndex (f : ℕ → ℕ) : ℕ := by
  classical
  exact Nat.find (exists_minimizer f)

theorem selIndex_le (f : ℕ → ℕ) (i : ℕ) : f (selIndex f) ≤ f i := by
  classical
  exact Nat.find_spec (exists_minimizer f) i

theorem selIndex_congr {f f' : ℕ → ℕ} {R : ℕ} (hR : ∃ i, f i ≤ R)
    (h : ∀ i, f i ≤ R ∨ f' i ≤ R → f i = f' i) : selIndex f' = selIndex f := by
  classical
  have hp : ∀ i', f (selIndex f) ≤ f i' := selIndex_le f
  have hfpR : f (selIndex f) ≤ R := by
    obtain ⟨i, hi⟩ := hR
    exact (hp i).trans hi
  have hfp' : f' (selIndex f) = f (selIndex f) := (h _ (Or.inl hfpR)).symm
  have hmin' : ∀ i', f' (selIndex f) ≤ f' i' := by
    intro i'
    by_cases hi' : f' i' ≤ R
    · rw [hfp', ← h i' (Or.inr hi')]
      exact hp i'
    · omega
  have hpmin : ∀ n < selIndex f, ¬ ∀ i', f n ≤ f i' := by
    intro n hn
    unfold selIndex at hn
    exact Nat.find_min (exists_minimizer f) hn
  unfold selIndex
  rw [Nat.find_eq_iff]
  refine ⟨hmin', fun n hn hn' => hpmin n hn fun i' => ?_⟩
  have hfn' : f' n ≤ R := (hn' (selIndex f)).trans (hfp'.le.trans hfpR)
  rw [h n (Or.inr hfn')]
  by_cases hi' : f i' ≤ R
  · rw [h i' (Or.inl hi')]
    exact hn' i'
  · have := hn' (selIndex f)
    omega

/-! ### The combined generator -/

/-- A finite history extended by a default string. -/
def histStream (d : α) {t : ℕ} (xs : Fin t → α) : Generic.Stream α :=
  fun n => if h : n < t then xs ⟨n, h⟩ else d

/-- Run the generator of least score `i + m_i(t)`. -/
noncomputable def unionGen (r : Rep) (ord : GlobalOrder α) (G : ℕ → Generic.Generator α) (d : α) :
    Generic.Generator α := fun t xs =>
  G (selIndex fun i => i + refCount r ord (G i) (histStream d xs) t) t xs

theorem unionGen_output (r : Rep) (ord : GlobalOrder α) (G : ℕ → Generic.Generator α) (d : α)
    (x : Generic.Stream α) (t : ℕ) :
    Generic.output (unionGen r ord G d) x t =
      Generic.output (G (selIndex fun i => i + refCount r ord (G i) x t)) x t := by
  have h : ∀ i, refCount r ord (G i) (histStream d fun i : Fin t => x i) t =
      refCount r ord (G i) x t := fun i =>
    refCount_congr fun n hn => by simp [histStream, hn]
  simp only [Generic.output, unionGen, h]

/-- Theorem 3.6 and Corollary 3.7 together. -/
theorem neutral_union (r : Rep) (ord : GlobalOrder α) (C : ℕ → Generic.LanguageClass α)
    (h : ∀ i, NeutrallyGeneratable r ord (C i)) : NeutrallyGeneratable r ord (⋃ i, C i) := by
  classical
  choose G hG using h
  let d : α := G 0 0 Fin.elim0
  refine ⟨unionGen r ord G d, ?_⟩
  intro K hK x hx
  obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hK
  let m : ℕ → ℕ → ℕ := fun i t => refCount r ord (G i) x t
  obtain ⟨cq, -, hcq0, -⟩ := refCount_eventually_const hx (hG q K hq x hx)
  have hcq : ∀ t, m q t ≤ cq := hcq0
  let R := q + cq
  have hthr : ∀ i, ∃ T, ∀ t, T ≤ t →
      (EventuallyCorrect r (G i) K x → m i t = m i T) ∧
      (¬ EventuallyCorrect r (G i) K x → R < m i t) := by
    intro i
    by_cases hgi : EventuallyCorrect r (G i) K x
    · obtain ⟨c, T, -, hT⟩ := refCount_eventually_const hx hgi
      exact ⟨T, fun t ht => ⟨fun _ => (hT t ht).trans (hT T le_rfl).symm, fun h => absurd hgi h⟩⟩
    · obtain ⟨T, hT⟩ := refCount_unbounded hx hgi (R + 1)
      exact ⟨T, fun t ht => ⟨fun h => absurd h hgi, fun _ => hT t ht⟩⟩
  choose Thr hThr using hthr
  let T1 := (Finset.range (R + 1)).sup Thr
  have hThrle : ∀ i, i ≤ R → Thr i ≤ T1 := fun i hi =>
    Finset.le_sup (f := Thr) (Finset.mem_range.mpr (by omega))
  let score : ℕ → ℕ → ℕ := fun t i => i + m i t
  have hsel : ∀ t, T1 ≤ t → selIndex (score t) = selIndex (score T1) := by
    intro t ht
    refine selIndex_congr (R := R) ⟨q, by simp only [score]; have := hcq T1; omega⟩ ?_
    intro i hi
    by_cases hiR : i ≤ R
    · have h1 := hThr i T1 (hThrle i hiR)
      have h2 := hThr i t ((hThrle i hiR).trans ht)
      by_cases hgi : EventuallyCorrect r (G i) K x
      · simp only [score]
        rw [h1.1 hgi, h2.1 hgi]
      · have := h1.2 hgi
        have := h2.2 hgi
        simp only [score] at hi
        omega
    · simp only [score] at hi
      omega
  obtain ⟨p, hp⟩ : ∃ p, p = selIndex (score T1) := ⟨_, rfl⟩
  have hp_good : EventuallyCorrect r (G p) K x := by
    by_contra hbad
    have h1 : score T1 p ≤ score T1 q := hp ▸ selIndex_le _ q
    have h2 := hcq T1
    simp only [score] at h1
    have hpR : p ≤ R := by omega
    have := (hThr p T1 (hThrle p hpR)).2 hbad
    omega
  have hout : ∀ t, T1 ≤ t →
      Generic.output (unionGen r ord G d) x t = Generic.output (G p) x t := by
    intro t ht
    rw [unionGen_output, hp]
    exact congrArg (fun i => Generic.output (G i) x t) (hsel t ht)
  obtain ⟨Tp, hTp⟩ := hp_good
  cases r with
  | R =>
    refine ⟨max T1 Tp, fun t ht => ?_⟩
    have hc : Generic.CorrectAt (G p) K x t := hTp t (by omega)
    show Generic.CorrectAt _ K x t
    unfold Generic.CorrectAt
    rw [hout t (by omega)]
    exact hc
  | NR =>
    have hN : ∀ s, ∃ N, ∀ t, N ≤ t → Generic.CorrectAt (G p) K x t →
        Generic.output (G p) x t ≠ Generic.output (unionGen .NR ord G d) x s := by
      intro s
      by_cases hb : Generic.output (unionGen .NR ord G d) x s ∈ K
      · rw [← hx.1.2] at hb
        obtain ⟨n, hn⟩ := hb
        refine ⟨n + 1, fun t ht hc he => hc.2 (Generic.mem_sample_iff.mpr ⟨n, by omega, ?_⟩)⟩
        rw [hn, he]
      · exact ⟨0, fun t _ hc he => hb (he ▸ hc.1)⟩
    choose N hN using hN
    refine ⟨max (max T1 Tp) ((Finset.range T1).sup N), fun t ht => ?_⟩
    have hc : CorrectIn .NR (G p) K x t := hTp t (by omega)
    refine ⟨?_, fun s hs hst => ?_⟩
    · unfold Generic.CorrectAt
      rw [hout t (by omega)]
      exact hc.1
    · rw [hout t (by omega)]
      by_cases hsT : T1 ≤ s
      · rw [hout s hsT]
        exact hc.2 s hs hst
      · have hle : N s ≤ (Finset.range T1).sup N :=
          Finset.le_sup (f := N) (Finset.mem_range.mpr (by omega))
        exact fun he => hN s t (by omega) hc.1 he.symm

/-- NU1: Theorem 3.6 (statement of `Results.theorem_3_6`). -/
theorem theorem_3_6_proof (ord : GlobalOrder α) (C : ℕ → Generic.LanguageClass α)
    (h : ∀ i, NeutrallyGeneratable .R ord (C i)) :
    NeutrallyGeneratable .R ord (⋃ i, C i) :=
  neutral_union .R ord C h

/-- NU2: Corollary 3.7 (statement of `Results.corollary_3_7`). -/
theorem corollary_3_7_proof (ord : GlobalOrder α) (C : ℕ → Generic.LanguageClass α)
    (h : ∀ i, NeutrallyGeneratable .NR ord (C i)) :
    NeutrallyGeneratable .NR ord (⋃ i, C i) :=
  neutral_union .NR ord C h

end GenLimit.BeyondAdversarialGeneration.Proofs
