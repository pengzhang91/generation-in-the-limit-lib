import GenLimit.Paper48_BeyondAdversarialGeneration.Results.Supporting

/-!
# Beyond adversarial generation: Theorem 3.9 (`Adv_NR = Adv_R`)

After fresh normalization, the generator `H` replays the search of Lemma 3.10
inside the observed examples (equation (7)), reorders the examples so that the
selected lists come first, and calls `G` repeatedly, appending each output
that `H` has already produced, until the output is new. On every enumeration
the selections eventually agree with the lists `a₁, …, a_D` of Lemma 3.10,
from which point every call returns a member of the target.
-/

namespace GenLimit.BeyondAdversarialGeneration.Proofs

open GenLimit.BeyondAdversarialGeneration GenLimit.BeyondAdversarialGeneration.Results

universe u

variable {α : Type u}

/-! ### Lists -/

/-- `p` is a proper prefix of `q` (the paper's `p ◁ q`). -/
def ProperPrefix (p q : List α) : Prop := p <+: q ∧ p.length < q.length

/-- `G` run on a list. -/
def listOut (G : Generic.Generator α) (q : List α) : α := G q.length q.get

theorem ProperPrefix.of_prefix {p q r : List α} (h : ProperPrefix p q) (h' : q <+: r) :
    ProperPrefix p r :=
  ⟨h.1.trans h', lt_of_lt_of_le h.2 h'.length_le⟩

/-! ### No infinite chain of bad lists (the argument of Lemma 3.10) -/

theorem no_bad_chain {G : Generic.Generator α} {K : Generic.Language α}
    (hG : ∀ z, HallucinationRates.Enumeration z K → EventuallyCorrect .R G K z)
    {x : Generic.Stream α} (hx : HallucinationRates.Enumeration x K) (c : ℕ → List α)
    (hpre : ∀ d, ProperPrefix (c d) (c (d + 1))) (hnd : ∀ d, (c d).Nodup)
    (hK : ∀ d, ∀ y ∈ c d, y ∈ K) (hcov : ∀ d, ∀ s < d, x s ∈ c d)
    (hbad : ∀ d, listOut G (c (d + 1)) ∉ K) : False := by
  have hlenj : ∀ j, j ≤ (c j).length := by
    intro j
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih => exact lt_of_le_of_lt ih (hpre j).2
  have hmono : ∀ i j, i ≤ j → c i <+: c j := by
    intro i j hij
    induction j with
    | zero => rw [Nat.le_zero.mp hij]
    | succ j ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hij) with h | h
      · exact (ih (Nat.le_of_lt_succ h)).trans (hpre j).1
      · rw [h]
  let z : Generic.Stream α := fun n => (c (n + 1)).getD n (x 0)
  have hz : ∀ j n (hn : n < (c j).length), z n = (c j)[n] := by
    intro j n hn
    have hn' : n < (c (n + 1)).length := lt_of_lt_of_le (Nat.lt_succ_self n) (hlenj _)
    simp only [z, List.getD_eq_getElem _ _ hn']
    rcases le_total (n + 1) j with h | h
    · exact (hmono _ _ h).getElem hn'
    · exact ((hmono _ _ h).getElem hn).symm
  have hzinj : Function.Injective z := by
    intro a b hab
    let j := max a b + 1
    have ha : a < (c j).length := lt_of_lt_of_le (by omega) (hlenj j)
    have hb : b < (c j).length := lt_of_lt_of_le (by omega) (hlenj j)
    rw [hz j a ha, hz j b hb] at hab
    exact ((hnd j).getElem_inj_iff).mp hab
  have hzrange : Set.range z = K := by
    apply Set.Subset.antisymm
    · rintro _ ⟨n, rfl⟩
      have hn' : n < (c (n + 1)).length := lt_of_lt_of_le (Nat.lt_succ_self n) (hlenj _)
      rw [hz (n + 1) n hn']
      exact hK _ _ (List.getElem_mem hn')
    · intro y hy
      rw [← hx.2] at hy
      obtain ⟨i, rfl⟩ := hy
      have hmem : x i ∈ c (i + 1) := hcov _ i (Nat.lt_succ_self i)
      obtain ⟨n, hn, hne⟩ := List.getElem_of_mem hmem
      exact ⟨n, by rw [hz (i + 1) n hn, hne]⟩
  obtain ⟨T, hT⟩ := hG z ⟨hzinj, hzrange⟩
  have hTlen : T ≤ (c (T + 1)).length := le_trans (Nat.le_succ T) (hlenj _)
  have hc := (hT _ hTlen).1
  apply hbad T
  have : Generic.output G z (c (T + 1)).length = listOut G (c (T + 1)) := by
    simp only [Generic.output, listOut]
    congr 1
    funext i
    rw [hz (T + 1) i i.2]
    rfl
  rw [← this]
  exact hc

/-! ### The global selections (proof of Lemma 3.10 with a fixed list enumeration) -/

/-- The conditions on the `d`-th global selection `q` after `p`. -/
def QG (G : Generic.Generator α) (K : Generic.Language α) (x : Generic.Stream α) (d : ℕ)
    (p q : List α) : Prop :=
  ProperPrefix p q ∧ q.Nodup ∧ (∀ s < d, x s ∈ q) ∧ (∀ y ∈ q, y ∈ K) ∧ listOut G q ∉ K

open Classical in
/-- The global selections `a₀, a₁, …`: the first list in the enumeration `e`
satisfying `QG`, or no change when there is none. -/
noncomputable def gChain (G : Generic.Generator α) (K : Generic.Language α)
    (x : Generic.Stream α) (e : ℕ → List α) : ℕ → List α
  | 0 => []
  | d + 1 => if h : ∃ i, QG G K x (d + 1) (gChain G K x e d) (e i) then e (Nat.find h)
      else gChain G K x e d

/-- The conditions on the `d`-th local selection at round `n`. -/
def QL (G : Generic.Generator α) (y : Generic.Stream α) (n d : ℕ) (p q : List α) : Prop :=
  ProperPrefix p q ∧ q.Nodup ∧ (∀ s < d, y s ∈ q) ∧ (∀ z ∈ q, ∃ s < n, y s = z) ∧
    (∃ s < n, y s ∉ q) ∧ ∀ s < n, y s ≠ listOut G q

open Classical in
/-- The local selections at round `n` (search among `e 0, …, e (n - 1)`). -/
noncomputable def lChain (G : Generic.Generator α) (y : Generic.Stream α) (e : ℕ → List α)
    (n : ℕ) : ℕ → List α
  | 0 => []
  | d + 1 => if h : ∃ i, i < n ∧ QL G y n (d + 1) (lChain G y e n d) (e i) then e (Nat.find h)
      else lChain G y e n d

open Classical in
/-- The reordered input `q`: the last selection, then the other examples in order. -/
noncomputable def baseList (G : Generic.Generator α) (y : Generic.Stream α) (e : ℕ → List α)
    (n : ℕ) : List α :=
  lChain G y e n n ++ ((List.range n).map y).filter fun z => z ∉ lChain G y e n n

open Classical in
/-- One call: if the output is an earlier output of `H`, append it. -/
noncomputable def callStep (G : Generic.Generator α) (B : List α) (c : List α) : List α :=
  if listOut G c ∈ B then c ++ [listOut G c] else c

/-- The output of `H` at round `n` given the earlier outputs `B`. -/
noncomputable def hOut (G : Generic.Generator α) (e : ℕ → List α) (n : ℕ) (y : Generic.Stream α)
    (B : List α) : α :=
  listOut G ((callStep G B)^[n] (baseList G y e n))

/-- A finite history extended by a default string. -/
def histStreamA (dflt : α) {t : ℕ} (xs : Fin t → α) : Generic.Stream α :=
  fun n => if h : n < t then xs ⟨n, h⟩ else dflt

/-- The outputs of `H` at times `1, …, t`. -/
noncomputable def hList (G : Generic.Generator α) (e : ℕ → List α) (dflt : α) :
    ∀ t, (Fin t → α) → List α
  | 0, _ => []
  | t + 1, xs => hList G e dflt t (Fin.init xs) ++
      [hOut G e (t + 1) (histStreamA dflt xs) (hList G e dflt t (Fin.init xs))]

/-- The generator `H` of Theorem 3.9. -/
noncomputable def hGen (G : Generic.Generator α) (e : ℕ → List α) (dflt : α) :
    Generic.Generator α
  | 0, _ => dflt
  | t + 1, xs => hOut G e (t + 1) (histStreamA dflt xs) (hList G e dflt t (Fin.init xs))

theorem hList_stream (G : Generic.Generator α) (e : ℕ → List α) (dflt : α)
    (x : Generic.Stream α) (t : ℕ) :
    hList G e dflt t (fun i : Fin t => x i) =
      (List.range t).map fun s => Generic.output (hGen G e dflt) x (s + 1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hinit : (Fin.init fun i : Fin (t + 1) => x i) = fun i : Fin t => x i := rfl
    rw [List.range_succ, List.map_append, ← ih]
    simp only [hList, hinit, List.map_cons, List.map_nil]
    rfl

theorem hGen_output (G : Generic.Generator α) (e : ℕ → List α) (dflt : α)
    (x : Generic.Stream α) (t : ℕ) :
    Generic.output (hGen G e dflt) x (t + 1) =
      hOut G e (t + 1) (histStreamA dflt fun i : Fin (t + 1) => x i)
        ((List.range t).map fun s => Generic.output (hGen G e dflt) x (s + 1)) := by
  rw [← hList_stream]
  rfl

/-! ### Facts about the local search -/

theorem exists_lt_congr {β : Type*} {x y : ℕ → β} {n : ℕ} (hxy : ∀ s < n, y s = x s)
    (P : β → Prop) : (∃ s < n, P (y s)) ↔ (∃ s < n, P (x s)) :=
  ⟨fun ⟨s, hs, h⟩ => ⟨s, hs, hxy s hs ▸ h⟩, fun ⟨s, hs, h⟩ => ⟨s, hs, (hxy s hs).symm ▸ h⟩⟩

theorem forall_lt_congr {β : Type*} {x y : ℕ → β} {n : ℕ} (hxy : ∀ s < n, y s = x s)
    (P : β → Prop) : (∀ s < n, P (y s)) ↔ (∀ s < n, P (x s)) :=
  ⟨fun h s hs => hxy s hs ▸ h s hs, fun h s hs => (hxy s hs).symm ▸ h s hs⟩

theorem QL_congr {G : Generic.Generator α} {x y : Generic.Stream α} {n d : ℕ} {p q : List α}
    (hxy : ∀ s < n, y s = x s) (hd : d ≤ n) : QL G y n d p q ↔ QL G x n d p q :=
  and_congr Iff.rfl (and_congr Iff.rfl (and_congr
    (forall_lt_congr (fun s hs => hxy s (by omega)) (· ∈ q))
    (and_congr (forall₂_congr fun z _ => exists_lt_congr hxy (· = z))
      (and_congr (exists_lt_congr hxy (· ∉ q)) (forall_lt_congr hxy (· ≠ listOut G q))))))

theorem lChain_congr {G : Generic.Generator α} {x y : Generic.Stream α} {e : ℕ → List α} {n : ℕ}
    (hxy : ∀ s < n, y s = x s) : ∀ d ≤ n, lChain G y e n d = lChain G x e n d := by
  classical
  intro d hd
  induction d with
  | zero => rfl
  | succ d ih =>
    have ih' := ih (by omega)
    have hiff : ∀ i, (i < n ∧ QL G y n (d + 1) (lChain G y e n d) (e i)) ↔
        (i < n ∧ QL G x n (d + 1) (lChain G x e n d) (e i)) := fun i => by
      rw [ih', QL_congr hxy hd]
    simp only [lChain]
    by_cases h : ∃ i, i < n ∧ QL G x n (d + 1) (lChain G x e n d) (e i)
    · have h' : ∃ i, i < n ∧ QL G y n (d + 1) (lChain G y e n d) (e i) :=
        (exists_congr hiff).mpr h
      rw [dif_pos h, dif_pos h']
      congr 1
      exact le_antisymm (Nat.find_mono fun i hi => (hiff i).mpr hi)
        (Nat.find_mono fun i hi => (hiff i).mp hi)
    · have h' : ¬ ∃ i, i < n ∧ QL G y n (d + 1) (lChain G y e n d) (e i) :=
        fun h' => h ((exists_congr hiff).mp h')
      rw [dif_neg h, dif_neg h', ih']

theorem hOut_congr {G : Generic.Generator α} {x y : Generic.Stream α} {e : ℕ → List α} {n : ℕ}
    (hxy : ∀ s < n, y s = x s) (B : List α) : hOut G e n y B = hOut G e n x B := by
  have hb : baseList G y e n = baseList G x e n := by
    unfold baseList
    rw [lChain_congr hxy n le_rfl, List.map_congr_left fun s hs => hxy s (List.mem_range.mp hs)]
  simp only [hOut, hb]

theorem lChain_spec (G : Generic.Generator α) (y : Generic.Stream α) (e : ℕ → List α) (n : ℕ) :
    ∀ d, (lChain G y e n d).Nodup ∧ (∀ z ∈ lChain G y e n d, ∃ s < n, y s = z) ∧
      lChain G y e n d <+: lChain G y e n (d + 1) := by
  classical
  intro d
  induction d with
  | zero =>
    refine ⟨List.nodup_nil, fun z hz => absurd hz List.not_mem_nil, ?_⟩
    exact List.nil_prefix
  | succ d ih =>
    have hstep : ∀ d', lChain G y e n d' <+: lChain G y e n (d' + 1) := by
      intro d'
      simp only [lChain]
      split_ifs with h
      · exact (Nat.find_spec h).2.1.1
      · exact List.prefix_refl _
    refine ⟨?_, ?_, hstep _⟩
    · simp only [lChain]
      split_ifs with h
      · exact (Nat.find_spec h).2.2.1
      · exact ih.1
    · simp only [lChain]
      split_ifs with h
      · exact (Nat.find_spec h).2.2.2.2.1
      · exact ih.2.1

theorem lChain_mono (G : Generic.Generator α) (y : Generic.Stream α) (e : ℕ → List α) (n : ℕ)
    {d d' : ℕ} (h : d ≤ d') : lChain G y e n d <+: lChain G y e n d' := by
  induction d' with
  | zero => rw [Nat.le_zero.mp h]
  | succ d' ih =>
    rcases Nat.lt_or_eq_of_le h with h | h
    · exact (ih (by omega)).trans (lChain_spec G y e n d').2.2
    · rw [h]

theorem baseList_spec (G : Generic.Generator α) {x : Generic.Stream α} (hinj : Function.Injective x)
    (e : ℕ → List α) (n : ℕ) :
    (baseList G x e n).Nodup ∧ (∀ z, z ∈ baseList G x e n ↔ ∃ s < n, x s = z) ∧
      lChain G x e n n <+: baseList G x e n ∧ n ≤ (baseList G x e n).length := by
  classical
  obtain ⟨hnd, hent, -⟩ := lChain_spec G x e n n
  have hmem : ∀ z, z ∈ baseList G x e n ↔ ∃ s < n, x s = z := by
    intro z
    simp only [baseList, List.mem_append, List.mem_filter, List.mem_map, List.mem_range,
      decide_eq_true_eq]
    constructor
    · rintro (hz | ⟨⟨s, hs, rfl⟩, -⟩)
      · exact hent z hz
      · exact ⟨s, hs, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      by_cases hz : x s ∈ lChain G x e n n
      · exact Or.inl hz
      · exact Or.inr ⟨⟨s, hs, rfl⟩, hz⟩
  have hndb : (baseList G x e n).Nodup := by
    unfold baseList
    refine List.Nodup.append hnd ((List.Nodup.map hinj List.nodup_range).filter _) ?_
    intro z hz hz'
    simp only [List.mem_filter, decide_eq_true_eq] at hz'
    exact hz'.2 hz
  refine ⟨hndb, hmem, List.prefix_append _ _, ?_⟩
  have hsub : (Finset.range n).image x ⊆ (baseList G x e n).toFinset := by
    intro z hz
    simp only [Finset.mem_image, Finset.mem_range] at hz
    rw [List.mem_toFinset, hmem]
    exact hz
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range,
    List.toFinset_card_of_nodup hndb] at this
  exact this

/-! ### The repeated calls -/

theorem callStep_iter {G : Generic.Generator α} (hfresh : ∀ c, listOut G c ∉ c) (B c0 : List α)
    (hc0 : c0.Nodup) : ∀ j,
      c0 <+: (callStep G B)^[j] c0 ∧ ((callStep G B)^[j] c0).Nodup ∧
      (∀ z ∈ (callStep G B)^[j] c0, z ∈ c0 ∨ z ∈ B) ∧
      (listOut G ((callStep G B)^[j] c0) ∈ B →
        ((callStep G B)^[j] c0).length = c0.length + j) := by
  classical
  intro j
  induction j with
  | zero => exact ⟨List.prefix_refl _, hc0, fun z hz => Or.inl hz, fun _ => rfl⟩
  | succ j ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    rw [Function.iterate_succ_apply']
    set c := (callStep G B)^[j] c0
    by_cases hB : listOut G c ∈ B
    · have hc : callStep G B c = c ++ [listOut G c] := if_pos hB
      rw [hc]
      refine ⟨h1.trans (List.prefix_append _ _), ?_, ?_, fun _ => ?_⟩
      · exact h2.append (List.nodup_singleton _)
          (fun z hz hz' => hfresh c (by rw [List.mem_singleton] at hz'; exact hz' ▸ hz))
      · intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · exact h3 z hz
        · rw [List.mem_singleton] at hz
          exact Or.inr (hz ▸ hB)
      · rw [List.length_append, h4 hB, List.length_singleton]
        omega
    · have hc : callStep G B c = c := if_neg hB
      rw [hc]
      exact ⟨h1, h2, h3, fun h => absurd h hB⟩

theorem callStep_final {G : Generic.Generator α} (hfresh : ∀ c, listOut G c ∉ c) (B c0 : List α)
    (hc0 : c0.Nodup) {j : ℕ} (hB : B.length ≤ j) : listOut G ((callStep G B)^[j] c0) ∉ B := by
  classical
  intro hmem
  obtain ⟨-, h2, h3, h4⟩ := callStep_iter hfresh B c0 hc0 j
  set c := (callStep G B)^[j] c0
  have hlen := h4 hmem
  have hnd : (listOut G c :: c).Nodup := List.nodup_cons.mpr ⟨hfresh c, h2⟩
  have hsub : (listOut G c :: c).toFinset ⊆ c0.toFinset ∪ B.toFinset := by
    intro z hz
    rw [List.mem_toFinset, List.mem_cons] at hz
    rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset]
    rcases hz with rfl | hz
    · exact Or.inr hmem
    · exact h3 z hz
  have h1 := Finset.card_le_card hsub
  have h2' := Finset.card_union_le c0.toFinset B.toFinset
  rw [List.toFinset_card_of_nodup hnd, List.length_cons, hlen] at h1
  have h3' := List.toFinset_card_le c0
  have h4' := List.toFinset_card_le B
  omega

/-! ### The global selections stop, and the local ones find them -/

theorem exists_bound_list {x : Generic.Stream α} (l : List α) (h : ∀ z ∈ l, ∃ s, x s = z) :
    ∃ M, ∀ z ∈ l, ∃ s < M, x s = z := by
  induction l with
  | nil => exact ⟨0, fun z hz => absurd hz List.not_mem_nil⟩
  | cons a l ih =>
    obtain ⟨M, hM⟩ := ih fun z hz => h z (List.mem_cons_of_mem a hz)
    obtain ⟨s, hs⟩ := h a List.mem_cons_self
    refine ⟨max M (s + 1), fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨s, by omega, hs⟩
    · obtain ⟨s', hs', he⟩ := hM z hz
      exact ⟨s', by omega, he⟩

section Selections

variable {G : Generic.Generator α} {K : Generic.Language α} {x : Generic.Stream α}
  {e : ℕ → List α}

open Classical in
theorem gChain_succ (d : ℕ) :
    gChain G K x e (d + 1) = if h : ∃ i, QG G K x (d + 1) (gChain G K x e d) (e i) then
      e (Nat.find h) else gChain G K x e d := by
  simp only [gChain]

theorem gChain_stops (hG : ∀ z, HallucinationRates.Enumeration z K → EventuallyCorrect .R G K z)
    (hx : HallucinationRates.Enumeration x K) :
    ∃ D, ¬ ∃ i, QG G K x (D + 1) (gChain G K x e D) (e i) := by
  classical
  by_contra hall
  push_neg at hall
  have hspec : ∀ d, QG G K x (d + 1) (gChain G K x e d) (gChain G K x e (d + 1)) := by
    intro d
    obtain ⟨i, hi⟩ := hall d
    have h : ∃ i, QG G K x (d + 1) (gChain G K x e d) (e i) := ⟨i, hi⟩
    rw [gChain_succ, dif_pos h]
    exact Nat.find_spec h
  refine no_bad_chain hG hx (gChain G K x e) (fun d => (hspec d).1) ?_ ?_ ?_
    (fun d => (hspec d).2.2.2.2)
  · intro d
    rcases d with _ | d
    · exact List.nodup_nil
    · exact (hspec d).2.1
  · intro d
    rcases d with _ | d
    · exact fun y hy => absurd hy List.not_mem_nil
    · exact (hspec d).2.2.2.1
  · intro d
    rcases d with _ | d
    · exact fun s hs => absurd hs (Nat.not_lt_zero s)
    · exact (hspec d).2.2.1

/-- Lemma 3.10 for the last global selection. -/
theorem gChain_good (he : Function.Surjective e) {D : ℕ}
    (hD : ¬ ∃ i, QG G K x (D + 1) (gChain G K x e D) (e i)) (b : List α)
    (hpre : ProperPrefix (gChain G K x e D) b) (hnd : b.Nodup) (hcov : ∀ s < D + 1, x s ∈ b)
    (hK : ∀ y ∈ b, y ∈ K) : listOut G b ∈ K := by
  by_contra hb
  obtain ⟨i, rfl⟩ := he b
  exact hD ⟨i, hpre, hnd, hcov, hK, hb⟩

theorem lChain_stabilizes (hx : HallucinationRates.Enumeration x K) {D : ℕ}
    (hDmin : ∀ d < D, ∃ i, QG G K x (d + 1) (gChain G K x e d) (e i)) :
    ∀ d ≤ D, ∃ N, ∀ n, N ≤ n → lChain G x e n d = gChain G K x e d := by
  classical
  intro d hd
  induction d with
  | zero => exact ⟨0, fun n _ => rfl⟩
  | succ d ih =>
    obtain ⟨Nd, hNd⟩ := ih (by omega)
    have h := hDmin d (by omega)
    set istar := Nat.find h with histar
    have hq : QG G K x (d + 1) (gChain G K x e d) (e istar) := Nat.find_spec h
    have hg : gChain G K x e (d + 1) = e istar := by rw [gChain_succ, dif_pos h]
    -- (a) the selection `e istar` qualifies on late rounds
    obtain ⟨Na1, hNa1⟩ := exists_bound_list (x := x) (e istar) fun z hz => by
      have := hq.2.2.2.1 z hz
      rw [← hx.2] at this
      exact this
    have hout : ∃ s, x s ∉ e istar := by
      by_contra hall
      push_neg at hall
      have hsub : Set.range x ⊆ ((e istar).toFinset : Set α) := by
        rintro _ ⟨s, rfl⟩
        simp [hall s]
      exact Set.infinite_range_of_injective hx.1 ((e istar).toFinset.finite_toSet.subset hsub)
    obtain ⟨s0, hs0⟩ := hout
    have ha : ∀ n, max Na1 (s0 + 1) ≤ n → QL G x n (d + 1) (gChain G K x e d) (e istar) := by
      intro n hn
      refine ⟨hq.1, hq.2.1, hq.2.2.1, fun z hz => ?_, ⟨s0, by omega, hs0⟩, fun s _ hs => ?_⟩
      · obtain ⟨s, hs, hse⟩ := hNa1 z hz
        exact ⟨s, by omega, hse⟩
      · exact hq.2.2.2.2 (hs ▸ hx.2 ▸ Set.mem_range_self s)
    -- (b) every earlier list fails on late rounds
    have hb : ∀ i, ∃ Nb, i < istar → ∀ n, Nb ≤ n →
        ¬ QL G x n (d + 1) (gChain G K x e d) (e i) := by
      intro i
      by_cases hi : i < istar
      · have hnq : ¬ QG G K x (d + 1) (gChain G K x e d) (e i) := Nat.find_min h hi
        by_cases hA : ProperPrefix (gChain G K x e d) (e i) ∧ (e i).Nodup ∧
            ∀ s < d + 1, x s ∈ e i
        · by_cases hK' : ∀ y ∈ e i, y ∈ K
          · have hoK : listOut G (e i) ∈ K := by
              by_contra hno
              exact hnq ⟨hA.1, hA.2.1, hA.2.2, hK', hno⟩
            rw [← hx.2] at hoK
            obtain ⟨s1, hs1⟩ := hoK
            exact ⟨s1 + 1, fun _ n hn hQ => hQ.2.2.2.2.2 s1 (by omega) hs1⟩
          · push_neg at hK'
            obtain ⟨y, hy, hyK⟩ := hK'
            refine ⟨0, fun _ n _ hQ => ?_⟩
            obtain ⟨s, -, hs⟩ := hQ.2.2.2.1 y hy
            exact hyK (hs ▸ hx.2 ▸ Set.mem_range_self s)
        · exact ⟨0, fun _ n _ hQ => hA ⟨hQ.1, hQ.2.1, hQ.2.2.1⟩⟩
      · exact ⟨0, fun h' => absurd h' hi⟩
    choose Nb hNb using hb
    refine ⟨max Nd (max (max Na1 (s0 + 1)) (max (istar + 1) ((Finset.range istar).sup Nb))),
      fun n hn => ?_⟩
    have hld : lChain G x e n d = gChain G K x e d := hNd n (by omega)
    have hex : ∃ i, i < n ∧ QL G x n (d + 1) (lChain G x e n d) (e i) :=
      ⟨istar, by omega, by rw [hld]; exact ha n (by omega)⟩
    have hfind : Nat.find hex = istar := by
      rw [Nat.find_eq_iff]
      refine ⟨⟨by omega, by rw [hld]; exact ha n (by omega)⟩, fun m hm hm' => ?_⟩
      have hle : Nb m ≤ (Finset.range istar).sup Nb :=
        Finset.le_sup (f := Nb) (Finset.mem_range.mpr hm)
      rw [hld] at hm'
      exact hNb m hm n (by omega) hm'.2
    simp only [lChain]
    rw [dif_pos hex, hfind, hg]

end Selections

/-- The generator `H` of Theorem 3.9 is eventually correct without repetition. -/
theorem hGen_eventuallyCorrect {G : Generic.Generator α} {K : Generic.Language α}
    (hfresh : ∀ c, listOut G c ∉ c)
    (hG : ∀ z, HallucinationRates.Enumeration z K → EventuallyCorrect .R G K z)
    {e : ℕ → List α} (he : Function.Surjective e) (dflt : α) {x : Generic.Stream α}
    (hx : HallucinationRates.Enumeration x K) : EventuallyCorrect .NR (hGen G e dflt) K x := by
  classical
  have hex : ∃ D, ¬ ∃ i, QG G K x (D + 1) (gChain G K x e D) (e i) := gChain_stops hG hx
  let D := Nat.find hex
  have hD : ¬ ∃ i, QG G K x (D + 1) (gChain G K x e D) (e i) := Nat.find_spec hex
  have hDmin : ∀ d < D, ∃ i, QG G K x (d + 1) (gChain G K x e d) (e i) := fun d hd => by
    have := Nat.find_min hex hd
    push_neg at this
    exact this
  obtain ⟨ND, hND⟩ := lChain_stabilizes (e := e) hx hDmin D le_rfl
  set a := gChain G K x e D
  refine ⟨max ND (max (D + 1) (a.length + 1)), fun n hn => ?_⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
  set B := (List.range t).map fun s => Generic.output (hGen G e dflt) x (s + 1)
  have hBlen : B.length = t := by simp [B]
  have hout : Generic.output (hGen G e dflt) x (t + 1) = hOut G e (t + 1) x B := by
    rw [hGen_output]
    exact hOut_congr (fun s hs => by simp [histStreamA, hs]) B
  obtain ⟨hnd0, hmem0, hpre0, hlen0⟩ := baseList_spec G hx.1 e (t + 1)
  set c0 := baseList G x e (t + 1)
  have ha0 : ProperPrefix a c0 := by
    refine ⟨?_, by omega⟩
    rw [← hND (t + 1) (by omega)]
    exact (lChain_mono G x e (t + 1) (show D ≤ t + 1 by omega)).trans hpre0
  have hcov0 : ∀ s < D + 1, x s ∈ c0 := fun s hs => (hmem0 _).mpr ⟨s, by omega, rfl⟩
  have hiter := callStep_iter hfresh B c0 hnd0
  have hK : ∀ j, ∀ y ∈ (callStep G B)^[j] c0, y ∈ K := by
    intro j
    induction j with
    | zero =>
      intro y hy
      obtain ⟨s, -, rfl⟩ := (hmem0 y).mp hy
      exact hx.2 ▸ Set.mem_range_self s
    | succ j ih =>
      intro y hy
      rw [Function.iterate_succ_apply'] at hy
      obtain ⟨h1, h2, -, -⟩ := hiter j
      have hgood := gChain_good he hD _ (ha0.of_prefix h1) h2 (fun s hs => h1.subset (hcov0 s hs)) ih
      unfold callStep at hy
      split_ifs at hy
      · rcases List.mem_append.mp hy with hy | hy
        · exact ih y hy
        · rw [List.mem_singleton] at hy
          exact hy ▸ hgood
      · exact ih y hy
  obtain ⟨h1, h2, -, -⟩ := hiter (t + 1)
  have hinK : listOut G ((callStep G B)^[t + 1] c0) ∈ K :=
    gChain_good he hD _ (ha0.of_prefix h1) h2 (fun s hs => h1.subset (hcov0 s hs)) (hK (t + 1))
  have hnotB := callStep_final hfresh B c0 hnd0 (j := t + 1) (by omega)
  have hval : Generic.output (hGen G e dflt) x (t + 1) = listOut G ((callStep G B)^[t + 1] c0) :=
    hout
  refine ⟨⟨?_, ?_⟩, fun s hs hst => ?_⟩
  · rw [hval]
    exact hinK
  · rw [hval, Generic.mem_sample_iff]
    rintro ⟨s, hs, hse⟩
    apply hfresh ((callStep G B)^[t + 1] c0)
    rw [← hse]
    exact h1.subset ((hmem0 _).mpr ⟨s, hs, rfl⟩)
  · rw [hval]
    intro hse
    apply hnotB
    rw [← hse]
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    exact List.mem_map.mpr ⟨s', List.mem_range.mpr (by omega), rfl⟩

/-- AN1: Theorem 3.9 (statement of `Results.theorem_3_9`). -/
theorem theorem_3_9_proof [Countable α] (C : Generic.LanguageClass α) :
    AdversariallyGeneratable .NR C ↔ AdversariallyGeneratable .R C := by
  refine ⟨adversariallyGeneratable_R_of_NR, fun ⟨G0, hG0⟩ => ?_⟩
  by_cases hinf : Infinite α
  · obtain ⟨G, hG, hfresh⟩ := adversarial_fresh_normalization hG0
    obtain ⟨e, he⟩ := exists_surjective_nat (List α)
    refine ⟨hGen G e (G 0 Fin.elim0), fun K hK x hx => ?_⟩
    refine hGen_eventuallyCorrect (fun c => ?_) (fun z hz => hG K hK z hz) he _ hx
    intro hc
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hc
    exact hfresh c.length c.get ⟨i, hi⟩
  · have : Finite α := not_infinite_iff_finite.mp hinf
    exact ⟨G0, fun L _ x hx => absurd hx.1 (not_injective_infinite_finite x)⟩

end GenLimit.BeyondAdversarialGeneration.Proofs
