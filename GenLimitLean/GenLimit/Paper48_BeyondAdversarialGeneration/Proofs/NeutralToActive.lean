import GenLimit.Paper48_BeyondAdversarialGeneration.Results.Supporting
import GenLimit.Paper48_BeyondAdversarialGeneration.Proofs.Dedup

/-!
# Beyond adversarial generation: Theorem 3.4 (neutral ⇒ active `1`-generation without repetition)

Work in rank space `ord : α ↪ ℕ`. Bounding the outputs of a neutral generator
on all increasing inputs of rank at most `n` gives cut points
`0 = a 0 < a 1 < ⋯` such that every target has a string of rank in
`(a j, a (j + 1)]` for all large `j` (equation (5)). Each interval is labelled
by a pair of codes, every pair labelling infinitely many intervals. On odd
rounds the active adversary presents a string from a far interval whose label
codes the two strings it wants generated next; on even rounds it presents the
least unseen string of the target.
-/

namespace GenLimit.BeyondAdversarialGeneration.Proofs

open GenLimit.BeyondAdversarialGeneration GenLimit.BeyondAdversarialGeneration.Results

universe u

variable {α : Type u}

/-! ### Ranks and the bound `F` -/

open Classical in
/-- The string of rank `k`, or `d` if there is none. -/
noncomputable def decodeRank (ord : GlobalOrder α) (d : α) (k : ℕ) : α :=
  if h : ∃ y, ord y = k then h.choose else d

theorem decodeRank_ord (ord : GlobalOrder α) (d y : α) : decodeRank ord d (ord y) = y := by
  have h : ∃ y', ord y' = ord y := ⟨y, rfl⟩
  simp only [decodeRank, dif_pos h]
  exact ord.injective h.choose_spec

open Classical in
/-- The elements of `A` that are at most `n`, in increasing order. -/
noncomputable def rankList (n : ℕ) (A : Finset ℕ) : List ℕ :=
  (List.range (n + 1)).filter fun k => decide (k ∈ A)

/-- The generator's input listing the strings with ranks in `A`. -/
noncomputable def rankInput (ord : GlobalOrder α) (d : α) (n : ℕ) (A : Finset ℕ) : List α :=
  (rankList n A).map (decodeRank ord d)

/-- The paper's `F (n)`: above `n` and above every output on increasing
inputs of ranks at most `n`. -/
noncomputable def rankBound (ord : GlobalOrder α) (G : Generic.Generator α) (d : α) (n : ℕ) : ℕ :=
  max (n + 1) ((Finset.range (n + 1)).powerset.sup fun A =>
    ord (G (rankInput ord d n A).length (rankInput ord d n A).get))

theorem lt_rankBound (ord : GlobalOrder α) (G : Generic.Generator α) (d : α) (n : ℕ) :
    n < rankBound ord G d n :=
  lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_left _ _)

theorem le_rankBound (ord : GlobalOrder α) (G : Generic.Generator α) (d : α) {n : ℕ}
    {A : Finset ℕ} (hA : A ⊆ Finset.range (n + 1)) :
    ord (G (rankInput ord d n A).length (rankInput ord d n A).get) ≤ rankBound ord G d n :=
  le_trans (Finset.le_sup (f := fun A => ord (G (rankInput ord d n A).length
    (rankInput ord d n A).get)) (Finset.mem_powerset.mpr hA)) (le_max_right _ _)

theorem rankList_eq {f : ℕ → ℕ} (hf : StrictMono f) {n m : ℕ} (hle : ∀ s < m, f s ≤ n) :
    rankList n ((Finset.range m).image f) = (List.range m).map f := by
  classical
  have hs1 : List.Sorted (· < ·) (rankList n ((Finset.range m).image f)) :=
    (List.pairwise_lt_range).filter _
  have hs2 : List.Sorted (· < ·) ((List.range m).map f) := by
    rw [List.Sorted, List.pairwise_map]
    exact (List.pairwise_lt_range).imp fun h => hf h
  apply List.eq_of_perm_of_sorted _ (hs1.imp le_of_lt) (hs2.imp le_of_lt)
  rw [List.perm_ext_iff_of_nodup hs1.nodup hs2.nodup]
  intro k
  simp only [rankList, List.mem_filter, List.mem_range, decide_eq_true_eq, Finset.mem_image,
    Finset.mem_range, List.mem_map]
  constructor
  · rintro ⟨-, h⟩
    exact h
  · rintro ⟨s, hs, rfl⟩
    exact ⟨by have := hle s hs; omega, s, hs, rfl⟩

/-- Equation (5): on the ordered enumeration, the outputs land in `(n, F n]`. -/
theorem eq5 (ord : GlobalOrder α) {G : Generic.Generator α} (d : α) {L : Generic.Language α}
    {x : Generic.Stream α} (hx : IsOrderedEnumeration ord x L) {T : ℕ}
    (hT : ∀ t, T ≤ t → CorrectIn .R G L x t) {n : ℕ} (hn : ord (x T) ≤ n) :
    ∃ y ∈ L, n < ord y ∧ ord y ≤ rankBound ord G d n := by
  classical
  have hmono : StrictMono fun s => ord (x s) := hx.2
  have hex : ∃ s, n < ord (x s) := ⟨n + 1, by have := hmono.id_le (n + 1); simp at this; omega⟩
  set m := Nat.find hex with hmdef
  have hlt : ∀ s < m, ord (x s) ≤ n := fun s hs => by
    have := Nat.find_min hex hs
    omega
  have hTm : T ≤ m := by
    by_contra h
    have h1 : n < ord (x m) := Nat.find_spec hex
    have h2 : ord (x m) ≤ ord (x T) := hmono.monotone (by omega)
    omega
  have hA : (Finset.range m).image (fun s => ord (x s)) ⊆ Finset.range (n + 1) := by
    intro k hk
    simp only [Finset.mem_image, Finset.mem_range] at hk ⊢
    obtain ⟨s, hs, rfl⟩ := hk
    have := hlt s hs
    omega
  have hinput : rankInput ord d n ((Finset.range m).image fun s => ord (x s)) =
      (List.range m).map x := by
    rw [rankInput, rankList_eq hmono hlt, List.map_map]
    exact List.map_congr_left fun s _ => decodeRank_ord ord d (x s)
  have hle := le_rankBound ord G d hA
  rw [apply_map_range G x m _ hinput] at hle
  obtain ⟨hL, hns⟩ := hT m hTm
  refine ⟨_, hL, ?_, hle⟩
  rw [← hx.1.2] at hL
  obtain ⟨s, hs⟩ := hL
  have hms : m ≤ s := by
    by_contra h
    exact hns (Generic.mem_sample_iff.mpr ⟨s, by omega, hs⟩)
  rw [← hs]
  exact lt_of_lt_of_le (Nat.find_spec hex) (hmono.monotone hms)

/-- NA1: equation (5) of Theorem 3.4 turned into cut points: a neutral
generator with repetition yields a strictly increasing sequence `a` such that
every target has a string of rank in `(a j, a (j + 1)]` for all large `j`. -/
theorem neutral_cutPoints (ord : GlobalOrder α) {C : Generic.LanguageClass α}
    (hU : Generic.UUS C) {G : Generic.Generator α} (hG : NeutrallyGenerates .R ord G C) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ ∀ L ∈ C, ∃ J, ∀ j, J ≤ j →
      ∃ y ∈ L, a j < ord y ∧ ord y ≤ a (j + 1) := by
  let d : α := G 0 Fin.elim0
  let a : ℕ → ℕ := fun j => (rankBound ord G d)^[j] 0
  have ha : ∀ j, a (j + 1) = rankBound ord G d (a j) := fun j =>
    Function.iterate_succ_apply' _ _ _
  have hmono : StrictMono a := strictMono_nat_of_lt_succ fun j => by
    rw [ha]
    exact lt_rankBound ord G d _
  refine ⟨a, hmono, fun L hL => ?_⟩
  obtain ⟨x, hx, -⟩ := orderedEnumeration_existsUnique ord (hU L hL)
  obtain ⟨T, hT⟩ := hG L hL x hx
  refine ⟨ord (x T), fun j hj => ?_⟩
  rw [ha]
  exact eq5 ord d hx hT (le_trans hj (hmono.id_le j))

/-! ### The active generator of Theorem 3.4 -/

open Classical in
/-- The index `j` of the interval `(a j, a (j + 1)]` containing `n`. -/
noncomputable def cutIndex (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  if h : ∃ j, n ≤ a (j + 1) then Nat.find h else 0

theorem cutIndex_eq {a : ℕ → ℕ} (ha : StrictMono a) {n j : ℕ} (h1 : a j < n) (h2 : n ≤ a (j + 1)) :
    cutIndex a n = j := by
  classical
  have h : ∃ j, n ≤ a (j + 1) := ⟨j, h2⟩
  rw [cutIndex, dif_pos h, Nat.find_eq_iff]
  refine ⟨h2, fun j' hj' h' => ?_⟩
  have := ha.monotone (show j' + 1 ≤ j by omega)
  omega

/-- The pair of ranks labelling interval `j`; every pair labels infinitely many intervals. -/
def cutLabel (j : ℕ) : ℕ × ℕ := Nat.unpair (Nat.unpair j).1

theorem cutLabel_pair (p q k : ℕ) : cutLabel (Nat.pair (Nat.pair p q) k) = (p, q) := by
  simp [cutLabel, Nat.unpair_pair]

/-- A finite history extended by a default string. -/
def histN (d : α) {t : ℕ} (xs : Fin t → α) : Generic.Stream α :=
  fun n => if h : n < t then xs ⟨n, h⟩ else d

theorem histN_of_lt (d : α) (x : Generic.Stream α) {n t : ℕ} (h : n < t) :
    histN d (fun i : Fin t => x i) n = x n := by
  simp [histN, h]

/-- On odd rounds decode the first rank of the label of the newest example; on
even rounds the second rank of the label of the example before it. -/
noncomputable def activeGen (ord : GlobalOrder α) (a : ℕ → ℕ) (d : α) : Generic.Generator α :=
  fun t xs =>
    if t % 2 = 1 then decodeRank ord d (cutLabel (cutIndex a (ord (histN d xs (t - 1))))).1
    else decodeRank ord d (cutLabel (cutIndex a (ord (histN d xs (t - 2))))).2

theorem activeGen_odd (ord : GlobalOrder α) (a : ℕ → ℕ) (d : α) (x : Generic.Stream α) (r : ℕ) :
    Generic.output (activeGen ord a d) x (2 * r + 1) =
      decodeRank ord d (cutLabel (cutIndex a (ord (x (2 * r))))).1 := by
  simp only [Generic.output, activeGen, show (2 * r + 1) % 2 = 1 by omega, if_true,
    show 2 * r + 1 - 1 = 2 * r by omega, histN_of_lt d x (show 2 * r < 2 * r + 1 by omega)]

theorem activeGen_even (ord : GlobalOrder α) (a : ℕ → ℕ) (d : α) (x : Generic.Stream α) (r : ℕ) :
    Generic.output (activeGen ord a d) x (2 * r + 2) =
      decodeRank ord d (cutLabel (cutIndex a (ord (x (2 * r))))).2 := by
  have h : ¬ (2 * r + 2) % 2 = 1 := by omega
  simp only [Generic.output, activeGen, if_neg h, show 2 * r + 2 - 2 = 2 * r by omega,
    histN_of_lt d x (show 2 * r < 2 * r + 2 by omega)]

/-- NA2: Theorem 3.4 (statement of `Results.theorem_3_4`). -/
theorem theorem_3_4_proof (ord : GlobalOrder α) (C : Generic.LanguageClass α)
    (hU : Generic.UUS C) (h : NeutrallyGeneratable .R ord C) : ActivelyKGeneratable .NR 1 C := by
  classical
  obtain ⟨G, hG⟩ := h
  obtain ⟨a, ha, hcut⟩ := neutral_cutPoints ord hU hG
  let d : α := G 0 Fin.elim0
  refine ⟨activeGen ord a d, fun L hL => ?_⟩
  have hLinf := hU L hL
  obtain ⟨J, hJ⟩ := hcut L hL
  have hbig : ∀ N, ∃ y ∈ L, N < ord y := fun N => by
    obtain ⟨k, ⟨y, hy, rfl⟩, hk⟩ := (hLinf.image ord.injective.injOn).exists_gt N
    exact ⟨y, hy, hk⟩
  -- one round: the least unseen `w`, the next outputs `u`, `v`, and the far example `f`
  have hstep : ∀ (ins : List α) (M : ℕ), ∃ f w u v : α,
      (w ∈ L ∧ w ∉ ins ∧ ∀ y ∈ L, y ∉ ins → ord w ≤ ord y) ∧
      (u ∈ L ∧ M < ord u ∧ ord w < ord u) ∧ (v ∈ L ∧ ord u < ord v) ∧
      (f ∈ L ∧ ord v < ord f ∧ cutLabel (cutIndex a (ord f)) = (ord u, ord v)) := by
    intro ins M
    have hw : ∃ k, ∃ y ∈ L, y ∉ ins ∧ ord y = k := by
      obtain ⟨y, hy, hny⟩ := (hLinf.diff ins.toFinset.finite_toSet).nonempty
      exact ⟨_, y, hy, by simpa using hny, rfl⟩
    obtain ⟨w, hwL, hwins, hwk⟩ := Nat.find_spec hw
    have hwmin : ∀ y ∈ L, y ∉ ins → ord w ≤ ord y := fun y hy hny => by
      rw [hwk]
      exact Nat.find_min' hw ⟨y, hy, hny, rfl⟩
    obtain ⟨u, huL, hu⟩ := hbig (max M (ord w))
    obtain ⟨v, hvL, hv⟩ := hbig (ord u)
    have hu' := max_lt_iff.mp hu
    have hjJ : J + ord v + 1 ≤ Nat.pair (Nat.pair (ord u) (ord v)) (J + ord v + 1) :=
      Nat.right_le_pair _ _
    obtain ⟨f, hfL, hf1, hf2⟩ := hJ (Nat.pair (Nat.pair (ord u) (ord v)) (J + ord v + 1)) (by omega)
    have haj : Nat.pair (Nat.pair (ord u) (ord v)) (J + ord v + 1) ≤
        a (Nat.pair (Nat.pair (ord u) (ord v)) (J + ord v + 1)) := ha.id_le _
    refine ⟨f, w, u, v, ⟨hwL, hwins, hwmin⟩, ⟨huL, hu'.1, hu'.2⟩, ⟨hvL, hv⟩,
      ⟨hfL, by omega, ?_⟩⟩
    rw [cutIndex_eq ha hf1 hf2, cutLabel_pair]
  choose F W U V hFWUV using hstep
  obtain ⟨ins, M, hins0, hinsS, hMS⟩ : ∃ (ins : ℕ → List α) (M : ℕ → ℕ), ins 0 = [] ∧
      (∀ r, ins (r + 1) = ins r ++ [F (ins r) (M r), W (ins r) (M r)]) ∧
      (∀ r, M (r + 1) = ord (F (ins r) (M r))) := by
    let st : ℕ → List α × ℕ := fun r => Nat.rec ([], 0)
      (fun _ p => (p.1 ++ [F p.1 p.2, W p.1 p.2], ord (F p.1 p.2))) r
    exact ⟨fun r => (st r).1, fun r => (st r).2, rfl, fun r => rfl, fun r => rfl⟩
  obtain ⟨fr, wr, ur, vr, hf, hw, hu, hv⟩ : ∃ fr wr ur vr : ℕ → α,
      (∀ r, fr r = F (ins r) (M r)) ∧ (∀ r, wr r = W (ins r) (M r)) ∧
      (∀ r, ur r = U (ins r) (M r)) ∧ (∀ r, vr r = V (ins r) (M r)) :=
    ⟨_, _, _, _, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have hR : ∀ r, (wr r ∈ L ∧ wr r ∉ ins r ∧ ∀ y ∈ L, y ∉ ins r → ord (wr r) ≤ ord y) ∧
      (ur r ∈ L ∧ M r < ord (ur r) ∧ ord (wr r) < ord (ur r)) ∧
      (vr r ∈ L ∧ ord (ur r) < ord (vr r)) ∧
      (fr r ∈ L ∧ ord (vr r) < ord (fr r) ∧
        cutLabel (cutIndex a (ord (fr r))) = (ord (ur r), ord (vr r))) := by
    intro r
    rw [hf, hw, hu, hv]
    exact hFWUV (ins r) (M r)
  have hinsS' : ∀ r, ins (r + 1) = ins r ++ [fr r, wr r] := fun r => by rw [hinsS, hf, hw]
  have hMS' : ∀ r, M (r + 1) = ord (fr r) := fun r => by rw [hMS, hf]
  obtain ⟨x, hx0, hx1⟩ : ∃ x : Generic.Stream α, (∀ r, x (2 * r) = fr r) ∧
      ∀ r, x (2 * r + 1) = wr r := by
    refine ⟨fun n => if n % 2 = 0 then fr (n / 2) else wr (n / 2), fun r => ?_, fun r => ?_⟩
    · simp only [show 2 * r % 2 = 0 by omega, show 2 * r / 2 = r by omega, if_true]
    · have h1 : ¬ (2 * r + 1) % 2 = 0 := by omega
      simp only [if_neg h1, show (2 * r + 1) / 2 = r by omega]
  have hinsEq : ∀ r, ins r = (List.range (2 * r)).map x := by
    intro r
    induction r with
    | zero => rw [hins0]; rfl
    | succ r ih =>
      rw [hinsS', ih, show 2 * (r + 1) = 2 * r + 1 + 1 by ring, List.range_succ, List.range_succ,
        List.map_append, List.map_append, List.append_assoc]
      simp [hx0, hx1]
  have hMb : ∀ r, ∀ y ∈ ins r, ord y ≤ M r := by
    intro r
    induction r with
    | zero => intro y hy; rw [hins0] at hy; exact absurd hy List.not_mem_nil
    | succ r ih =>
      intro y hy
      obtain ⟨-, ⟨-, huM, hwu⟩, ⟨-, huv⟩, ⟨-, hvf, -⟩⟩ := hR r
      rw [hMS']
      rw [hinsS'] at hy
      rcases List.mem_append.mp hy with hy | hy
      · have := ih y hy
        omega
      · rcases List.mem_pair.mp hy with rfl | rfl
        · exact le_rfl
        · omega
  have hbelow : ∀ r s, s < 2 * r → ord (x s) ≤ M r := fun r s hs =>
    hMb r _ (by rw [hinsEq]; exact List.mem_map.mpr ⟨s, List.mem_range.mpr hs, rfl⟩)
  have hout1 : ∀ r, Generic.output (activeGen ord a d) x (2 * r + 1) = ur r := fun r => by
    rw [activeGen_odd, hx0, (hR r).2.2.2.2.2, decodeRank_ord]
  have hout2 : ∀ r, Generic.output (activeGen ord a d) x (2 * r + 2) = vr r := fun r => by
    rw [activeGen_even, hx0, (hR r).2.2.2.2.2, decodeRank_ord]
  have hg : StrictMono fun k => ord (Generic.output (activeGen ord a d) x (k + 1)) := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    obtain ⟨r, rfl | rfl⟩ := Nat.even_or_odd' k
    · show ord (Generic.output (activeGen ord a d) x (2 * r + 1)) <
        ord (Generic.output (activeGen ord a d) x (2 * r + 2))
      rw [hout1, hout2]
      exact (hR r).2.2.1.2
    · show ord (Generic.output (activeGen ord a d) x (2 * r + 2)) <
        ord (Generic.output (activeGen ord a d) x (2 * (r + 1) + 1))
      rw [hout2, hout1]
      have h1 := (hR r).2.2.2.2.1
      have h2 := (hR (r + 1)).2.1.2.1
      rw [hMS'] at h2
      omega
  have hnorep : ∀ s t, 0 < s → s < t →
      Generic.output (activeGen ord a d) x s ≠ Generic.output (activeGen ord a d) x t := by
    intro s t hs hst he
    have := hg (show s - 1 < t - 1 by omega)
    simp only [Nat.sub_add_cancel hs, Nat.sub_add_cancel (show 1 ≤ t by omega), he] at this
    exact lt_irrefl _ this
  -- the stream is an enumeration of `L`
  have hlt : ∀ i i', i < i' → x i ≠ x i' := by
    intro i i' hii' he
    obtain ⟨r, rfl | rfl⟩ := Nat.even_or_odd' i'
    · have h1 := hbelow r i hii'
      obtain ⟨-, ⟨-, huM, -⟩, ⟨-, huv⟩, ⟨-, hvf, -⟩⟩ := hR r
      rw [he, hx0] at h1
      omega
    · rcases (show i < 2 * r ∨ i = 2 * r by omega) with hi | rfl
      · apply (hR r).1.2.1
        rw [← hx1, ← he, hinsEq]
        exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
      · obtain ⟨-, ⟨-, -, hwu⟩, ⟨-, huv⟩, ⟨-, hvf, -⟩⟩ := hR r
        rw [hx0, hx1] at he
        rw [he] at hvf
        omega
  have hinj : Function.Injective x := by
    intro i i' he
    rcases lt_trichotomy i i' with h | h | h
    · exact absurd he (hlt i i' h)
    · exact h
    · exact absurd he.symm (hlt i' i h)
  have hrange : Set.range x = L := by
    apply Set.Subset.antisymm
    · rintro _ ⟨n, rfl⟩
      obtain ⟨r, rfl | rfl⟩ := Nat.even_or_odd' n
      · rw [hx0]; exact (hR r).2.2.2.1
      · rw [hx1]; exact (hR r).1.1
    · intro y hy
      by_contra hny
      have hle : ∀ r, ord (wr r) ≤ ord y := fun r => (hR r).1.2.2 y hy fun hmem => by
        rw [hinsEq] at hmem
        obtain ⟨s, -, hs⟩ := List.mem_map.mp hmem
        exact hny ⟨s, hs⟩
      have hwinj : Function.Injective fun r => ord (wr r) := by
        intro r r' he
        have he' : x (2 * r + 1) = x (2 * r' + 1) := by
          rw [hx1, hx1]
          exact ord.injective he
        have := hinj he'
        omega
      apply Set.infinite_range_of_injective hwinj
      exact (Set.finite_Iic (ord y)).subset (by rintro _ ⟨r, rfl⟩; exact hle r)
  refine ⟨x, ⟨hinj, hrange⟩, fun t ht => ?_⟩
  obtain ⟨r, rfl | rfl⟩ : ∃ r, t = 2 * r + 1 ∨ t = 2 * r + 2 := ⟨(t - 1) / 2, by omega⟩
  · obtain ⟨-, ⟨huL, huM, -⟩, ⟨-, huv⟩, ⟨-, hvf, -⟩⟩ := hR r
    refine ⟨⟨by rw [hout1]; exact huL, ?_⟩, fun s hs hst => hnorep s _ hs hst⟩
    rw [hout1, Generic.mem_sample_iff]
    rintro ⟨s, hs, hse⟩
    rcases (show s < 2 * r ∨ s = 2 * r by omega) with hs' | rfl
    · have := hbelow r s hs'
      rw [hse] at this
      omega
    · rw [hx0] at hse
      rw [hse] at hvf
      omega
  · obtain ⟨-, ⟨-, huM, hwu⟩, ⟨hvL, huv⟩, ⟨-, hvf, -⟩⟩ := hR r
    refine ⟨⟨by rw [hout2]; exact hvL, ?_⟩, fun s hs hst => hnorep s _ hs hst⟩
    rw [hout2, Generic.mem_sample_iff]
    rintro ⟨s, hs, hse⟩
    rcases (show s < 2 * r ∨ s = 2 * r ∨ s = 2 * r + 1 by omega) with hs' | rfl | rfl
    · have := hbelow r s hs'
      rw [hse] at this
      omega
    · rw [hx0] at hse
      rw [hse] at hvf
      omega
    · rw [hx1] at hse
      rw [hse] at hwu
      omega

end GenLimit.BeyondAdversarialGeneration.Proofs
