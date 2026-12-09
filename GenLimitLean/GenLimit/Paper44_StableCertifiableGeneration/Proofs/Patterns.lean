import GenLimit.Paper44_StableCertifiableGeneration.Proofs.Identification
import GenLimit.Paper44_StableCertifiableGeneration.PatternLanguages

/-!
# Theorems 3.7 and 3.8: the generation parts

* Erasing pattern languages of patterns with a variable are infinite, and
  the collections `eP_Σ`, `eTFP_Σ` are countable.
* `eTFP_Σ`: replacing every letter `c` of a word `w ∈ L_E(α)` by `c^k`
  stays in `L_E(α)` (α is terminal-free), so any nonempty word certifies,
  and two distinct examples contain a nonempty word (2-uniform). The empty
  word lies in every `L_E(x^r)`, and `⋂_r L_E(x^r) = {ε}` (not 1-uniform).
* `eP_Σ` is not uniformly generatable: `L_E(xaxb) ∩ L_E(yaby) =
  {b^j a b^(j+1)}` and `L_E(z₁^1 ⋯ z_{m−1}^(m−1) a z₀ z₁^2 ⋯ z_{m−1}^m)` cuts
  this down to `j < m`.
-/

namespace GenLimit.StableCertifiableGeneration

universe u

variable {Γ : Type u}

theorem identifiableInLimit_mono {X : Type*} {H H' : Set (Set X)} (h : H' ⊆ H)
    (hH : IdentifiableInLimit H) : IdentifiableInLimit H' := by
  obtain ⟨A, hA⟩ := hH
  exact ⟨A, fun K hK e he => hA K (h hK) e he⟩

theorem uniformlyGeneratableAt_mono_class {X : Type*} {H H' : Set (Set X)} (h : H' ⊆ H)
    {i : ℕ} (hH : UniformlyGeneratableAt H i) : UniformlyGeneratableAt H' i := by
  obtain ⟨G, hG⟩ := hH
  exact ⟨G, fun K hK e he n hn => hG K (h hK) e he n hn⟩

theorem eraseSubst_nil (h : ℕ → List Γ) : eraseSubst h ([] : Pattern Γ) = [] := by
  simp [eraseSubst]

theorem eraseSubst_cons (h : ℕ → List Γ) (x : Γ ⊕ ℕ) (p : Pattern Γ) :
    eraseSubst h (x :: p) = Sum.elim (fun a => [a]) h x ++ eraseSubst h p := by
  simp [eraseSubst]

theorem eraseSubst_append (h : ℕ → List Γ) (p q : Pattern Γ) :
    eraseSubst h (p ++ q) = eraseSubst h p ++ eraseSubst h q := by
  simp [eraseSubst]

theorem length_le_eraseSubst {h : ℕ → List Γ} {p : Pattern Γ} {i : ℕ}
    (hi : (Sum.inr i : Γ ⊕ ℕ) ∈ p) : (h i).length ≤ (eraseSubst h p).length := by
  induction p with
  | nil => simp at hi
  | cons x p ih =>
    rw [eraseSubst_cons, List.length_append]
    rcases List.mem_cons.1 hi with rfl | hi'
    · simp
    · have := ih hi'
      omega

theorem erasingLanguage_infinite [Nonempty Γ] {p : Pattern Γ} (hp : p.HasVariable) :
    (erasingLanguage p).Infinite := by
  obtain ⟨i, hi⟩ := hp
  obtain ⟨c⟩ := ‹Nonempty Γ›
  intro hfin
  obtain ⟨B, hB⟩ := (hfin.image List.length).bddAbove
  have hmem : eraseSubst (fun _ => List.replicate (B + 1) c) p ∈ erasingLanguage p := ⟨_, rfl⟩
  have h1 := length_le_eraseSubst (h := fun _ => List.replicate (B + 1) c) hi
  have h2 := hB (Set.mem_image_of_mem List.length hmem)
  simp only [List.length_replicate] at h1
  omega

theorem eTFPClass_subset_ePClass : eTFPClass Γ ⊆ ePClass Γ := by
  rintro L ⟨p, hne, htf, rfl⟩
  refine ⟨p, ?_, rfl⟩
  cases p with
  | nil => exact absurd rfl hne
  | cons x p =>
    rcases x with a | i
    · exact absurd (by simp) (htf a)
    · exact ⟨i, by simp⟩

theorem ePClass_countable [Countable Γ] : (ePClass Γ).Countable := by
  refine (Set.countable_range (erasingLanguage : Pattern Γ → Set (List Γ))).mono ?_
  rintro L ⟨p, -, hL⟩
  exact ⟨p, hL.symm⟩

theorem ePClass_uus [Nonempty Γ] : Generic.UUS (ePClass Γ) := by
  rintro L ⟨p, hp, rfl⟩
  exact erasingLanguage_infinite hp

theorem eTFPClass_uus [Nonempty Γ] : Generic.UUS (eTFPClass Γ) := fun L hL =>
  ePClass_uus L (eTFPClass_subset_ePClass hL)

/-! ## Terminal-free patterns -/

/-- Replace every letter `c` by `c^k`. -/
def inflate (k : ℕ) (w : List Γ) : List Γ := w.flatMap fun c => List.replicate k c

theorem inflate_append (k : ℕ) (u v : List Γ) :
    inflate k (u ++ v) = inflate k u ++ inflate k v := by
  simp [inflate]

theorem length_inflate (k : ℕ) (w : List Γ) : (inflate k w).length = k * w.length := by
  induction w with
  | nil => simp [inflate]
  | cons c w ih =>
    have : inflate k (c :: w) = List.replicate k c ++ inflate k w := by simp [inflate]
    rw [this, List.length_append, List.length_replicate, ih, List.length_cons, Nat.mul_succ]
    omega

theorem eraseSubst_inflate {p : Pattern Γ} (hp : p.IsTerminalFree) (h : ℕ → List Γ) (k : ℕ) :
    eraseSubst (fun i => inflate k (h i)) p = inflate k (eraseSubst h p) := by
  induction p with
  | nil => simp [eraseSubst_nil, inflate]
  | cons x p ih =>
    have hp' : Pattern.IsTerminalFree p := fun a ha => hp a (List.mem_cons_of_mem _ ha)
    rcases x with a | i
    · exact absurd (by simp) (hp a)
    · rw [eraseSubst_cons, eraseSubst_cons, inflate_append, ih hp']
      rfl

theorem inflate_mem {p : Pattern Γ} (hp : p.IsTerminalFree) {w : List Γ}
    (hw : w ∈ erasingLanguage p) (k : ℕ) : inflate k w ∈ erasingLanguage p := by
  obtain ⟨h, rfl⟩ := hw
  exact ⟨fun i => inflate k (h i), eraseSubst_inflate hp h k⟩

theorem inflations_infinite {w : List Γ} (hw : w ≠ []) :
    {v | ∃ k, v = inflate (k + 1) w}.Infinite := by
  have : {v | ∃ k, v = inflate (k + 1) w} = Set.range (fun k : ℕ => inflate (k + 1) w) := by
    ext v
    simp [eq_comm]
  rw [this]
  refine Set.infinite_range_of_injective fun k k' hkk => ?_
  have hl := congrArg List.length hkk
  simp only [length_inflate] at hl
  have hpos : 0 < w.length := List.length_pos_iff.2 hw
  have := Nat.eq_of_mul_eq_mul_right hpos hl
  omega

theorem nil_mem_erasingLanguage {p : Pattern Γ} (hp : p.IsTerminalFree) :
    [] ∈ erasingLanguage p := by
  refine ⟨fun _ => [], ?_⟩
  induction p with
  | nil => exact eraseSubst_nil _
  | cons x p ih =>
    have hp' : Pattern.IsTerminalFree p := fun a ha => hp a (List.mem_cons_of_mem _ ha)
    rcases x with a | i
    · exact absurd (by simp) (hp a)
    · rw [eraseSubst_cons, ih hp']
      rfl

theorem infinite_list [Nonempty Γ] : Infinite (List Γ) :=
  Set.infinite_univ_iff.1
    ((erasingLanguage_infinite (p := ([Sum.inr 0] : Pattern Γ)) ⟨0, by simp⟩).mono
      (Set.subset_univ _))

theorem eTFPClass_hasCertifyingWitnesses [Nonempty Γ] :
    HasCertifyingWitnesses (eTFPClass Γ) := by
  intro K hK
  have hinf := eTFPClass_uus K hK
  obtain ⟨w, hwK, hw0⟩ := (hinf.diff (Set.finite_singleton ([] : List Γ))).nonempty
  have hw0' : w ≠ [] := by simpa using hw0
  refine ⟨{w}, by simpa using hwK, ?_⟩
  refine (inflations_infinite hw0').mono ?_
  rintro v ⟨k, rfl⟩ L ⟨hLH, hSL⟩
  obtain ⟨q, -, hqtf, rfl⟩ := hLH
  exact inflate_mem hqtf (hSL (by simp)) (k + 1)

theorem eTFPClass_uniformAt_two [Countable Γ] [Nonempty Γ] :
    UniformlyGeneratableAt (eTFPClass Γ) 2 := by
  haveI : Infinite (List Γ) := infinite_list
  refine ⟨Generator.ofFun
    (fun σ => {v | ∃ w ∈ σ, w ≠ [] ∧ ∃ k, v = inflate (k + 1) w}), ?_⟩
  intro K hK e he n hn
  obtain ⟨p, -, hp, rfl⟩ := hK
  have hne : e 0 ≠ e 1 := fun h => by simpa using he.injective h
  have h0 : e 0 ∈ textPrefix e n := by
    simp only [textPrefix, List.mem_map, List.mem_range]
    exact ⟨0, by omega, rfl⟩
  have h1 : e 1 ∈ textPrefix e n := by
    simp only [textPrefix, List.mem_map, List.mem_range]
    exact ⟨1, by omega, rfl⟩
  have hex : ∃ w ∈ textPrefix e n, w ≠ [] := by
    by_cases h : e 0 = []
    · exact ⟨e 1, h1, fun h' => hne (h.trans h'.symm)⟩
    · exact ⟨e 0, h0, h⟩
  obtain ⟨w, hw, hw0⟩ := hex
  have hinf : ({v | ∃ w ∈ textPrefix e n, w ≠ [] ∧ ∃ k, v = inflate (k + 1) w}).Infinite :=
    (inflations_infinite hw0).mono fun v hv => by
      obtain ⟨k, hk⟩ := hv
      exact ⟨w, hw, hw0, k, hk⟩
  rw [Generator.ofFun_apply_of_infinite hinf]
  rintro v ⟨w', hw', -, k, rfl⟩
  exact inflate_mem hp (he.supp_textPrefix_subset n hw') (k + 1)

theorem eTFPClass_not_uniformAt_one [Countable Γ] [Nonempty Γ] :
    ¬ UniformlyGeneratableAt (eTFPClass Γ) 1 := by
  rintro ⟨G, hG⟩
  have htf : ∀ r : ℕ, Pattern.IsTerminalFree (List.replicate r (Sum.inr 0) : Pattern Γ) :=
    fun r a ha => by simp [List.mem_replicate] at ha
  have hsub : ∀ r, 1 ≤ r → G [[]] ⊆ erasingLanguage (List.replicate r (Sum.inr 0) : Pattern Γ) := by
    intro r hr
    have hmem : erasingLanguage (List.replicate r (Sum.inr 0) : Pattern Γ) ∈ eTFPClass Γ :=
      ⟨_, List.ne_nil_of_length_pos (by simpa using hr), htf r, rfl⟩
    refine hG.subset_of_nodup hmem (eTFPClass_uus _ hmem) (σ := [[]])
      (List.nodup_singleton _) ?_ (by simp)
    intro x hx
    have : x = [] := by simpa [supp] using hx
    subst this
    exact nil_mem_erasingLanguage (htf r)
  obtain ⟨w, hwG, hw0⟩ := ((G.infinite_toFun [[]]).diff (Set.finite_singleton ([] : List Γ))).nonempty
  have hw0' : w ≠ [] := by simpa using hw0
  obtain ⟨h, hh⟩ := hsub (w.length + 1) (by omega) hwG
  have hlen : ∀ r : ℕ, (eraseSubst h (List.replicate r (Sum.inr 0) : Pattern Γ)).length
      = r * (h 0).length := by
    intro r
    induction r with
    | zero => simp [eraseSubst_nil]
    | succ r ih =>
      rw [List.replicate_succ, eraseSubst_cons, List.length_append, ih]
      simp only [Sum.elim_inr]
      rw [Nat.succ_mul]
      omega
  have := hlen (w.length + 1)
  rw [hh] at this
  have hpos : 0 < w.length := List.length_pos_iff.2 hw0'
  have h0 : 0 < (h 0).length := by
    rcases Nat.eq_zero_or_pos (h 0).length with h' | h'
    · rw [h'] at this; omega
    · exact h'
  have := Nat.le_mul_of_pos_right (w.length + 1) h0
  omega

/-! ## Patterns with terminals: no uniform threshold -/

/-- The word equation `u a u b = v a b v` (with `a ≠ b`) forces `u = v = b^j`. -/
theorem replicate_of_snoc {b : Γ} :
    ∀ u : List Γ, u ++ [b] = b :: u → u = List.replicate u.length b
  | [], _ => rfl
  | x :: u, h => by
    have h' : x :: (u ++ [b]) = b :: x :: u := by simpa using h
    obtain ⟨rfl, h2⟩ := List.cons.inj h'
    have ih := replicate_of_snoc u h2
    rw [List.length_cons, List.replicate_succ]
    exact congrArg (x :: ·) ih

theorem word_equation {a b : Γ} (hab : a ≠ b) {u v : List Γ}
    (h : u ++ a :: u ++ [b] = v ++ a :: b :: v) : ∃ j, u = List.replicate j b ∧ v = u := by
  have hl := congrArg List.length h
  simp only [List.length_append, List.length_cons, List.length_nil] at hl
  have hlen : u.length = v.length := by omega
  have h' : u ++ (a :: (u ++ [b])) = v ++ (a :: (b :: v)) := by simpa using h
  obtain ⟨huv, h2⟩ := List.append_inj h' hlen
  have h3 : u ++ [b] = b :: v := (List.cons.inj h2).2
  have h3' : u ++ [b] = b :: u := by rw [h3, huv]
  exact ⟨_, replicate_of_snoc u h3', huv.symm⟩

theorem split_unique {a : Γ} :
    ∀ {L L' R R' : List Γ}, a ∉ L → a ∉ L' → L ++ a :: R = L' ++ a :: R' → L = L' ∧ R = R'
  | [], [], R, R', _, _, h => ⟨rfl, (List.cons.inj h).2⟩
  | [], y :: L', R, R', _, hL', h => by
    have := (List.cons.inj h).1
    exact absurd (by simp [this]) hL'
  | x :: L, [], R, R', hL, _, h => by
    have := (List.cons.inj h).1
    exact absurd (by simp [this]) hL
  | x :: L, y :: L', R, R', hL, hL', h => by
    obtain ⟨rfl, h2⟩ := List.cons.inj h
    have := split_unique (fun h => hL (List.mem_cons_of_mem _ h))
      (fun h => hL' (List.mem_cons_of_mem _ h)) h2
    exact ⟨by rw [this.1], this.2⟩

/-- Left half of the third pattern. -/
def leftPat (M : ℕ) : Pattern Γ := (List.range M).flatMap fun i => List.replicate i (Sum.inr i)

/-- Right half of the third pattern. -/
def rightPat (M : ℕ) : Pattern Γ :=
  (List.range M).flatMap fun i => List.replicate (i + 1) (Sum.inr i)

theorem leftPat_succ (M : ℕ) :
    (leftPat (M + 1) : Pattern Γ) = leftPat M ++ List.replicate M (Sum.inr M) := by
  simp [leftPat, List.range_succ]

theorem rightPat_succ (M : ℕ) :
    (rightPat (M + 1) : Pattern Γ) = rightPat M ++ List.replicate (M + 1) (Sum.inr M) := by
  simp [rightPat, List.range_succ]

theorem eraseSubst_replicate (h : ℕ → List Γ) (n i : ℕ) :
    eraseSubst h (List.replicate n (Sum.inr i) : Pattern Γ) = (List.replicate n (h i)).flatten := by
  induction n with
  | zero => simp [eraseSubst_nil]
  | succ n ih => rw [List.replicate_succ, eraseSubst_cons, ih, List.replicate_succ]; rfl

theorem length_eraseSubst_replicate (h : ℕ → List Γ) (n i : ℕ) :
    (eraseSubst h (List.replicate n (Sum.inr i) : Pattern Γ)).length = n * (h i).length := by
  rw [eraseSubst_replicate]
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, List.flatten_cons, List.length_append, ih, Nat.succ_mul]; omega

theorem length_left (h : ℕ → List Γ) (M : ℕ) :
    (eraseSubst h (leftPat M : Pattern Γ)).length = ∑ i ∈ Finset.range M, i * (h i).length := by
  induction M with
  | zero => simp [leftPat, eraseSubst_nil]
  | succ M ih =>
    rw [leftPat_succ, eraseSubst_append, List.length_append, ih, length_eraseSubst_replicate,
      Finset.sum_range_succ]

theorem length_right (h : ℕ → List Γ) (M : ℕ) :
    (eraseSubst h (rightPat M : Pattern Γ)).length =
      ∑ i ∈ Finset.range M, (i + 1) * (h i).length := by
  induction M with
  | zero => simp [rightPat, eraseSubst_nil]
  | succ M ih =>
    rw [rightPat_succ, eraseSubst_append, List.length_append, ih, length_eraseSubst_replicate,
      Finset.sum_range_succ]

/-- The substitution sending only the variable `j` to `[b]`. -/
def hj (b : Γ) (j : ℕ) : ℕ → List Γ := fun i => if i = j then [b] else []

theorem left_hj (b : Γ) (j M : ℕ) :
    eraseSubst (hj b j) (leftPat M : Pattern Γ) = if j < M then List.replicate j b else [] := by
  induction M with
  | zero => simp [leftPat, eraseSubst_nil]
  | succ M ih =>
    rw [leftPat_succ, eraseSubst_append, ih, eraseSubst_replicate]
    by_cases hM : M = j
    · subst hM
      simp [hj]
    · have : (List.replicate M (hj b j M)).flatten = [] := by simp [hj, hM]
      rw [this]
      have : j < M + 1 ↔ j < M := by omega
      simp [this]

theorem right_hj (b : Γ) (j M : ℕ) :
    eraseSubst (hj b j) (rightPat M : Pattern Γ) =
      if j < M then List.replicate (j + 1) b else [] := by
  induction M with
  | zero => simp [rightPat, eraseSubst_nil]
  | succ M ih =>
    rw [rightPat_succ, eraseSubst_append, ih, eraseSubst_replicate]
    by_cases hM : M = j
    · subst hM
      simp [hj]
    · have : (List.replicate (M + 1) (hj b j M)).flatten = [] := by simp [hj, hM]
      rw [this]
      have : j < M + 1 ↔ j < M := by omega
      simp [this]

/-- The words `b^j a b^(j+1)`. -/
def wj (a b : Γ) (j : ℕ) : List Γ := List.replicate j b ++ a :: List.replicate (j + 1) b

theorem wj_injective (a b : Γ) : Function.Injective (wj a b) := by
  intro j k h
  have := congrArg List.length h
  simp [wj] at this
  omega

/-- The patterns `x a x b`, `y a b y`, and the cut-off pattern. -/
def pat1 (a b : Γ) : Pattern Γ := [Sum.inr 0, Sum.inl a, Sum.inr 0, Sum.inl b]
def pat2 (a b : Γ) : Pattern Γ := [Sum.inr 0, Sum.inl a, Sum.inl b, Sum.inr 0]
def pat3 (a : Γ) (M : ℕ) : Pattern Γ := leftPat M ++ Sum.inl a :: rightPat M

theorem wj_mem1 (a b : Γ) (j : ℕ) : wj a b j ∈ erasingLanguage (pat1 a b) := by
  refine ⟨fun _ => List.replicate j b, ?_⟩
  simp [eraseSubst, pat1, wj, List.replicate_succ']

theorem wj_mem2 (a b : Γ) (j : ℕ) : wj a b j ∈ erasingLanguage (pat2 a b) := by
  refine ⟨fun _ => List.replicate j b, ?_⟩
  simp [eraseSubst, pat2, wj, List.replicate_succ]

theorem wj_mem3 (a b : Γ) {j M : ℕ} (hjM : j < M) :
    wj a b j ∈ erasingLanguage (pat3 a M) := by
  refine ⟨hj b j, ?_⟩
  rw [pat3, eraseSubst_append, eraseSubst_cons, left_hj, right_hj]
  simp [wj, hjM]

theorem inter_subset {a b : Γ} (hab : a ≠ b) {x : List Γ}
    (h1 : x ∈ erasingLanguage (pat1 a b)) (h2 : x ∈ erasingLanguage (pat2 a b)) :
    ∃ j, x = wj a b j := by
  obtain ⟨g1, rfl⟩ := h1
  obtain ⟨g2, e⟩ := h2
  have e' : g1 0 ++ a :: g1 0 ++ [b] = g2 0 ++ a :: b :: g2 0 := by
    have := e.symm
    simp [eraseSubst, pat1, pat2] at this
    simpa using this
  obtain ⟨j, hu, hv⟩ := word_equation hab e'
  refine ⟨j, ?_⟩
  simp [eraseSubst, pat1, wj, hu, List.replicate_succ']

theorem sum_const_mul (c : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ Finset.range n, c * f i = c * ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, Nat.mul_add]

theorem lt_of_mem3 {a b : Γ} (hab : a ≠ b) {j M : ℕ}
    (h : wj a b j ∈ erasingLanguage (pat3 a M)) : j < M := by
  classical
  obtain ⟨g, hg⟩ := h
  rw [pat3, eraseSubst_append, eraseSubst_cons] at hg
  have hg' : eraseSubst g (leftPat M : Pattern Γ) ++ a :: eraseSubst g (rightPat M : Pattern Γ) =
      List.replicate j b ++ a :: List.replicate (j + 1) b := by simpa [wj] using hg
  have hba : b ≠ a := hab.symm
  have hc := congrArg (List.count a) hg'
  simp [List.count_append, List.count_replicate, hba] at hc
  have hL0 : a ∉ eraseSubst g (leftPat M : Pattern Γ) := by
    rw [← List.count_eq_zero]; omega
  obtain ⟨hL, hR⟩ := split_unique hL0 (by simp [List.mem_replicate, hab]) hg'
  have hl1 := congrArg List.length hL
  have hl2 := congrArg List.length hR
  rw [length_left, List.length_replicate] at hl1
  rw [length_right, List.length_replicate] at hl2
  have hsum : ∑ i ∈ Finset.range M, (i + 1) * (g i).length =
      ∑ i ∈ Finset.range M, i * (g i).length + ∑ i ∈ Finset.range M, (g i).length := by
    simp [add_mul, Finset.sum_add_distrib]
  have hS : ∑ i ∈ Finset.range M, (g i).length = 1 := by omega
  have hM : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · subst h0; simp at hS
    · exact h0
  have hle : ∑ i ∈ Finset.range M, i * (g i).length ≤
      ∑ i ∈ Finset.range M, (M - 1) * (g i).length := by
    refine Finset.sum_le_sum fun i hi => ?_
    have := Finset.mem_range.1 hi
    exact Nat.mul_le_mul_right _ (by omega)
  rw [sum_const_mul, hS] at hle
  omega

theorem ePClass_not_uniform [Countable Γ] {a b : Γ} (hab : a ≠ b) :
    ¬ UniformlyGeneratable (ePClass Γ) := by
  rintro ⟨m, G, hG⟩
  haveI : Nonempty Γ := ⟨a⟩
  set M := m + 1 with hM
  set σ : List (List Γ) := (List.range M).map (wj a b) with hσ
  have hnd : σ.Nodup := (List.nodup_range).map (wj_injective a b)
  have hlen : m ≤ σ.length := by simp [hσ, hM]
  have hmemσ : ∀ x ∈ σ, ∃ j < M, wj a b j = x := by
    intro x hx
    simpa [hσ] using hx
  have hv1 : Pattern.HasVariable (pat1 a b) := ⟨0, by simp [pat1]⟩
  have hv2 : Pattern.HasVariable (pat2 a b) := ⟨0, by simp [pat2]⟩
  have hv3 : Pattern.HasVariable (pat3 a M) :=
    ⟨0, by simp [pat3, rightPat, hM, List.range_succ]; exact Or.inr (by omega)⟩
  have hsub : ∀ {p : Pattern Γ}, p.HasVariable → (∀ x ∈ σ, x ∈ erasingLanguage p) →
      G σ ⊆ erasingLanguage p := by
    intro p hp hσp
    have hmem : erasingLanguage p ∈ ePClass Γ := ⟨p, hp, rfl⟩
    exact hG.subset_of_nodup hmem (ePClass_uus _ hmem) hnd (fun x hx => hσp x hx) hlen
  have s1 := hsub hv1 fun x hx => by
    obtain ⟨j, -, rfl⟩ := hmemσ x hx
    exact wj_mem1 a b j
  have s2 := hsub hv2 fun x hx => by
    obtain ⟨j, -, rfl⟩ := hmemσ x hx
    exact wj_mem2 a b j
  have s3 := hsub hv3 fun x hx => by
    obtain ⟨j, hjM, rfl⟩ := hmemσ x hx
    exact wj_mem3 a b hjM
  have hfin : (G σ).Finite := by
    refine (supp_finite σ).subset fun x hx => ?_
    obtain ⟨j, rfl⟩ := inter_subset hab (s1 hx) (s2 hx)
    have hjM := lt_of_mem3 hab (s3 hx)
    show wj a b j ∈ σ
    simp [hσ]
    exact ⟨j, hjM, rfl⟩
  exact (G.infinite_toFun σ) hfin

end GenLimit.StableCertifiableGeneration
