import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Proofs.Prefix
import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Proofs.FourLanguages

/-!
# Paper 47 proofs: Theorem 13 at budget one, the grammar side

Blueprint ids BO1–BO12 (added in step 3). From descriptions `g, h` with
languages `A, B` and a separator `c` larger than every letter of `g, h`,
three primitive recursive grammars give
`M₁ = A c Bᴿ`, `M₂ = B c Aᴿ`, `M₃ = {u c uᴿ : u ∈ {0,…,c-1}*}`.
Their pairwise intersections lie in `{u c vᴿ : u, v ∈ A ∩ B}`, and all three
meet in `{u c uᴿ : u ∈ A ∩ B}`. Three distinct languages always have the
two-in/two-out property, so the one-query adversary FA4 applies (the paper
uses four languages; three suffice for this argument).
-/

namespace GenLimit.SampleComplexityNPF.Proofs

open GenLimit.ComplexityBarriers GenLimit.ComplexityBarriers.CFG
open scoped Classical

/-! ## Renaming nonterminals -/

/-- BO1: rename the nonterminals of a right-hand side. -/
def renRhs (φ : ℕ → ℕ) (rhs : List (ℕ ⊕ ℕ)) : List (ℕ ⊕ ℕ) := rhs.map (Sum.map id φ)

/-- BO1: rename a grammar symbol. -/
def renSym (φ : ℕ → ℕ) : Symbol ℕ ℕ → Symbol ℕ ℕ
  | .terminal a => .terminal a
  | .nonterminal A => .nonterminal (φ A)

theorem map_symbol_renRhs (φ : ℕ → ℕ) (rhs : List (ℕ ⊕ ℕ)) :
    (renRhs φ rhs).map symbol = (rhs.map symbol).map (renSym φ) := by
  induction rhs with
  | nil => rfl
  | cons x rhs ih =>
    cases x <;> simp only [renRhs, List.map_cons, Sum.map_inl, Sum.map_inr, symbol, renSym, id] at ih ⊢ <;>
      rw [ih]

/-- BO2: derivations of `g` give derivations of `G` after renaming. -/
theorem reads_rename_sound {g G : Description} {φ : ℕ → ℕ}
    (hsound : ∀ r ∈ g.2, (φ r.1, renRhs φ r.2) ∈ G.2)
    {s : List (Symbol ℕ (grammar g).NT)} {w : List ℕ} (h : Reads (grammar g) s w) :
    Reads (grammar G) (s.map (renSym φ)) w := by
  induction h with
  | empty => exact .empty
  | letter a _ ih => exact .letter a ih
  | @expand r s w hr _ ih =>
    change (r : ContextFreeRule ℕ ℕ) ∈ (g.2.map rule).toFinset at hr
    simp only [List.mem_toFinset, List.mem_map] at hr
    obtain ⟨⟨A, rhs⟩, hmem, rfl⟩ := hr
    show Reads (grammar G) (.nonterminal (φ A) :: s.map (renSym φ)) w
    apply Reads.expand (g := grammar G) (r := rule (φ A, renRhs φ rhs))
    · change _ ∈ (G.2.map rule).toFinset
      exact List.mem_toFinset.mpr (List.mem_map_of_mem (hsound _ hmem))
    · have := ih
      simp only [rule, List.map_append] at this ⊢
      rw [map_symbol_renRhs]
      exact this

/-- BO3: derivations of `G` from renamed strings come from `g`. -/
theorem reads_rename_restrict {g G : Description} {φ : ℕ → ℕ}
    (hcomp : ∀ A rhs, (φ A, rhs) ∈ G.2 → ∃ rhs₀, (A, rhs₀) ∈ g.2 ∧ rhs = renRhs φ rhs₀)
    {S : List (Symbol ℕ (grammar G).NT)} {w : List ℕ} (h : Reads (grammar G) S w) :
    ∀ s : List (Symbol ℕ (grammar g).NT), S = s.map (renSym φ) → Reads (grammar g) s w := by
  induction h with
  | empty =>
    intro s hs
    have : s = [] := List.map_eq_nil_iff.mp hs.symm
    subst this
    exact .empty
  | @letter S w a _ ih =>
    intro s hs
    cases s with
    | nil => simp at hs
    | cons x s =>
      simp only [List.map_cons, List.cons.injEq] at hs
      obtain ⟨hx, hS⟩ := hs
      cases x with
      | terminal b =>
        simp only [renSym, Symbol.terminal.injEq] at hx
        subst hx
        exact .letter _ (ih s hS)
      | nonterminal B => simp [renSym] at hx
  | @expand r S w hr _ ih =>
    intro s hs
    cases s with
    | nil => simp at hs
    | cons x s =>
      simp only [List.map_cons, List.cons.injEq] at hs
      obtain ⟨hx, hS⟩ := hs
      cases x with
      | terminal b => simp [renSym] at hx
      | nonterminal B =>
        simp only [renSym, Symbol.nonterminal.injEq] at hx
        change (r : ContextFreeRule ℕ ℕ) ∈ (G.2.map rule).toFinset at hr
        simp only [List.mem_toFinset, List.mem_map] at hr
        obtain ⟨⟨A, rhs⟩, hmem, rfl⟩ := hr
        change A = φ B at hx
        subst hx
        obtain ⟨rhs₀, hmem₀, rfl⟩ := hcomp B rhs hmem
        apply Reads.expand (g := grammar g) (r := rule (B, rhs₀))
        · change rule (B, rhs₀) ∈ (g.2.map rule).toFinset
          exact List.mem_toFinset.mpr (List.mem_map_of_mem hmem₀)
        · apply ih
          simp only [rule, hS, List.map_append]
          rw [map_symbol_renRhs]

/-! ## Concatenation with a separator -/

/-- BO4: `S → S₁ c S₂`, with the names of `g₁` sent to odd and those of `g₂`
to positive even numbers. -/
def catDesc (g₁ : Description) (c : ℕ) (g₂ : Description) : Description :=
  (0, (0, [Sum.inr (2 * g₁.1 + 1), Sum.inl c, Sum.inr (2 * g₂.1 + 2)]) ::
    ((g₁.2.map fun r => (2 * r.1 + 1, renRhs (fun A => 2 * A + 1) r.2)) ++
      (g₂.2.map fun r => (2 * r.1 + 2, renRhs (fun A => 2 * A + 2) r.2))))

theorem catDesc_sound₁ (g₁ : Description) (c : ℕ) (g₂ : Description) :
    ∀ r ∈ g₁.2, ((fun A => 2 * A + 1) r.1, renRhs (fun A => 2 * A + 1) r.2) ∈
      (catDesc g₁ c g₂).2 := fun r hr =>
  List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem (f := fun r =>
    (2 * r.1 + 1, renRhs (fun A => 2 * A + 1) r.2)) hr))

theorem catDesc_sound₂ (g₁ : Description) (c : ℕ) (g₂ : Description) :
    ∀ r ∈ g₂.2, ((fun A => 2 * A + 2) r.1, renRhs (fun A => 2 * A + 2) r.2) ∈
      (catDesc g₁ c g₂).2 := fun r hr =>
  List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem (f := fun r =>
    (2 * r.1 + 2, renRhs (fun A => 2 * A + 2) r.2)) hr))

theorem catDesc_comp₁ (g₁ : Description) (c : ℕ) (g₂ : Description) :
    ∀ A rhs, ((fun A => 2 * A + 1) A, rhs) ∈ (catDesc g₁ c g₂).2 →
      ∃ rhs₀, (A, rhs₀) ∈ g₁.2 ∧ rhs = renRhs (fun A => 2 * A + 1) rhs₀ := by
  intro A rhs h
  simp only [catDesc, List.mem_cons, List.mem_append, List.mem_map, Prod.mk.injEq] at h
  rcases h with ⟨h, -⟩ | ⟨r, hr, h1, h2⟩ | ⟨r, hr, h1, -⟩
  · omega
  · have : r.1 = A := by omega
    exact ⟨r.2, by rw [← this]; exact hr, h2.symm⟩
  · omega

theorem catDesc_comp₂ (g₁ : Description) (c : ℕ) (g₂ : Description) :
    ∀ A rhs, ((fun A => 2 * A + 2) A, rhs) ∈ (catDesc g₁ c g₂).2 →
      ∃ rhs₀, (A, rhs₀) ∈ g₂.2 ∧ rhs = renRhs (fun A => 2 * A + 2) rhs₀ := by
  intro A rhs h
  simp only [catDesc, List.mem_cons, List.mem_append, List.mem_map, Prod.mk.injEq] at h
  rcases h with ⟨h, -⟩ | ⟨r, hr, h1, -⟩ | ⟨r, hr, h1, h2⟩
  · omega
  · omega
  · have : r.1 = A := by omega
    exact ⟨r.2, by rw [← this]; exact hr, h2.symm⟩

/-- BO5: the concatenation grammar generates `L(g₁) c L(g₂)`. -/
theorem language_catDesc (g₁ : Description) (c : ℕ) (g₂ : Description) :
    CFG.language (catDesc g₁ c g₂) =
      {w | ∃ u ∈ CFG.language g₁, ∃ v ∈ CFG.language g₂, w = u ++ c :: v} := by
  ext w
  rw [CFG.mem_language]
  change Reads (grammar (catDesc g₁ c g₂)) [.nonterminal (0 : ℕ)] w ↔ _
  rw [CFG.expand_iff]
  simp only [Set.mem_setOf_eq, CFG.mem_language]
  constructor
  · rintro ⟨rhs, hmem, hr⟩
    simp only [catDesc, List.mem_cons, List.mem_append, List.mem_map, Prod.mk.injEq] at hmem
    rcases hmem with ⟨-, rfl⟩ | ⟨r, -, h1, -⟩ | ⟨r, -, h1, -⟩
    · have hr' : Reads (grammar (catDesc g₁ c g₂)) ([.nonterminal (2 * g₁.1 + 1)] ++
          ([.terminal c] ++ [.nonterminal (2 * g₂.1 + 2)])) w := by
        simpa [symbol] using hr
      obtain ⟨u, v', rfl, hu, hv'⟩ := Reads.split hr'
      obtain ⟨x, v, rfl, hx, hv⟩ := Reads.split hv'
      obtain ⟨y, rfl, hy⟩ := (letter_iff _ _ _).mp hx
      rw [empty_iff] at hy
      subst hy
      refine ⟨u, reads_rename_restrict (φ := fun A => 2 * A + 1) (catDesc_comp₁ g₁ c g₂) hu
          [.nonterminal g₁.1] rfl,
        v, reads_rename_restrict (φ := fun A => 2 * A + 2) (catDesc_comp₂ g₁ c g₂) hv
          [.nonterminal g₂.1] rfl, by simp⟩
    · omega
    · omega
  · rintro ⟨u, hu, v, hv, rfl⟩
    refine ⟨[Sum.inr (2 * g₁.1 + 1), Sum.inl c, Sum.inr (2 * g₂.1 + 2)], List.mem_cons_self, ?_⟩
    have h1 := reads_rename_sound (G := catDesc g₁ c g₂) (φ := fun A => 2 * A + 1)
      (catDesc_sound₁ g₁ c g₂) hu
    have h2 := reads_rename_sound (G := catDesc g₁ c g₂) (φ := fun A => 2 * A + 2)
      (catDesc_sound₂ g₁ c g₂) hv
    have := Reads.append h1 (Reads.letter c h2)
    simpa [symbol, renSym] using this

/-! ## Reversal -/

/-- BO6: reverse every right-hand side. -/
def revDesc (g : Description) : Description := (g.1, g.2.map fun r => (r.1, r.2.reverse))

theorem grammar_revDesc (g : Description) : grammar (revDesc g) = (grammar g).reverse := by
  simp only [grammar, revDesc, ContextFreeGrammar.reverse]
  congr 1
  ext r
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨rule x, ⟨x, hx, rfl⟩, by simp [rule, ContextFreeRule.reverse, List.map_reverse]⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨(x.1, x.2.reverse), ⟨x, hx, rfl⟩, by simp [rule, ContextFreeRule.reverse, List.map_reverse]⟩

/-- BO7: the reversed grammar generates the reversed language. -/
theorem language_revDesc (g : Description) :
    CFG.language (revDesc g) = {w | w.reverse ∈ CFG.language g} := by
  ext w
  simp only [CFG.language, grammar_revDesc, ContextFreeGrammar.language_reverse,
    Set.mem_setOf_eq]
  exact Language.mem_reverse

/-! ## Marked palindromes -/

/-- BO8: `S → c | a S a` for `a < n`. -/
def palDesc (n c : ℕ) : Description :=
  (0, (0, [Sum.inl c]) :: (List.range n).map fun a => (0, [Sum.inl a, Sum.inr 0, Sum.inl a]))

/-- BO9: the palindrome grammar generates `{u c uᴿ : u ∈ {0,…,n-1}*}`. -/
theorem language_palDesc (n c : ℕ) :
    CFG.language (palDesc n c) = {w | ∃ u : List ℕ, (∀ a ∈ u, a < n) ∧ w = u ++ c :: u.reverse} := by
  have hback : ∀ u : List ℕ, (∀ a ∈ u, a < n) →
      Reads (grammar (palDesc n c)) [.nonterminal (0 : ℕ)] (u ++ c :: u.reverse) := by
    intro u
    induction u with
    | nil =>
      intro _
      apply (CFG.expand_iff (palDesc n c) 0 [] _).mpr
      exact ⟨[Sum.inl c], List.mem_cons_self, .letter c .empty⟩
    | cons a u ih =>
      intro hu
      apply (CFG.expand_iff (palDesc n c) 0 [] _).mpr
      refine ⟨[Sum.inl a, Sum.inr 0, Sum.inl a], List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨a, List.mem_range.mpr (hu a List.mem_cons_self), rfl⟩), ?_⟩
      simp only [List.map_cons, List.map_nil, symbol, List.append_nil]
      have : (a :: u) ++ c :: (a :: u).reverse = a :: ((u ++ c :: u.reverse) ++ [a]) := by simp
      rw [this]
      exact .letter a (Reads.append (ih fun b hb => hu b (List.mem_cons_of_mem _ hb))
        (.letter a .empty))
  have hfwd : ∀ N w, w.length ≤ N →
      Reads (grammar (palDesc n c)) [.nonterminal (0 : ℕ)] w →
        ∃ u : List ℕ, (∀ a ∈ u, a < n) ∧ w = u ++ c :: u.reverse := by
    intro N
    induction N with
    | zero =>
      intro w hw h
      obtain ⟨rhs, hrhs, hr⟩ := (CFG.expand_iff (palDesc n c) 0 [] w).mp h
      simp only [palDesc, List.mem_cons, List.mem_map, List.mem_range, Prod.mk.injEq] at hrhs
      rcases hrhs with ⟨-, rfl⟩ | ⟨a, -, -, rfl⟩
      · simp only [List.map_cons, List.map_nil, symbol, List.append_nil] at hr
        obtain ⟨v, rfl, -⟩ := (letter_iff _ _ _).mp hr
        simp at hw
      · simp only [List.map_cons, List.map_nil, symbol, List.append_nil] at hr
        obtain ⟨v, rfl, -⟩ := (letter_iff _ _ _).mp hr
        simp at hw
    | succ N ih =>
      intro w hw h
      obtain ⟨rhs, hrhs, hr⟩ := (CFG.expand_iff (palDesc n c) 0 [] w).mp h
      simp only [palDesc, List.mem_cons, List.mem_map, List.mem_range, Prod.mk.injEq] at hrhs
      rcases hrhs with ⟨-, rfl⟩ | ⟨a, ha, -, rfl⟩
      · simp only [List.map_cons, List.map_nil, symbol, List.append_nil] at hr
        obtain ⟨v, rfl, hv⟩ := (letter_iff _ _ _).mp hr
        rw [empty_iff] at hv
        subst hv
        exact ⟨[], by simp, rfl⟩
      · simp only [List.map_cons, List.map_nil, symbol, List.append_nil] at hr
        obtain ⟨v, rfl, hv⟩ := (letter_iff _ _ _).mp hr
        have hv2 : Reads (grammar (palDesc n c))
            ([.nonterminal (0 : ℕ)] ++ [.terminal a]) v := hv
        obtain ⟨x, y, rfl, hx, hy⟩ := Reads.split hv2
        obtain ⟨z, rfl, hz⟩ := (letter_iff _ _ _).mp hy
        rw [empty_iff] at hz
        subst hz
        obtain ⟨u, hu, rfl⟩ := ih _ (by simp only [List.length_cons, List.length_append] at hw; omega) hx
        refine ⟨a :: u, ?_, by simp⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ha
        · exact hu b hb
  ext w
  rw [CFG.mem_language]
  exact ⟨fun h => hfwd _ w le_rfl h, fun ⟨u, hu, hw⟩ => hw ▸ hback u hu⟩

/-! ## The three languages -/

/-- BO10: `u c v` determines `u` and `v` when `u` avoids `c`. -/
theorem sep_inj {c : ℕ} {u u' v v' : List ℕ} (hu : ∀ a ∈ u, a < c) (hu' : ∀ a ∈ u', a < c)
    (h : u ++ c :: v = u' ++ c :: v') : u = u' ∧ v = v' := by
  induction u generalizing u' with
  | nil =>
    cases u' with
    | nil => simpa using h
    | cons b u' =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      have := hu' b List.mem_cons_self
      omega
  | cons a u ih =>
    cases u' with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      have := hu a List.mem_cons_self
      omega
    | cons b u' =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨rfl, rfl⟩ := ih (fun x hx => hu x (List.mem_cons_of_mem _ hx))
        (fun x hx => hu' x (List.mem_cons_of_mem _ hx)) h
      exact ⟨rfl, rfl⟩

/-- BO10: `A c Bᴿ`. -/
def catRev (A B : Set (List ℕ)) (c : ℕ) : Set (List ℕ) :=
  {w | ∃ u ∈ A, ∃ v ∈ {x : List ℕ | x.reverse ∈ B}, w = u ++ c :: v}

/-- BO10: marked palindromes over `{0,…,c-1}`. -/
def markedPal (c : ℕ) : Set (List ℕ) :=
  {w | ∃ u : List ℕ, (∀ a ∈ u, a < c) ∧ w = u ++ c :: u.reverse}

/-- BO10: the common part `{u c uᴿ : u ∈ A ∩ B}`. -/
def palDiag (A B : Set (List ℕ)) (c : ℕ) : Set (List ℕ) :=
  (fun u => u ++ c :: u.reverse) '' (A ∩ B)

theorem ne_of_inter_finite' {β : Type*} {L L' : Set β} (hL : L.Infinite) (h : (L ∩ L').Finite) :
    L ≠ L' := by
  rintro rfl
  rw [Set.inter_self] at h
  exact hL h

section Facts

variable {A B : Set (List ℕ)} {c : ℕ}

theorem catRev_infinite (hA : A.Infinite) (hB : B.Nonempty) : (catRev A B c).Infinite := by
  obtain ⟨b, hb⟩ := hB
  haveI : Infinite A := hA.to_subtype
  refine Set.infinite_of_injective_forall_mem (f := fun u : A => (u : List ℕ) ++ c :: b.reverse)
    ?_ ?_
  · intro x y hxy
    exact Subtype.ext (List.append_cancel_right hxy)
  · intro x
    exact ⟨x, x.2, b.reverse, by simpa using hb, rfl⟩

theorem markedPal_infinite (hA : A.Infinite) (hAc : ∀ w ∈ A, ∀ a ∈ w, a < c) :
    (markedPal c).Infinite := by
  haveI : Infinite A := hA.to_subtype
  refine Set.infinite_of_injective_forall_mem
    (f := fun u : A => (u : List ℕ) ++ c :: (u : List ℕ).reverse) ?_ ?_
  · intro x y hxy
    exact Subtype.ext (sep_inj (hAc _ x.2) (hAc _ y.2) hxy).1
  · intro x
    exact ⟨x, hAc _ x.2, rfl⟩

theorem palDiag_subset_pairs (A B : Set (List ℕ)) (c : ℕ) :
    palDiag A B c ⊆ (fun p : List ℕ × List ℕ => p.1 ++ c :: p.2.reverse) '' ((A ∩ B) ×ˢ (A ∩ B)) := by
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨(u, u), ⟨hu, hu⟩, rfl⟩

theorem inter_catRev (hAc : ∀ w ∈ A, ∀ a ∈ w, a < c) (hBc : ∀ w ∈ B, ∀ a ∈ w, a < c) :
    catRev A B c ∩ catRev B A c ⊆
      (fun p : List ℕ × List ℕ => p.1 ++ c :: p.2.reverse) '' ((A ∩ B) ×ˢ (A ∩ B)) := by
  rintro _ ⟨⟨u, hu, v, hv, rfl⟩, ⟨u', hu', v', hv', he⟩⟩
  obtain ⟨rfl, rfl⟩ := sep_inj (hAc _ hu) (hBc _ hu') he
  refine ⟨(u, v.reverse), ⟨⟨hu, hu'⟩, ⟨hv', hv⟩⟩, by simp⟩

theorem inter_catRev_pal (hAc : ∀ w ∈ A, ∀ a ∈ w, a < c) :
    catRev A B c ∩ markedPal c ⊆ palDiag A B c := by
  rintro _ ⟨⟨u, hu, v, hv, rfl⟩, ⟨x, hx, he⟩⟩
  obtain ⟨rfl, rfl⟩ := sep_inj (hAc _ hu) hx he
  refine ⟨u, ⟨hu, ?_⟩, rfl⟩
  simpa using hv

theorem mem_all_of_palDiag {w : List ℕ} (hAc : ∀ w ∈ A, ∀ a ∈ w, a < c) (hw : w ∈ palDiag A B c) :
    w ∈ catRev A B c ∧ w ∈ catRev B A c ∧ w ∈ markedPal c := by
  obtain ⟨u, ⟨huA, huB⟩, rfl⟩ := hw
  refine ⟨⟨u, huA, u.reverse, by simpa using huB, rfl⟩, ⟨u, huB, u.reverse, by simpa using huA, rfl⟩,
    ⟨u, hAc _ huA, rfl⟩⟩

theorem palDiag_ncard (hAc : ∀ w ∈ A, ∀ a ∈ w, a < c) : (palDiag A B c).ncard = (A ∩ B).ncard :=
  Set.ncard_image_of_injOn fun _ hx _ hy hxy =>
    (sep_inj (hAc _ hx.1) (hAc _ hy.1) hxy).1

/-- BO11: the one-query lower bound for the three languages. -/
theorem not_feedbackMGeneratable_three (hA : A.Infinite) (hB : B.Infinite)
    (hfin : (A ∩ B).Finite) (hAc : ∀ w ∈ A, ∀ a ∈ w, a < c) (hBc : ∀ w ∈ B, ∀ a ∈ w, a < c) :
    ¬ FeedbackMGeneratable ({catRev A B c, catRev B A c, markedPal c} : Set (Set (List ℕ))) 1
      (A ∩ B).ncard := by
  set M₁ := catRev A B c
  set M₂ := catRev B A c
  set M₃ := markedPal c
  have hQ := (hfin.prod hfin).image (fun p : List ℕ × List ℕ => p.1 ++ c :: p.2.reverse)
  have h12 : (M₁ ∩ M₂).Finite := hQ.subset (inter_catRev hAc hBc)
  have h13 : (M₁ ∩ M₃).Finite :=
    hQ.subset ((inter_catRev_pal hAc).trans (palDiag_subset_pairs A B c))
  have h23 : (M₂ ∩ M₃).Finite :=
    hQ.subset ((inter_catRev_pal hBc).trans (by
      rw [palDiag, Set.inter_comm]
      exact palDiag_subset_pairs A B c))
  have i1 : M₁.Infinite := catRev_infinite hA hB.nonempty
  have i2 : M₂.Infinite := catRev_infinite hB hA.nonempty
  have i3 : M₃.Infinite := markedPal_infinite hA hAc
  have n12 := ne_of_inter_finite' i1 h12
  have n13 := ne_of_inter_finite' i1 h13
  have n23 := ne_of_inter_finite' i2 h23
  set F : Set (Set (List ℕ)) := {M₁, M₂, M₃} with hFdef
  have hF : F.Finite := Set.toFinite _
  have hcard : F.ncard = 3 := by
    rw [hFdef, Set.ncard_insert_of_notMem (by simp [n12, n13]), Set.ncard_pair n23]
  have hci : Support.classIntersection F = palDiag A B c := by
    ext w
    constructor
    · intro hw
      exact inter_catRev_pal hAc ⟨hw M₁ (by simp [F]), hw M₃ (by simp [F])⟩
    · intro hw L hL
      obtain ⟨h1, h2, h3⟩ := mem_all_of_palDiag hAc hw
      simp only [F, Set.mem_insert_iff, Set.mem_singleton_iff] at hL
      rcases hL with rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3
  have hpair : ∀ L ∈ F, ∀ L' ∈ F, L ≠ L' → (L ∩ L').Finite := by
    intro L hL L' hL' hne
    simp only [F, Set.mem_insert_iff, Set.mem_singleton_iff] at hL hL'
    rcases hL with rfl | rfl | rfl <;> rcases hL' with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hne
      | exact h12 | exact h13 | exact h23
      | (rw [Set.inter_comm]; exact h12) | (rw [Set.inter_comm]; exact h13)
      | (rw [Set.inter_comm]; exact h23)
  have hsplit : ∀ x, 2 ≤ {L | L ∈ F ∧ x ∈ L}.ncard ∨ 2 ≤ {L | L ∈ F ∧ x ∉ L}.ncard := by
    intro x
    have := Set.ncard_inter_add_ncard_diff_eq_ncard F {L | x ∈ L} hF
    change ({L | L ∈ F ∧ x ∈ L}.ncard + {L | L ∈ F ∧ x ∉ L}.ncard = _) at this
    omega
  have hinf : ∀ L ∈ F, L.Infinite := by
    intro L hL
    simp only [F, Set.mem_insert_iff, Set.mem_singleton_iff] at hL
    rcases hL with rfl | rfl | rfl <;> assumption
  have hDfin : (Support.classIntersection F).Finite := by
    rw [hci]
    exact (hfin.image _)
  have h := not_feedbackMGeneratable_of_split hF ⟨M₁, by simp [F]⟩ hinf hpair hsplit hDfin
  rwa [hci, palDiag_ncard hAc] at h

end Facts

/-! ## The grammars -/

/-- BO12: the separator, larger than every letter of `g` and `h`. -/
def sepOf (g h : Description) : ℕ := Encodable.encode (g, h) + 1

theorem alphabet_le_encode {g : Description} {a : ℕ} (ha : a ∈ alphabet g) :
    a ≤ Encodable.encode g := by
  simp only [alphabet, List.mem_toFinset, List.mem_flatMap, List.mem_filterMap] at ha
  obtain ⟨r, hr, x, hx, he⟩ := ha
  cases x with
  | inl b =>
    simp only [Sum.elim_inl, Option.some.injEq] at he
    subst he
    have h1 := rule_encode_le hr
    have h2 : Encodable.encode (Sum.inl b : ℕ ⊕ ℕ) ≤ Encodable.encode r.2 := encode_le_of_mem hx
    have h3 : Encodable.encode r.2 ≤ Encodable.encode r := by
      obtain ⟨A, rhs⟩ := r
      rw [Encodable.encode_prod_val]
      exact Nat.right_le_pair _ _
    rw [Encodable.encode_inl, Encodable.encode_nat] at h2
    omega
  | inr B => simp at he

theorem letter_lt_sep_left {g h : Description} {w : List ℕ} (hw : w ∈ CFG.language g) :
    ∀ a ∈ w, a < sepOf g h := by
  intro a ha
  have h1 := alphabet_le_encode (terminals_in_alphabet g hw a ha)
  have h2 : Encodable.encode g ≤ Encodable.encode (g, h) := by
    rw [Encodable.encode_prod_val]
    exact Nat.left_le_pair _ _
  unfold sepOf
  omega

theorem letter_lt_sep_right {g h : Description} {w : List ℕ} (hw : w ∈ CFG.language h) :
    ∀ a ∈ w, a < sepOf g h := by
  intro a ha
  have h1 := alphabet_le_encode (terminals_in_alphabet h hw a ha)
  have h2 : Encodable.encode h ≤ Encodable.encode (g, h) := by
    rw [Encodable.encode_prod_val]
    exact Nat.right_le_pair _ _
  unfold sepOf
  omega

/-- BO12: the three grammars `A c Bᴿ`, `B c Aᴿ` and the marked palindromes. -/
def threeDesc (g h : Description) : List Description :=
  [catDesc g (sepOf g h) (revDesc h), catDesc h (sepOf g h) (revDesc g),
    palDesc (sepOf g h) (sepOf g h)]

theorem threeDesc_languages (g h : Description) :
    {L | ∃ g' ∈ threeDesc g h, L = CFG.language g'} =
      ({catRev (CFG.language g) (CFG.language h) (sepOf g h),
        catRev (CFG.language h) (CFG.language g) (sepOf g h), markedPal (sepOf g h)} :
        Set (Set (List ℕ))) := by
  have e1 : CFG.language (catDesc g (sepOf g h) (revDesc h)) =
      catRev (CFG.language g) (CFG.language h) (sepOf g h) := by
    rw [language_catDesc, language_revDesc]
    rfl
  have e2 : CFG.language (catDesc h (sepOf g h) (revDesc g)) =
      catRev (CFG.language h) (CFG.language g) (sepOf g h) := by
    rw [language_catDesc, language_revDesc]
    rfl
  have e3 : CFG.language (palDesc (sepOf g h) (sepOf g h)) = markedPal (sepOf g h) :=
    language_palDesc _ _
  ext L
  simp only [threeDesc, List.mem_cons, List.not_mem_nil, or_false, Set.mem_setOf_eq,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨g', hg', rfl⟩
    rcases hg' with rfl | rfl | rfl
    · exact Or.inl e1
    · exact Or.inr (Or.inl e2)
    · exact Or.inr (Or.inr e3)
  · rintro (rfl | rfl | rfl)
    · exact ⟨_, Or.inl rfl, e1.symm⟩
    · exact ⟨_, Or.inr (Or.inl rfl), e2.symm⟩
    · exact ⟨_, Or.inr (Or.inr rfl), e3.symm⟩

theorem threeDesc_infinite {g h : Description} (hg : (CFG.language g).Infinite)
    (hh : (CFG.language h).Infinite) : ∀ g' ∈ threeDesc g h, (CFG.language g').Infinite := by
  intro g' hg'
  have hL : CFG.language g' ∈ {L | ∃ g' ∈ threeDesc g h, L = CFG.language g'} := ⟨g', hg', rfl⟩
  rw [threeDesc_languages] at hL
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hL
  rcases hL with e | e | e <;> rw [e]
  · exact catRev_infinite hg hh.nonempty
  · exact catRev_infinite hh hg.nonempty
  · exact markedPal_infinite hg (fun w hw => letter_lt_sep_left hw)

theorem not_feedbackMGeneratable_threeDesc {g h : Description} (hg : (CFG.language g).Infinite)
    (hh : (CFG.language h).Infinite) (hfin : (CFG.language g ∩ CFG.language h).Finite) :
    ¬ FeedbackMGeneratable {L | ∃ g' ∈ threeDesc g h, L = CFG.language g'} 1
      (CFG.language g ∩ CFG.language h).ncard := by
  rw [threeDesc_languages]
  exact not_feedbackMGeneratable_three hg hh hfin (fun w hw => letter_lt_sep_left hw)
    (fun w hw => letter_lt_sep_right hw)

/-! ## Primitive recursiveness -/

theorem sumMap_primrec {φ : ℕ → ℕ} (hφ : Primrec φ) :
    Primrec (Sum.map id φ : ℕ ⊕ ℕ → ℕ ⊕ ℕ) := by
  have : Primrec fun x : ℕ ⊕ ℕ =>
      Sum.casesOn (motive := fun _ => ℕ ⊕ ℕ) x (fun a => Sum.inl a) (fun b => Sum.inr (φ b)) :=
    Primrec.sumCasesOn Primrec.id (Primrec.sumInl.comp Primrec.snd)
      (Primrec.sumInr.comp (hφ.comp Primrec.snd))
  refine this.of_eq fun x => ?_
  cases x <;> rfl

theorem renRhs_primrec {φ : ℕ → ℕ} (hφ : Primrec φ) : Primrec (renRhs φ) :=
  Primrec.list_map Primrec.id ((sumMap_primrec hφ).comp Primrec.snd)

theorem renRule_primrec {φ : ℕ → ℕ} (hφ : Primrec φ) :
    Primrec fun r : ℕ × List (ℕ ⊕ ℕ) => (φ r.1, renRhs φ r.2) :=
  (hφ.comp Primrec.fst).pair ((renRhs_primrec hφ).comp Primrec.snd)

theorem odd_primrec : Primrec fun A : ℕ => 2 * A + 1 :=
  Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)

theorem even_primrec : Primrec fun A : ℕ => 2 * A + 2 :=
  Primrec.succ.comp odd_primrec

/-- BO13: the three constructions are primitive recursive. -/
theorem catDesc_primrec :
    Primrec fun x : Description × ℕ × Description => catDesc x.1 x.2.1 x.2.2 := by
  have hstart : Primrec fun x : Description × ℕ × Description =>
      ((0 : ℕ), [(Sum.inr (2 * x.1.1 + 1) : ℕ ⊕ ℕ), Sum.inl x.2.1, Sum.inr (2 * x.2.2.1 + 2)]) :=
    (Primrec.const 0).pair (Primrec.list_cons.comp
      (Primrec.sumInr.comp (odd_primrec.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.list_cons.comp (Primrec.sumInl.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.list_cons.comp
          (Primrec.sumInr.comp (even_primrec.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
          (Primrec.const []))))
  have h1 : Primrec fun x : Description × ℕ × Description =>
      x.1.2.map fun r => (2 * r.1 + 1, renRhs (fun A => 2 * A + 1) r.2) :=
    Primrec.list_map (Primrec.snd.comp Primrec.fst) ((renRule_primrec odd_primrec).comp Primrec.snd)
  have h2 : Primrec fun x : Description × ℕ × Description =>
      x.2.2.2.map fun r => (2 * r.1 + 2, renRhs (fun A => 2 * A + 2) r.2) :=
    Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
      ((renRule_primrec even_primrec).comp Primrec.snd)
  exact (Primrec.const 0).pair (Primrec.list_cons.comp hstart (Primrec.list_append.comp h1 h2))

theorem revDesc_primrec : Primrec revDesc :=
  Primrec.fst.pair (Primrec.list_map Primrec.snd
    ((Primrec.fst.comp Primrec.snd).pair (Primrec.list_reverse.comp (Primrec.snd.comp Primrec.snd))))

theorem palDesc_primrec : Primrec fun x : ℕ × ℕ => palDesc x.1 x.2 := by
  have hrule : Primrec fun a : ℕ => ((0 : ℕ), [(Sum.inl a : ℕ ⊕ ℕ), Sum.inr 0, Sum.inl a]) :=
    (Primrec.const 0).pair (Primrec.list_cons.comp Primrec.sumInl
      (Primrec.list_cons.comp (Primrec.const _) (Primrec.list_cons.comp Primrec.sumInl
        (Primrec.const []))))
  exact (Primrec.const 0).pair (Primrec.list_cons.comp
    ((Primrec.const 0).pair (Primrec.list_cons.comp (Primrec.sumInl.comp Primrec.snd)
      (Primrec.const [])))
    (Primrec.list_map (Primrec.list_range.comp Primrec.fst) (hrule.comp Primrec.snd)))

theorem threeDesc_primrec : Primrec fun p : Description × Description => threeDesc p.1 p.2 := by
  have hsep : Primrec fun p : Description × Description => sepOf p.1 p.2 :=
    Primrec.succ.comp Primrec.encode
  have d1 : Primrec fun p : Description × Description =>
      catDesc p.1 (sepOf p.1 p.2) (revDesc p.2) :=
    catDesc_primrec.comp (Primrec.fst.pair (hsep.pair (revDesc_primrec.comp Primrec.snd)))
  have d2 : Primrec fun p : Description × Description =>
      catDesc p.2 (sepOf p.1 p.2) (revDesc p.1) :=
    catDesc_primrec.comp (Primrec.snd.pair (hsep.pair (revDesc_primrec.comp Primrec.fst)))
  have d3 : Primrec fun p : Description × Description =>
      palDesc (sepOf p.1 p.2) (sepOf p.1 p.2) :=
    palDesc_primrec.comp (hsep.pair hsep)
  exact Primrec.list_cons.comp d1 (Primrec.list_cons.comp d2
    (Primrec.list_cons.comp d3 (Primrec.const [])))

end GenLimit.SampleComplexityNPF.Proofs
