import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Proofs.Prompts

/-!
# Paper 47 proofs: the prefixing grammar of Corollary 9

Blueprint ids PG1–PG8 (added in step 3). From a P16 grammar description `g`
and a prompt `p`, `prefixDescription p g` adds a fresh start variable `S'`
with the single rule `S' → p S`. Its language is `p · L(g)`, and the map is
primitive recursive. The fresh name is `encode g + 1`, larger than every
name occurring in `g`.
-/

namespace GenLimit.SampleComplexityNPF.Proofs

open GenLimit.ComplexityBarriers GenLimit.ComplexityBarriers.CFG
open scoped Classical

/-- PG1: a nonterminal name not used by `g`. -/
def freshName (g : CFG.Description) : ℕ := Encodable.encode g + 1

/-- PG1: the prefixing grammar `S' → p S`, with `S'` fresh. -/
def prefixDescription (p : List ℕ) (g : CFG.Description) : CFG.Description :=
  (freshName g, (freshName g, p.map Sum.inl ++ [Sum.inr g.1]) :: g.2)

theorem encode_le_of_mem {β : Type*} [Encodable β] {x : β} {l : List β} (h : x ∈ l) :
    Encodable.encode x ≤ Encodable.encode l := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rw [Encodable.encode_list_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact (Nat.left_le_pair _ _).trans (Nat.le_succ _)
    · exact (ih h).trans ((Nat.right_le_pair _ _).trans (Nat.le_succ _))

/-- PG2: the start variable of `g` is not the fresh name. -/
theorem start_lt_fresh (g : CFG.Description) : g.1 < freshName g := by
  obtain ⟨S, rs⟩ := g
  have : S ≤ Encodable.encode (S, rs) := by
    rw [Encodable.encode_prod_val, Encodable.encode_nat]
    exact Nat.left_le_pair _ _
  unfold freshName
  simp only
  omega

theorem rule_encode_le {g : CFG.Description} {r : ℕ × List (ℕ ⊕ ℕ)} (hr : r ∈ g.2) :
    Encodable.encode r ≤ Encodable.encode g := by
  obtain ⟨S, rs⟩ := g
  rw [Encodable.encode_prod_val]
  exact (encode_le_of_mem hr).trans (Nat.right_le_pair _ _)

/-- PG3: no rule of `g` has the fresh name on its left. -/
theorem lhs_lt_fresh {g : CFG.Description} {r : ℕ × List (ℕ ⊕ ℕ)} (hr : r ∈ g.2) :
    r.1 < freshName g := by
  have h1 := rule_encode_le hr
  obtain ⟨A, rhs⟩ := r
  have : A ≤ Encodable.encode (A, rhs) := by
    rw [Encodable.encode_prod_val, Encodable.encode_nat]
    exact Nat.left_le_pair _ _
  unfold freshName
  simp only
  omega

/-- PG3: no rule of `g` has the fresh name on its right. -/
theorem rhs_lt_fresh {g : CFG.Description} {r : ℕ × List (ℕ ⊕ ℕ)} (hr : r ∈ g.2) {A : ℕ}
    (hA : (Sum.inr A : ℕ ⊕ ℕ) ∈ r.2) : A < freshName g := by
  have h1 := rule_encode_le hr
  obtain ⟨B, rhs⟩ := r
  have h2 : Encodable.encode (Sum.inr A : ℕ ⊕ ℕ) ≤ Encodable.encode rhs := encode_le_of_mem hA
  have h3 : Encodable.encode rhs ≤ Encodable.encode (B, rhs) := by
    rw [Encodable.encode_prod_val]
    exact Nat.right_le_pair _ _
  rw [Encodable.encode_inr, Encodable.encode_nat] at h2
  unfold freshName
  omega

/-- PG4: derivations of `g` are derivations of any grammar with more rules. -/
theorem reads_mono {g g' : CFG.Description} (hsub : ∀ r ∈ g.2, r ∈ g'.2)
    {s : List (Symbol ℕ (grammar g).NT)} {w : List ℕ} (h : Reads (grammar g) s w) :
    Reads (grammar g') s w := by
  induction h with
  | empty => exact .empty
  | letter a _ ih => exact .letter a ih
  | @expand r s w hr _ ih =>
    change (r : ContextFreeRule ℕ ℕ) ∈ (g.2.map rule).toFinset at hr
    simp only [List.mem_toFinset, List.mem_map] at hr
    obtain ⟨x, hx, rfl⟩ := hr
    apply Reads.expand (g := grammar g') (r := rule x)
    · change rule x ∈ (g'.2.map rule).toFinset
      exact List.mem_toFinset.mpr (List.mem_map_of_mem (hsub x hx))
    · exact ih

/-- PG5: a derivation of the prefixing grammar from a string without the
fresh variable is a derivation of `g`. -/
theorem reads_restrict {p : List ℕ} {g : CFG.Description}
    {s : List (Symbol ℕ (grammar (prefixDescription p g)).NT)}
    {w : List ℕ} (h : Reads (grammar (prefixDescription p g)) s w) :
    (∀ A : ℕ, Symbol.nonterminal A ∈ s → A < freshName g) → Reads (grammar g) s w := by
  induction h with
  | empty => intro _; exact .empty
  | letter a _ ih =>
    intro hs
    exact .letter a (ih fun A hA => hs A (List.mem_cons_of_mem _ hA))
  | @expand r s w hr _ ih =>
    intro hs
    change (r : ContextFreeRule ℕ ℕ) ∈ ((prefixDescription p g).2.map rule).toFinset at hr
    simp only [List.mem_toFinset, List.mem_map] at hr
    obtain ⟨x, hx, rfl⟩ := hr
    have hin : x.1 < freshName g := hs _ List.mem_cons_self
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact absurd hin (lt_irrefl _)
    · apply Reads.expand (g := grammar g) (r := rule x)
      · change rule x ∈ (g.2.map rule).toFinset
        exact List.mem_toFinset.mpr (List.mem_map_of_mem hx')
      · apply ih
        intro A hA
        rcases List.mem_append.mp hA with h1 | h2
        · obtain ⟨y, hy, he⟩ := List.mem_map.mp h1
          cases y with
          | inl b => simp [symbol] at he
          | inr B =>
            simp only [symbol, Symbol.nonterminal.injEq] at he
            subst he
            exact rhs_lt_fresh hx' hy
        · exact hs A (List.mem_cons_of_mem _ h2)

/-- PG6: reading a block of terminals. -/
theorem reads_terminals_append {G : ContextFreeGrammar ℕ} (p : List ℕ)
    (s : List (Symbol ℕ G.NT)) (w : List ℕ) :
    Reads G (p.map Symbol.terminal ++ s) w ↔ ∃ v, w = p ++ v ∧ Reads G s v := by
  induction p generalizing w with
  | nil => simp
  | cons a p ih =>
    rw [List.map_cons, List.cons_append, letter_iff]
    constructor
    · rintro ⟨v, rfl, hv⟩
      obtain ⟨u, rfl, hu⟩ := (ih v).mp hv
      exact ⟨u, by simp, hu⟩
    · rintro ⟨v, rfl, hv⟩
      exact ⟨p ++ v, by simp, (ih _).mpr ⟨v, rfl, hv⟩⟩

theorem map_symbol_inl (p : List ℕ) :
    (p.map Sum.inl).map symbol = p.map (Symbol.terminal (N := ℕ)) := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [symbol, ih]

/-- PG7: the prefixing grammar generates `p · L(g)`. -/
theorem language_prefixDescription (p : List ℕ) (g : CFG.Description) :
    CFG.language (prefixDescription p g) = (p ++ ·) '' CFG.language g := by
  ext w
  rw [CFG.mem_language]
  change Reads (grammar (prefixDescription p g)) [.nonterminal (freshName g)] w ↔ _
  rw [CFG.expand_iff]
  simp only [Set.mem_image, CFG.mem_language]
  constructor
  · rintro ⟨rhs, hmem, hr⟩
    rcases List.mem_cons.mp hmem with he | hmem'
    · have hrhs : rhs = p.map Sum.inl ++ [Sum.inr g.1] := (Prod.ext_iff.mp he).2
      subst hrhs
      rw [List.map_append, map_symbol_inl, List.append_nil] at hr
      obtain ⟨v, rfl, hv⟩ := (reads_terminals_append p _ w).mp hr
      refine ⟨v, reads_restrict hv ?_, rfl⟩
      intro A hA
      simp only [List.mem_singleton, Symbol.nonterminal.injEq] at hA
      subst hA
      exact start_lt_fresh g
    · exact absurd (lhs_lt_fresh hmem') (lt_irrefl _)
  · rintro ⟨v, hv, rfl⟩
    refine ⟨p.map Sum.inl ++ [Sum.inr g.1], List.mem_cons_self, ?_⟩
    rw [List.map_append, map_symbol_inl, List.append_nil]
    refine (reads_terminals_append p _ _).mpr ⟨v, rfl, ?_⟩
    exact reads_mono (fun r hr => List.mem_cons_of_mem _ hr) hv

/-- PG8: the prefixing map is primitive recursive. -/
theorem prefixDescription_primrec (p : List ℕ) : Primrec (prefixDescription p) := by
  have hfresh : Primrec freshName := Primrec.succ.comp Primrec.encode
  have hrhs : Primrec fun g : CFG.Description => p.map Sum.inl ++ [(Sum.inr g.1 : ℕ ⊕ ℕ)] :=
    Primrec.list_append.comp (Primrec.const _)
      (Primrec.list_cons.comp (Primrec.sumInr.comp Primrec.fst) (Primrec.const []))
  exact hfresh.pair (Primrec.list_cons.comp (hfresh.pair hrhs) Primrec.snd)

end GenLimit.SampleComplexityNPF.Proofs
