import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Proofs.Feedback

/-!
# Paper 47 proofs: Theorem 13's four languages

Blueprint ids FL1–FL9 (added in step 3). The word `w₁$w₂$w₃$w₄` determines
its four blocks; every pairwise intersection consists of words whose four
blocks (two of them reversed) lie in `H = A ∩ B`, so it is finite; the four
languages are infinite, hence distinct.
-/

namespace GenLimit.SampleComplexityNPF.Proofs

open GenLimit.Generic GenLimit.SampleComplexityNPF
open scoped Classical

variable {τ : Type*}

/-- FL1: `blocks4` with the separators made explicit. -/
theorem blocks4_eq (w₁ w₂ w₃ w₄ : List τ) :
    blocks4 w₁ w₂ w₃ w₄ =
      w₁.map some ++ none :: (w₂.map some ++ none :: (w₃.map some ++ none :: w₄.map some)) := by
  simp [blocks4]

theorem map_some_append_none_inj {a b : List τ} {r r' : List (Option τ)}
    (h : a.map some ++ none :: r = b.map some ++ none :: r') : a = b ∧ r = r' := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simpa using h
    | cons y b => simp at h
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq, Option.some.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨rfl, rfl⟩ := ih h
      exact ⟨rfl, rfl⟩

/-- FL2: a word `w₁$w₂$w₃$w₄` determines its blocks. -/
theorem blocks4_inj {w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ : List τ}
    (h : blocks4 w₁ w₂ w₃ w₄ = blocks4 v₁ v₂ v₃ v₄) :
    w₁ = v₁ ∧ w₂ = v₂ ∧ w₃ = v₃ ∧ w₄ = v₄ := by
  rw [blocks4_eq, blocks4_eq] at h
  obtain ⟨h1, h⟩ := map_some_append_none_inj h
  obtain ⟨h2, h⟩ := map_some_append_none_inj h
  obtain ⟨h3, h⟩ := map_some_append_none_inj h
  exact ⟨h1, h2, h3, List.map_injective_iff.mpr (Option.some_injective _) h⟩

/-- FL3: words whose blocks `w₁, w₂ᴿ, w₃, w₄ᴿ` all lie in `A ∩ B`. -/
def hBlocks (A B : Set (List τ)) : Set (List (Option τ)) :=
  {u | ∃ w₁ w₂ w₃ w₄, u = blocks4 w₁ w₂ w₃ w₄ ∧ w₁ ∈ A ∩ B ∧ w₂.reverse ∈ A ∩ B ∧
    w₃ ∈ A ∩ B ∧ w₄.reverse ∈ A ∩ B}

theorem hBlocks_finite {A B : Set (List τ)} (hfin : (A ∩ B).Finite) : (hBlocks A B).Finite := by
  refine ((hfin.prod (hfin.prod (hfin.prod hfin))).image
    (fun y : List τ × List τ × List τ × List τ =>
      blocks4 y.1 y.2.1.reverse y.2.2.1 y.2.2.2.reverse)).subset ?_
  rintro _ ⟨w₁, w₂, w₃, w₄, rfl, h1, h2, h3, h4⟩
  exact ⟨(w₁, w₂.reverse, w₃, w₄.reverse), ⟨h1, h2, h3, h4⟩, by simp⟩

/-- FL4: the six pairwise intersections lie in `hBlocks A B`. -/
theorem inter12 (A B : Set (List τ)) :
    fourLanguageOne A B ∩ fourLanguageTwo A B ⊆ hBlocks A B := by
  rintro _ ⟨⟨w₁, w₂, w₃, w₄, rfl, h1, h2, h3⟩, ⟨v₁, v₂, v₃, v₄, he, g1, g2, g3⟩⟩
  obtain ⟨rfl, rfl, rfl, rfl⟩ := blocks4_inj he
  subst h3
  subst g1
  refine ⟨_, _, _, _, rfl, ?_, ?_, ?_, ?_⟩ <;> simp_all

theorem inter13 (A B : Set (List τ)) :
    fourLanguageOne A B ∩ fourLanguageThree ⊆ hBlocks A B := by
  rintro _ ⟨⟨w₁, w₂, w₃, w₄, rfl, h1, h2, h3⟩, ⟨v₁, v₂, v₃, v₄, he, g1, g2⟩⟩
  obtain ⟨rfl, rfl, rfl, rfl⟩ := blocks4_inj he
  subst h3
  subst g2
  have : w₁ = w₄.reverse := g1
  subst this
  refine ⟨_, _, _, _, rfl, ?_, ?_, ?_, ?_⟩ <;> simp_all

theorem inter14 (A B : Set (List τ)) :
    fourLanguageOne A B ∩ fourLanguageFour A B ⊆ hBlocks A B := by
  rintro _ ⟨⟨w₁, w₂, w₃, w₄, rfl, h1, h2, h3⟩, ⟨v₁, v₂, v₃, v₄, he, g1, g2, g3, g4⟩⟩
  obtain ⟨rfl, rfl, rfl, rfl⟩ := blocks4_inj he
  subst h3
  refine ⟨_, _, _, _, rfl, ?_, ?_, ?_, ?_⟩ <;> simp_all

theorem inter23 (A B : Set (List τ)) :
    fourLanguageTwo A B ∩ fourLanguageThree ⊆ hBlocks A B := by
  rintro _ ⟨⟨w₁, w₂, w₃, w₄, rfl, h1, h2, h3⟩, ⟨v₁, v₂, v₃, v₄, he, g1, g2⟩⟩
  obtain ⟨rfl, rfl, rfl, rfl⟩ := blocks4_inj he
  subst h1
  subst g2
  have : w₄ = w₃.reverse := by simpa using (congrArg List.reverse g1).symm
  subst this
  refine ⟨_, _, _, _, rfl, ?_, ?_, ?_, ?_⟩ <;> simp_all

theorem inter24 (A B : Set (List τ)) :
    fourLanguageTwo A B ∩ fourLanguageFour A B ⊆ hBlocks A B := by
  rintro _ ⟨⟨w₁, w₂, w₃, w₄, rfl, h1, h2, h3⟩, ⟨v₁, v₂, v₃, v₄, he, g1, g2, g3, g4⟩⟩
  obtain ⟨rfl, rfl, rfl, rfl⟩ := blocks4_inj he
  subst h1
  refine ⟨_, _, _, _, rfl, ?_, ?_, ?_, ?_⟩ <;> simp_all

theorem inter34 (A B : Set (List τ)) :
    fourLanguageThree ∩ fourLanguageFour A B ⊆ hBlocks A B := by
  rintro _ ⟨⟨w₁, w₂, w₃, w₄, rfl, h1, h2⟩, ⟨v₁, v₂, v₃, v₄, he, g1, g2, g3, g4⟩⟩
  obtain ⟨rfl, rfl, rfl, rfl⟩ := blocks4_inj he
  subst h1
  subst h2
  refine ⟨_, _, _, _, rfl, ?_, ?_, ?_, ?_⟩ <;> simp_all

/-- FL5: each of the four languages is infinite. -/
theorem fourLanguages_infinite {A B : Set (List τ)} (hA : A.Infinite) (hB : B.Infinite) :
    (fourLanguageOne A B).Infinite ∧ (fourLanguageTwo A B).Infinite ∧
      (fourLanguageThree : Set (List (Option τ))).Infinite ∧ (fourLanguageFour A B).Infinite := by
  obtain ⟨a, ha⟩ := hA.nonempty
  obtain ⟨b, hb⟩ := hB.nonempty
  have hinj : ∀ f : List τ → List (Option τ), Function.Injective f →
      ∀ S : Set (List τ), S.Infinite → ∀ L : Set (List (Option τ)), (∀ x ∈ S, f x ∈ L) →
        L.Infinite := by
    intro f hf S hS L hL
    haveI : Infinite S := hS.to_subtype
    exact Set.infinite_of_injective_forall_mem (f := fun x : S => f x)
      (fun x y h => Subtype.ext (hf h)) (fun x => hL x x.2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine hinj (fun x => blocks4 x b.reverse [] []) (fun x y h => (blocks4_inj h).1) A hA _ ?_
    intro x hx
    exact ⟨x, b.reverse, [], [], rfl, hx, by simpa using hb, rfl⟩
  · refine hinj (fun x => blocks4 [] [] x b.reverse) (fun x y h => (blocks4_inj h).2.2.1) A hA _ ?_
    intro x hx
    exact ⟨[], [], x, b.reverse, rfl, rfl, hx, by simpa using hb⟩
  · refine hinj (fun x => blocks4 x [] [] x.reverse) (fun x y h => (blocks4_inj h).1) A hA _ ?_
    intro x _
    exact ⟨x, [], [], x.reverse, rfl, by simp, rfl⟩
  · refine hinj (fun x => blocks4 x a.reverse b a.reverse) (fun x y h => (blocks4_inj h).1)
      B hB _ ?_
    intro x hx
    exact ⟨x, a.reverse, b, a.reverse, rfl, hx, by simpa using ha, hb, by simpa using ha⟩

/-- FL6: distinct members of the four have a finite intersection. -/
theorem fourLanguages_inter_finite {A B : Set (List τ)} (hfin : (A ∩ B).Finite) :
    ∀ L ∈ fourLanguages A B, ∀ L' ∈ fourLanguages A B, L ≠ L' → (L ∩ L').Finite := by
  have hQ := hBlocks_finite hfin
  have h := fun {X Y : Set (List (Option τ))} (hXY : X ∩ Y ⊆ hBlocks A B) =>
    (hQ.subset hXY : (X ∩ Y).Finite)
  have h' := fun {X Y : Set (List (Option τ))} (hXY : X ∩ Y ⊆ hBlocks A B) =>
    (hQ.subset (Set.inter_comm Y X ▸ hXY) : (Y ∩ X).Finite)
  intro L hL L' hL' hne
  simp only [fourLanguages, Set.mem_insert_iff, Set.mem_singleton_iff] at hL hL'
  rcases hL with rfl | rfl | rfl | rfl <;> rcases hL' with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hne
    | exact h (inter12 A B) | exact h' (inter12 A B)
    | exact h (inter13 A B) | exact h' (inter13 A B)
    | exact h (inter14 A B) | exact h' (inter14 A B)
    | exact h (inter23 A B) | exact h' (inter23 A B)
    | exact h (inter24 A B) | exact h' (inter24 A B)
    | exact h (inter34 A B) | exact h' (inter34 A B)

theorem ne_of_inter_finite {L L' : Set (List (Option τ))} (hL : L.Infinite)
    (h : (L ∩ L').Finite) : L ≠ L' := by
  rintro rfl
  rw [Set.inter_self] at h
  exact hL h

/-- FL7: the four languages are pairwise distinct. -/
theorem fourLanguages_ncard {A B : Set (List τ)} (hA : A.Infinite) (hB : B.Infinite)
    (hfin : (A ∩ B).Finite) : (fourLanguages A B).ncard = 4 := by
  obtain ⟨i1, i2, i3, i4⟩ := fourLanguages_infinite hA hB
  have hQ := hBlocks_finite hfin
  have n12 := ne_of_inter_finite i1 (hQ.subset (inter12 A B))
  have n13 := ne_of_inter_finite i1 (hQ.subset (inter13 A B))
  have n14 := ne_of_inter_finite i1 (hQ.subset (inter14 A B))
  have n23 := ne_of_inter_finite i2 (hQ.subset (inter23 A B))
  have n24 := ne_of_inter_finite i2 (hQ.subset (inter24 A B))
  have n34 := ne_of_inter_finite i3 (hQ.subset (inter34 A B))
  unfold fourLanguages
  rw [Set.ncard_insert_of_notMem (by simp [n12, n13, n14]),
    Set.ncard_insert_of_notMem (by simp [n23, n24]), Set.ncard_pair n34]

/-- FL8: the common part of the four is the diagonal `D`. -/
theorem fourLanguages_classIntersection (A B : Set (List τ)) :
    Support.classIntersection (fourLanguages A B) = fourLanguageDiagonal A B := by
  ext u
  constructor
  · intro h
    have h1 : u ∈ fourLanguageOne A B := h _ (by simp [fourLanguages])
    have h3 : u ∈ fourLanguageThree := h _ (by simp [fourLanguages])
    obtain ⟨w₁, w₂, w₃, w₄, rfl, a1, a2, a3⟩ := h1
    obtain ⟨v₁, v₂, v₃, v₄, he, b1, b2⟩ := h3
    obtain ⟨rfl, rfl, rfl, rfl⟩ := blocks4_inj he
    subst a3
    subst b2
    have : w₁ = w₄.reverse := b1
    subst this
    exact ⟨w₄.reverse, ⟨a1, by simpa using a2⟩, by simp⟩
  · rintro ⟨x, ⟨hxA, hxB⟩, rfl⟩ L hL
    simp only [fourLanguages, Set.mem_insert_iff, Set.mem_singleton_iff] at hL
    rcases hL with rfl | rfl | rfl | rfl
    · exact ⟨x, x.reverse, x, x.reverse, rfl, hxA, by simpa using hxB, by simp⟩
    · exact ⟨x, x.reverse, x, x.reverse, rfl, by simp, hxA, by simpa using hxB⟩
    · exact ⟨x, x.reverse, x, x.reverse, rfl, by simp, by simp⟩
    · exact ⟨x, x.reverse, x, x.reverse, rfl, hxB, by simpa using hxA, hxB,
        by simpa using hxA⟩

theorem fourLanguageDiagonal_ncard (A B : Set (List τ)) :
    (fourLanguageDiagonal A B).ncard = (A ∩ B).ncard := by
  have : fourLanguageDiagonal A B = (fun x => blocks4 x x.reverse x x.reverse) '' (A ∩ B) := by
    ext u
    simp only [fourLanguageDiagonal, Set.mem_setOf_eq, Set.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
  rw [this, Set.ncard_image_of_injective _ (fun x y h => (blocks4_inj h).1)]

/-- FL9: Theorem 13's construction facts. -/
theorem fourLanguages_facts' {A B : Set (List τ)} (hA : A.Infinite) (hB : B.Infinite)
    (hfin : (A ∩ B).Finite) :
    (fourLanguages A B).ncard = 4 ∧
      (∀ L ∈ fourLanguages A B, L.Infinite) ∧
      (∀ L ∈ fourLanguages A B, ∀ L' ∈ fourLanguages A B, L ≠ L' → (L ∩ L').Finite) ∧
      Support.classIntersection (fourLanguages A B) = fourLanguageDiagonal A B ∧
      (fourLanguageDiagonal A B).ncard = (A ∩ B).ncard ∧
      ∀ x, 2 ≤ {L | L ∈ fourLanguages A B ∧ x ∈ L}.ncard ∨
        2 ≤ {L | L ∈ fourLanguages A B ∧ x ∉ L}.ncard := by
  obtain ⟨i1, i2, i3, i4⟩ := fourLanguages_infinite hA hB
  have hcard := fourLanguages_ncard hA hB hfin
  refine ⟨hcard, ?_, fourLanguages_inter_finite hfin, fourLanguages_classIntersection A B,
    fourLanguageDiagonal_ncard A B, ?_⟩
  · intro L hL
    simp only [fourLanguages, Set.mem_insert_iff, Set.mem_singleton_iff] at hL
    rcases hL with rfl | rfl | rfl | rfl <;> assumption
  · intro x
    have hF : (fourLanguages A B).Finite := by
      unfold fourLanguages
      exact Set.toFinite _
    have := Set.ncard_inter_add_ncard_diff_eq_ncard (fourLanguages A B) {L | x ∈ L} hF
    change ({L | L ∈ fourLanguages A B ∧ x ∈ L}.ncard +
      {L | L ∈ fourLanguages A B ∧ x ∉ L}.ncard = _) at this
    omega

/-! ## The one-query adversary -/

section Adversary

variable {α : Type*}

/-- FA1: replace every recorded answer by the answer of `L`. -/
noncomputable def relabel (L : Set α) (r : QueryRecord α) : QueryRecord α :=
  ⟨r.round, r.query, NoiseLossFeedback.membershipAnswer L r.query⟩

theorem queryPhase_one_nil (G : FeedbackGenerator α) (L : Set α) (t : ℕ) (xs : Fin t → α) :
    queryPhase G L t xs 1 [] = (queryPhase G ∅ t xs 1 []).map (relabel L) := by
  simp only [queryPhase]
  cases G.query t xs [] <;> simp [relabel]

/-- FA2: with budget one, the run against `L` is the run against `∅` with
the answers of `L`. -/
theorem transcript_one_relabel (G : FeedbackGenerator α) (L : Set α) (s : Generic.Stream α) :
    ∀ t, transcript G 1 L s t = (transcript G 1 ∅ s t).map (relabel L)
  | 0 => by
    simp only [transcript]
    exact queryPhase_one_nil G L 0 _
  | t + 1 => by
    have ih := transcript_one_relabel G L s t
    have hlen := transcript_length_le' G 1 ∅ s t
    simp only [transcript]
    rw [ih]
    rcases h : transcript G 1 ∅ s t with _ | ⟨r, rest⟩
    · simpa using queryPhase_one_nil G L (t + 1) _
    · rw [h] at hlen
      have hrest : rest = [] := by simpa using hlen
      subst hrest
      simp [queryPhase]

/-- FA3: the transcript only grows. -/
theorem transcript_prefix_le (G : FeedbackGenerator α) (f : ℕ) (L : Set α)
    (s : Generic.Stream α) {m k : ℕ} (h : m ≤ k) :
    transcript G f L s m <+: transcript G f L s k := by
  induction k, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ k _ ih => exact ih.trans (transcript_prefix_succ G f L s k)

theorem mem_sample_of_prefix {s : Generic.Stream α} {l : List α}
    (h : ∀ i (hi : i < l.length), s i = l.get ⟨i, hi⟩) :
    ∀ x, x ∈ Generic.sample s l.length ↔ x ∈ l := by
  intro x
  rw [Generic.mem_sample_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [h i hi]
    exact List.get_mem l ⟨i, hi⟩
  · intro hx
    obtain ⟨⟨i, hi⟩, rfl⟩ := List.get_of_mem hx
    exact ⟨i, hi, h i hi⟩

end Adversary

theorem fourLanguageDiagonal_finite {A B : Set (List τ)} (hfin : (A ∩ B).Finite) :
    (fourLanguageDiagonal A B).Finite := by
  refine (hfin.image fun x => blocks4 x x.reverse x x.reverse).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, hx, rfl⟩

/-- FA4: the one-query adversary for any finite collection of infinite
languages with finite pairwise intersections in which every string lies in
at least two members or outside at least two members (Theorem 13's proof).
Present the common part `D` first. If no query has been asked by then, the
common output lies in every member, hence in `D`. Otherwise two members agree
on the single query; present their (finite) intersection, after which both
runs coincide and the output must be new. -/
theorem not_feedbackMGeneratable_of_split {β : Type*} [Countable β] {F : Set (Set β)}
    (hF : F.Finite) (hne : F.Nonempty) (hinf : ∀ L ∈ F, L.Infinite)
    (hpair : ∀ L ∈ F, ∀ L' ∈ F, L ≠ L' → (L ∩ L').Finite)
    (hsplit : ∀ x, 2 ≤ {L | L ∈ F ∧ x ∈ L}.ncard ∨ 2 ≤ {L | L ∈ F ∧ x ∉ L}.ncard)
    (hDfin : (Support.classIntersection F).Finite) :
    ¬ FeedbackMGeneratable F 1 (Support.classIntersection F).ncard := by
  rintro ⟨G, hG⟩
  set D := Support.classIntersection F with hDdef
  have hci : Support.classIntersection F = D := rfl
  set dl := hDfin.toFinset.toList with hdl
  have hdl_mem : ∀ x, x ∈ dl ↔ x ∈ D := fun x => by simp [dl]
  have hdl_nodup : dl.Nodup := Finset.nodup_toList _
  have hdl_len : dl.length = D.ncard := by
    rw [Set.ncard_eq_toFinset_card D hDfin, Finset.length_toList]
  have hDsub : ∀ L ∈ F, D ⊆ L := by
    intro L hL
    rw [← hci]
    exact Support.classIntersection_subset_of_mem hL
  obtain ⟨L₀, h3⟩ := hne
  obtain ⟨s0, -, hs0pre, -⟩ := exists_presents_list dl
    (fun x hx => hDsub L₀ h3 ((hdl_mem x).mp hx)) (hinf L₀ h3).nonempty
  set m := dl.length with hm
  have hs0 : ∀ i (hi : i < m), s0 i = dl.get ⟨i, hi⟩ := fun i hi => congrFun hs0pre ⟨i, hi⟩
  set T0 := transcript G 1 ∅ s0 m with hT0
  -- a presentation of `L` starting with `el ⊇ dl`
  have hstream : ∀ L ∈ F, ∀ rest : List (β),
      (∀ x ∈ rest, x ∈ L) → ∃ s : Generic.Stream (β), Generic.Presents s L ∧
        (∀ i (hi : i < (dl ++ rest).length), s i = (dl ++ rest).get ⟨i, hi⟩) ∧
        (∀ i, i < m → s i = s0 i) ∧ (Generic.sample s m).card = D.ncard ∧
        transcript G 1 ∅ s m = T0 := by
    intro L hL rest hrest
    have hel : ∀ x ∈ dl ++ rest, x ∈ L := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hDsub L hL ((hdl_mem x).mp hx)
      · exact hrest x hx
    obtain ⟨s, hs, hspre, -⟩ := exists_presents_list (dl ++ rest) hel (hinf L hL).nonempty
    have hget : ∀ i (hi : i < (dl ++ rest).length), s i = (dl ++ rest).get ⟨i, hi⟩ :=
      fun i hi => congrFun hspre ⟨i, hi⟩
    have hagree : ∀ i, i < m → s i = s0 i := by
      intro i hi
      rw [hget i (by simp; omega), hs0 i hi]
      simp only [List.get_eq_getElem]
      exact List.getElem_append_left hi
    refine ⟨s, hs, hget, hagree, ?_, ?_⟩
    · have : Generic.sample s m = dl.toFinset := by
        ext x
        rw [List.mem_toFinset]
        exact mem_sample_of_prefix (s := s) (l := dl) (fun i hi => by rw [hagree i hi, hs0 i hi]) x
      rw [this, List.toFinset_card_of_nodup hdl_nodup]
      exact hdl_len
    · exact transcript_congr G 1 m hagree (fun _ _ => Iff.rfl)
  rcases hT0c : T0 with _ | ⟨r, rest0⟩
  · -- no query by time `m`
    have hout : ∀ L ∈ F, ∃ s : Generic.Stream (β),
        Generic.Presents s L ∧ (Generic.sample s m).card = D.ncard ∧
          (∀ x, x ∈ Generic.sample s m ↔ x ∈ D) ∧
          feedbackOutput G 1 L s m = G.output m dl.get [] := by
      intro L hL
      obtain ⟨s, hs, hget, hagree, hcard, htr⟩ := hstream L hL [] (by simp)
      refine ⟨s, hs, hcard, ?_, ?_⟩
      · intro x
        rw [Generic.mem_sample_iff, ← hdl_mem]
        constructor
        · rintro ⟨i, hi, rfl⟩
          rw [hagree i hi, hs0 i hi]
          exact List.get_mem dl _
        · intro hx
          obtain ⟨⟨i, hi⟩, rfl⟩ := List.get_of_mem hx
          exact ⟨i, hi, by rw [hagree i hi, hs0 i hi]⟩
      · simp only [feedbackOutput]
        rw [transcript_one_relabel, htr, hT0c, List.map_nil]
        congr 1
        funext i
        rw [hagree i i.isLt, hs0 i i.isLt]
    have hin : G.output m dl.get [] ∈ D := by
      rw [← hci]
      intro L hL
      obtain ⟨s, hs, hcard, -, ho⟩ := hout L hL
      have := (hG L hL s hs m hcard m le_rfl).1
      rwa [ho] at this
    obtain ⟨s, hs, hcard, hsam, ho⟩ := hout L₀ h3
    have := (hG L₀ h3 s hs m hcard m le_rfl).2
    rw [ho, hsam] at this
    exact this hin
  · -- one query `q`, and two languages agreeing on it
    have hT0len : rest0 = [] := by
      have := transcript_length_le' G 1 ∅ s0 m
      rw [← hT0, hT0c] at this
      simpa using this
    subst hT0len
    set q := r.query with hq
    have hpairq : ∃ L ∈ F, ∃ L' ∈ F, L ≠ L' ∧
        (q ∈ L ↔ q ∈ L') := by
      have hf1 : {L | L ∈ F ∧ q ∈ L}.Finite := hF.subset fun _ h => h.1
      have hf2 : {L | L ∈ F ∧ q ∉ L}.Finite := hF.subset fun _ h => h.1
      rcases hsplit q with h | h
      · obtain ⟨L, L', ⟨hL, hqL⟩, ⟨hL', hqL'⟩, hne⟩ :=
          (Set.one_lt_ncard_iff hf1).mp (by omega)
        exact ⟨L, hL, L', hL', hne, iff_of_true hqL hqL'⟩
      · obtain ⟨L, L', ⟨hL, hqL⟩, ⟨hL', hqL'⟩, hne⟩ :=
          (Set.one_lt_ncard_iff hf2).mp (by omega)
        exact ⟨L, hL, L', hL', hne, iff_of_false hqL hqL'⟩
    obtain ⟨L, hL, L', hL', hne, hqq⟩ := hpairq
    have hIfin : (L ∩ L').Finite := hpair L hL L' hL' hne
    set rest := (hIfin.toFinset \ hDfin.toFinset).toList with hrest
    have hrestmem : ∀ x ∈ rest, x ∈ L ∩ L' := by
      intro x hx
      simp only [rest, Finset.mem_toList, Finset.mem_sdiff, Set.Finite.mem_toFinset] at hx
      exact hx.1
    have hel : ∀ x, x ∈ dl ++ rest ↔ x ∈ L ∩ L' := by
      intro x
      rw [List.mem_append, hdl_mem]
      constructor
      · rintro (hx | hx)
        · exact ⟨hDsub L hL hx, hDsub L' hL' hx⟩
        · exact hrestmem x hx
      · intro hx
        by_cases hxD : x ∈ D
        · exact Or.inl hxD
        · right
          simp [rest, hx, hxD]
    obtain ⟨s, hs, hget, -, hcard, htr⟩ := hstream L hL rest fun x hx => (hrestmem x hx).1
    obtain ⟨s', hs', hget', -, -, -⟩ := hstream L' hL' rest fun x hx => (hrestmem x hx).2
    set k := (dl ++ rest).length with hk
    have hmk : m ≤ k := by simp [k, m]
    have hss : ∀ i, i < k → s' i = s i := fun i hi => by rw [hget i hi, hget' i hi]
    have htrk : transcript G 1 ∅ s k = [r] := by
      have hp := transcript_prefix_le G 1 ∅ s hmk
      rw [htr, hT0c] at hp
      have hl := transcript_length_le' G 1 ∅ s k
      exact (hp.eq_of_length (le_antisymm hp.length_le (by simpa using hl))).symm
    have htrk' : transcript G 1 ∅ s' k = [r] := by
      rw [transcript_congr G 1 k hss (fun _ _ => Iff.rfl), htrk]
    have hsame : transcript G 1 L' s' k = transcript G 1 L s k := by
      rw [transcript_one_relabel G L' s' k, transcript_one_relabel G L s k, htrk, htrk']
      simp only [List.map_cons, List.map_nil, relabel, ← hq,
        NoiseLossFeedback.membershipAnswer, hqq]
    have hoeq : feedbackOutput G 1 L' s' k = feedbackOutput G 1 L s k := by
      simp only [feedbackOutput]
      rw [hsame]
      congr 1
      funext i
      exact hss i i.isLt
    have h1 := hG L hL s hs m hcard k hmk
    have h2 := (hG L' hL' s' hs' m (by
      have : Generic.sample s' m = Generic.sample s m := by
        ext x
        simp only [Generic.mem_sample_iff]
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact ⟨i, hi, (hss i (by omega)).symm⟩
        · rintro ⟨i, hi, rfl⟩
          exact ⟨i, hi, hss i (by omega)⟩
      rw [this, hcard]) k hmk).1
    rw [hoeq] at h2
    apply h1.2
    rw [hk, mem_sample_of_prefix hget, hel]
    exact ⟨h1.1, h2⟩

/-- FA5: Theorem 13's adversary for the four languages. -/
theorem not_feedbackMGeneratable_four [Countable τ] {A B : Set (List τ)} (hA : A.Infinite)
    (hB : B.Infinite) (hfin : (A ∩ B).Finite) :
    ¬ FeedbackMGeneratable (fourLanguages A B) 1 (A ∩ B).ncard := by
  obtain ⟨-, hinf, hpair, hci, hDcard, hsplit⟩ := fourLanguages_facts' hA hB hfin
  have hF : (fourLanguages A B).Finite := by
    unfold fourLanguages
    exact Set.toFinite _
  have h := not_feedbackMGeneratable_of_split hF ⟨_, Set.mem_insert _ _⟩ hinf hpair hsplit
    (hci ▸ fourLanguageDiagonal_finite hfin)
  rwa [hci, hDcard] at h

end GenLimit.SampleComplexityNPF.Proofs
