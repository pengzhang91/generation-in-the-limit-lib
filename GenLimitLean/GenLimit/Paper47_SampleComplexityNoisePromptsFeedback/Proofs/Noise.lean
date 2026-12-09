import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Proofs.Common

/-!
# Paper 47 proofs: noise (Section 6, Appendix D)

Blueprint ids N1–N6.
-/

namespace GenLimit.SampleComplexityNPF.Proofs

open GenLimit.Generic GenLimit.ComplexityBarriers GenLimit.SampleComplexityNPF
open scoped Classical

variable {α : Type*}

/-- N1: a presentation with at most `k` noisy positions shows at most `k`
distinct strings outside the target. -/
theorem card_filter_not_mem_le {stream : Generic.Stream α} {L : Set α} {k : ℕ}
    (h : Generic.OccurrenceContaminatedPresentationAtMost stream L k) (t : ℕ) :
    ((Generic.sample stream t).filter (· ∉ L)).card ≤ k := by
  obtain ⟨hfin, hcard, -⟩ := h
  have key : ∀ x ∈ (Generic.sample stream t).filter (· ∉ L),
      ∃ i, i ∈ Generic.ViolationIndices stream (fun x => x ∈ L) ∧ stream i = x := by
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨i, -, rfl⟩ := Generic.mem_sample_iff.mp hx.1
    exact ⟨i, hx.2, rfl⟩
  choose! idx hidx using key
  calc ((Generic.sample stream t).filter (· ∉ L)).card ≤ hfin.toFinset.card := by
        apply Finset.card_le_card_of_injOn idx
        · intro x hx
          simpa using (hidx x hx).1
        · intro x hx y hy hxy
          rw [← (hidx x hx).2, ← (hidx y hy).2, hxy]
    _ = (Generic.ViolationIndices stream (fun x => x ∈ L)).ncard :=
        (Set.ncard_eq_toFinset_card _ hfin).symm
    _ ≤ k := hcard

/-- N2: the target stays in the noisy consistent family. -/
theorem mem_noisyVersionSpace_of_presentation {C : Generic.LanguageClass α} {K : Set α} (hK : K ∈ C)
    {stream : Generic.Stream α} {k : ℕ} (h : Generic.OccurrenceContaminatedPresentationAtMost stream K k)
    (t : ℕ) : K ∈ NoisyExamples.noisyVersionSpace C (Generic.sample stream t) k := by
  refine ⟨hK, ?_⟩
  have h1 := card_filter_not_mem_le h t
  have h2 := Finset.filter_card_add_filter_neg_card_eq_card
    (s := Generic.sample stream t) (fun x => x ∈ K)
  simp only [NoisyExamples.positivePart]
  omega

/-- N3: more data can only shrink the noisy consistent family. -/
theorem noisyVersionSpace_anti {C : Generic.LanguageClass α} {S S' : Finset α} (hS : S ⊆ S')
    (k : ℕ) :
    NoisyExamples.noisyVersionSpace C S' k ⊆ NoisyExamples.noisyVersionSpace C S k := by
  rintro L ⟨hL, hcard⟩
  refine ⟨hL, ?_⟩
  simp only [NoisyExamples.positivePart] at hcard ⊢
  have a1 := Finset.filter_card_add_filter_neg_card_eq_card (s := S) (fun x => x ∈ L)
  have a2 := Finset.filter_card_add_filter_neg_card_eq_card (s := S') (fun x => x ∈ L)
  have a3 : (S.filter (fun x => ¬ x ∈ L)).card ≤ (S'.filter (fun x => ¬ x ∈ L)).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ hS)
  omega

/-- N3': hence the noisy closure can only grow. -/
theorem noisyCommonCore_mono {C : Generic.LanguageClass α} {S S' : Finset α} (hS : S ⊆ S')
    (k : ℕ) :
    NoisyExamples.noisyCommonCore C S k ⊆ NoisyExamples.noisyCommonCore C S' k := by
  intro x hx L hL
  exact hx L (noisyVersionSpace_anti hS k hL)

/-- N4: at most `k|F|` observed strings fall outside the noisy closure. -/
theorem card_le_card_filter_noisyCommonCore (F : Finset (Set α)) (S : Finset α) (k : ℕ) :
    S.card ≤
      (S.filter (· ∈ NoisyExamples.noisyCommonCore (F : Set (Set α)) S k)).card +
        k * F.card := by
  set V := NoisyExamples.noisyVersionSpace (F : Set (Set α)) S k with hVdef
  set core := NoisyExamples.noisyCommonCore (F : Set (Set α)) S k with hcore
  have hsub : S.filter (· ∉ core) ⊆ (F.filter (· ∈ V)).biUnion (fun L => S.filter (· ∉ L)) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hxS, hxc⟩ := hx
    have : ∃ L, L ∈ V ∧ x ∉ L := by
      by_contra hcon
      push_neg at hcon
      exact hxc (fun L hL => hcon L hL)
    obtain ⟨L, hLV, hxL⟩ := this
    rw [Finset.mem_biUnion]
    exact ⟨L, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hLV.1, hLV⟩,
      Finset.mem_filter.mpr ⟨hxS, hxL⟩⟩
  have hpiece : ∀ L ∈ F.filter (· ∈ V), (S.filter (· ∉ L)).card ≤ k := by
    intro L hL
    have hLV := (Finset.mem_filter.mp hL).2
    have h2 := hLV.2
    simp only [NoisyExamples.positivePart] at h2
    have a1 := Finset.filter_card_add_filter_neg_card_eq_card (s := S) (fun x => x ∈ L)
    omega
  have hb := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hs := Finset.sum_le_sum hpiece
  have hF : (F.filter (· ∈ V)).card ≤ F.card := Finset.card_filter_le _ _
  have a2 := Finset.filter_card_add_filter_neg_card_eq_card (s := S) (fun x => x ∈ core)
  simp only [Finset.sum_const, smul_eq_mul] at hs
  have hk : (F.filter (· ∈ V)).card * k ≤ k * F.card := by
    rw [mul_comm]; exact Nat.mul_le_mul_left k hF
  omega

/-- N5: if every large enough sample with a nonempty noisy family has an
infinite noisy closure, outputting a fresh closure element works. -/
theorem noisyMGeneratable_of_core_infinite [Nonempty α] (C : Generic.LanguageClass α) (k m : ℕ)
    (h : ∀ S : Finset α, m ≤ S.card → (NoisyExamples.noisyVersionSpace C S k).Nonempty →
      (NoisyExamples.noisyCommonCore C S k).Infinite) :
    NoisyMGeneratable C k m := by
  let pick : Finset α → α := fun T =>
    if hx : (NoisyExamples.noisyCommonCore C T k \ (T : Set α)).Nonempty then hx.some
    else Classical.arbitrary α
  refine ⟨fun t xs => pick (Generic.sequenceSample xs), fun L hL stream hs t ht s hts => ?_⟩
  have hLV := mem_noisyVersionSpace_of_presentation hL hs s
  have hcard : m ≤ (Generic.sample stream s).card :=
    ht ▸ Finset.card_le_card (Generic.sample_mono hts)
  have hinf := h _ hcard ⟨L, hLV⟩
  have hne : (NoisyExamples.noisyCommonCore C (Generic.sample stream s) k \
      (Generic.sample stream s : Set α)).Nonempty :=
    (hinf.diff (Generic.sample stream s).finite_toSet).nonempty
  have hout : Generic.output (fun t xs => pick (Generic.sequenceSample xs)) stream s =
      hne.some := by
    change pick (Generic.sequenceSample fun i : Fin s => stream i) = _
    rw [Generic.sequenceSample_prefix]
    simp only [pick, dif_pos hne]
  unfold Generic.CorrectAt
  rw [hout]
  exact ⟨hne.some_mem.1 L hLV, hne.some_mem.2⟩

/-- A finite list followed by a stream. -/
def listThen (l : List α) (e : Generic.Stream α) : Generic.Stream α :=
  fun n => if h : n < l.length then l[n] else e (n - l.length)

theorem listThen_lt {l : List α} {e : Generic.Stream α} {n : ℕ} (h : n < l.length) :
    listThen l e n = l[n] := by
  simp [listThen, h]

theorem listThen_prefix (l : List α) (e : Generic.Stream α) :
    (fun i : Fin l.length => listThen l e i) = l.get := by
  funext i
  simp only [List.get_eq_getElem]
  exact listThen_lt i.isLt

theorem sample_listThen_of_prefix {l l' : List α} (e : Generic.Stream α) (h : l <+: l') :
    Generic.sample (listThen l' e) l.length = l.toFinset := by
  obtain ⟨u, rfl⟩ := h
  ext x
  simp only [Generic.mem_sample_iff, List.mem_toFinset]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rw [listThen_lt (by simp; omega), List.getElem_append_left hs]
    exact List.getElem_mem hs
  · intro hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    refine ⟨i, hi, ?_⟩
    rw [listThen_lt (by simp; omega), List.getElem_append_left hi]

theorem occ_listThen {l : List α} (hl : l.Nodup) {K : Set α} {e : Generic.Stream α}
    (he : Generic.Presents e K) {k : ℕ} (hk : (l.toFinset.filter (· ∉ K)).card ≤ k) :
    Generic.OccurrenceContaminatedPresentationAtMost (listThen l e) K k := by
  have hsub : Generic.ViolationIndices (listThen l e) (fun x => x ∈ K) ⊆
      ↑((Finset.range l.length).filter fun n => listThen l e n ∉ K) := by
    intro n hn
    simp only [Generic.ViolationIndices, Set.mem_setOf_eq] at hn
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
    refine ⟨?_, hn⟩
    by_contra hlt
    apply hn
    have : listThen l e n = e (n - l.length) := by simp [listThen, hlt]
    rw [this, ← he]
    exact ⟨_, rfl⟩
  have hfin := (Finset.finite_toSet _).subset hsub
  refine ⟨hfin, ?_, ?_⟩
  · calc (Generic.ViolationIndices (listThen l e) (fun x => x ∈ K)).ncard
        ≤ (↑((Finset.range l.length).filter fun n => listThen l e n ∉ K) : Set ℕ).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = ((Finset.range l.length).filter fun n => listThen l e n ∉ K).card :=
          Set.ncard_coe_finset _
      _ ≤ (l.toFinset.filter (· ∉ K)).card := by
          apply Finset.card_le_card_of_injOn (listThen l e)
          · intro n hn
            simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hn
            simp only [Finset.coe_filter, List.mem_toFinset, Set.mem_setOf_eq]
            refine ⟨?_, hn.2⟩
            rw [listThen_lt hn.1]
            exact List.getElem_mem hn.1
          · intro n hn n' hn' hnn
            simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hn hn'
            rw [listThen_lt hn.1, listThen_lt hn'.1] at hnn
            exact (hl.getElem_inj_iff).mp hnn
      _ ≤ k := hk
  · intro x hx
    rw [← he] at hx
    obtain ⟨n, rfl⟩ := hx
    refine ⟨l.length + n, ?_⟩
    simp [listThen]

/-- N6: the noisy adversary. A sample with a nonempty noisy family and a
finite noisy closure defeats every generator at its own size. -/
theorem not_noisyMGeneratable_of_witness [Countable α] {C : Generic.LanguageClass α} (hC : Generic.UUS C)
    (k : ℕ) (S : Finset α) (hV : (NoisyExamples.noisyVersionSpace C S k).Nonempty)
    (hfin : (NoisyExamples.noisyCommonCore C S k).Finite) :
    ¬ NoisyMGeneratable C k S.card := by
  rintro ⟨G, hG⟩
  set V := NoisyExamples.noisyVersionSpace C S k with hVdef
  set core := NoisyExamples.noisyCommonCore C S k with hcoredef
  let step : List α → List α := fun l => l ++ [G l.length l.get]
  let P : ℕ → List α := fun j => step^[j] S.toList
  have hP : ∀ j, P (j + 1) = step (P j) := fun j => Function.iterate_succ_apply' _ _ _
  -- the output after a prefix with the right shape is a new core element
  have hout : ∀ l : List α, l.Nodup → S.toList <+: l → (∀ x ∈ l, x ∈ S ∨ x ∈ core) →
      G l.length l.get ∈ core ∧ G l.length l.get ∉ l := by
    intro l hnd hpre hmem
    have hK : ∀ K ∈ V, G l.length l.get ∈ K ∧ G l.length l.get ∉ l := by
      intro K hKV
      have hKinf : K.Infinite := hC K hKV.1
      have he := Support.exactPresentation_presents K hKinf.nonempty
      set e := Support.exactPresentation K hKinf.nonempty
      have hk : (l.toFinset.filter (· ∉ K)).card ≤ k := by
        have hsubS : l.toFinset.filter (· ∉ K) ⊆ S.filter (· ∉ K) := by
          intro x hx
          rw [Finset.mem_filter, List.mem_toFinset] at hx
          rw [Finset.mem_filter]
          rcases hmem x hx.1 with h | h
          · exact ⟨h, hx.2⟩
          · exact absurd (h K hKV) hx.2
        have h2 := hKV.2
        simp only [NoisyExamples.positivePart] at h2
        have a1 := Finset.filter_card_add_filter_neg_card_eq_card (s := S) (fun x => x ∈ K)
        have a3 := Finset.card_le_card hsubS
        omega
      have hocc := occ_listThen hnd he hk
      have hsS : Generic.sample (listThen l e) S.toList.length = S := by
        rw [sample_listThen_of_prefix e hpre, Finset.toList_toFinset]
      have hlen : S.toList.length ≤ l.length := hpre.length_le
      have hc := hG K hKV.1 (listThen l e) hocc S.toList.length
        (by rw [hsS]) l.length hlen
      unfold Generic.CorrectAt Generic.output at hc
      rw [listThen_prefix, sample_listThen_of_prefix e (List.prefix_refl l)] at hc
      exact ⟨hc.1, fun h => hc.2 (List.mem_toFinset.mpr h)⟩
    obtain ⟨K₀, hK₀⟩ := hV
    exact ⟨fun K hK' => (hK K hK').1, (hK K₀ hK₀).2⟩
  -- invariant
  have inv : ∀ j, (P j).Nodup ∧ S.toList <+: P j ∧ (∀ x ∈ P j, x ∈ S ∨ x ∈ core) ∧
      j ≤ ((P j).toFinset.filter (· ∈ core)).card := by
    intro j
    induction j with
    | zero =>
      refine ⟨S.nodup_toList, List.prefix_refl _, fun x hx => Or.inl (Finset.mem_toList.mp hx),
        Nat.zero_le _⟩
    | succ j ih =>
      obtain ⟨hnd, hpre, hmem, hcnt⟩ := ih
      obtain ⟨hoc, hon⟩ := hout (P j) hnd hpre hmem
      rw [hP]
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact List.nodup_append.mpr ⟨hnd, List.nodup_singleton _,
          fun x hx y hy => by rw [List.mem_singleton] at hy; rintro rfl; exact hon (hy ▸ hx)⟩
      · exact hpre.trans (List.prefix_append _ _)
      · intro x hx
        rcases List.mem_append.mp hx with h | h
        · exact hmem x h
        · rw [List.mem_singleton] at h; exact Or.inr (h ▸ hoc)
      · have : (P j ++ [G (P j).length (P j).get]).toFinset.filter (· ∈ core) =
            insert (G (P j).length (P j).get) ((P j).toFinset.filter (· ∈ core)) := by
          ext x
          simp only [Finset.mem_filter, List.mem_toFinset, List.mem_append, List.mem_singleton,
            Finset.mem_insert]
          constructor
          · rintro ⟨h | rfl, hc⟩
            · exact Or.inr ⟨h, hc⟩
            · exact Or.inl rfl
          · rintro (rfl | ⟨h, hc⟩)
            · exact ⟨Or.inr rfl, hoc⟩
            · exact ⟨Or.inl h, hc⟩
        change j + 1 ≤ ((P j ++ [G (P j).length (P j).get]).toFinset.filter (· ∈ core)).card
        rw [this, Finset.card_insert_of_notMem (fun h => hon (List.mem_toFinset.mp
          (Finset.mem_filter.mp h).1))]
        omega
  obtain ⟨-, -, -, hcnt⟩ := inv (hfin.toFinset.card + 1)
  have : ((P (hfin.toFinset.card + 1)).toFinset.filter (· ∈ core)) ⊆ hfin.toFinset := by
    intro x hx
    rw [Set.Finite.mem_toFinset]
    exact (Finset.mem_filter.mp hx).2
  have := Finset.card_le_card this
  omega

end GenLimit.SampleComplexityNPF.Proofs
