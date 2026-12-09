import GenLimit.Paper46_PACLearningToSample.Proofs.Samples
import Mathlib.Data.Int.CardIntervalMod

/-!
# P46 proofs: Theorem 5.1 and Appendix B (blueprint ST1–ST9)

The learner is the consistent concept with the smallest language, sampled
with finitely many seeds (`learner51`). `EpsNetBound` has the same body as
`Results.EpsNetTheorem` (stated later, in `Results.Supporting`), so the
results there apply these lemmas to their hypothesis directly.
-/

namespace GenLimit.PACLearningToSample.Proofs

open GenLimit.DiscreteIID GenLimit.PACLearningToSample
open scoped ENNReal NNReal

noncomputable section

universe u

variable {α : Type u}

/-- ST1 (`vcDim_missed_le`). -/
theorem vcDim_missed_le' [Fintype α] [DecidableEq α] (C : Set (Concept α)) (P : Finset α) :
    (((Set.toFinite C).toFinset.image lang).image fun Q => P \ Q).vcDim ≤ vcDimC C := by
  unfold vcDimC
  refine Finset.sup_le fun A hA => ?_
  rw [Finset.mem_shatterer] at hA
  apply Finset.Shatters.card_le_vcDim
  have hAP : A ⊆ P := by
    obtain ⟨u, hu, hAu⟩ := hA (subset_refl A)
    obtain ⟨Q, -, rfl⟩ := Finset.mem_image.mp hu
    intro x hx
    have : x ∈ A ∩ (P \ Q) := by rw [hAu]; exact hx
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp this).2).1
  intro t ht
  obtain ⟨u, hu, hAu⟩ := hA (Finset.sdiff_subset : A \ t ⊆ A)
  obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hu
  refine ⟨Q, hQ, ?_⟩
  ext x
  constructor
  · intro hx
    rw [Finset.mem_inter] at hx
    by_contra hxt
    have : x ∈ A ∩ (P \ Q) := by rw [hAu]; exact Finset.mem_sdiff.mpr ⟨hx.1, hxt⟩
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp this).2).2 hx.2
  · intro hxt
    have hxA := ht hxt
    refine Finset.mem_inter.mpr ⟨hxA, ?_⟩
    by_contra hxQ
    have : x ∈ A ∩ (P \ Q) := Finset.mem_inter.mpr ⟨hxA, Finset.mem_sdiff.mpr ⟨hAP hxA, hxQ⟩⟩
    rw [hAu] at this
    exact (Finset.mem_sdiff.mp this).2 hxt

/-- The residues `v mod K` of `v < N` hit each `r < K` either `⌊N/K⌋` or
`⌊N/K⌋ + 1` times, so the count is within `K` of `N` after scaling by `K`. -/
theorem card_mod_eq_near (N K : ℕ) (hK : 0 < K) (r : Fin K) :
    |((Finset.univ.filter fun v : Fin N => v.val % K = r.val).card : ℝ) * K - N| ≤ K := by
  classical
  have hc : (Finset.univ.filter fun v : Fin N => v.val % K = r.val).card =
      N / K + if r.val % K < N % K then 1 else 0 := by
    rw [← Nat.count_modEq_card (b := N) (hr := hK) (v := r.val), Nat.count_eq_card_filter_range,
      Finset.card_filter, Finset.card_filter]
    rw [← Fin.sum_univ_eq_sum_range (fun v => if v ≡ r.val [MOD K] then 1 else 0) N]
    apply Finset.sum_congr rfl
    intro v _
    simp only [Nat.ModEq, Nat.mod_eq_of_lt r.isLt]
  rw [hc]
  have h1 := Nat.div_mul_le_self N K
  have h2 := Nat.lt_div_mul_add (a := N) hK
  have h1' : ((N / K : ℕ) : ℝ) * K ≤ N := by exact_mod_cast h1
  have h2' : (N : ℝ) < ((N / K : ℕ) : ℝ) * K + K := by exact_mod_cast h2
  rw [abs_le]
  split_ifs <;> push_cast <;> constructor <;> nlinarith

/-- ST2 (`exists_sampler_tvDist_le`). -/
theorem exists_sampler_tvDist_le' [Inhabited α] (s : Finset α) (hs : s.Nonempty) (η : ℝ)
    (hη : 0 < η) : ∃ G : Sampler α, tvDist G.law (uniformOn s) ≤ η := by
  classical
  set K := s.card with hK
  have hK0 : 0 < K := hs.card_pos
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK0
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ((K : ℝ) / η) (by norm_num : (1 : ℝ) < 2)
  set N := Fintype.card (Fin m → Bool) with hN
  have hNpos : 0 < N := Fintype.card_pos
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hNm : (N : ℝ) = 2 ^ m := by rw [hN]; simp
  set enc : (Fin m → Bool) ≃ Fin N := Fintype.equivFin _ with henc
  set g : Fin N → α := fun v => ((s.equivFin.symm ⟨v.val % K, Nat.mod_lt _ hK0⟩ : s) : α) with hg
  set G : Sampler α := ⟨m, fun b => g (enc b)⟩ with hG
  refine ⟨G, ?_⟩
  have hlaw : ∀ x, (G.law x).toReal =
      ((Finset.univ.filter fun v : Fin N => x = g v).card : ℝ) / N := by
    intro x
    simp only [hG, Sampler.law, PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype]
    rw [Equiv.sum_comp enc (fun v => if x = g v then ((Fintype.card (Fin m → Bool) : ℝ≥0∞))⁻¹
      else 0)]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_inv]
    simp only [ENNReal.toReal_natCast]
    rw [← hN, div_eq_mul_inv]
  have hzero : ∀ x, x ∉ s → (Finset.univ.filter fun v : Fin N => x = g v).card = 0 := by
    intro x hx
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _ hxv
    exact hx (hxv ▸ (s.equivFin.symm _).2)
  have hcnt : ∀ x ∈ s, ∃ r : Fin K, (Finset.univ.filter fun v : Fin N => x = g v) =
      Finset.univ.filter fun v : Fin N => v.val % K = r.val := by
    intro x hx
    refine ⟨s.equivFin ⟨x, hx⟩, ?_⟩
    apply Finset.filter_congr
    intro v _
    simp only [hg]
    constructor
    · intro h
      have h' : (⟨x, hx⟩ : s) = s.equivFin.symm ⟨v.val % K, Nat.mod_lt _ hK0⟩ := Subtype.ext h
      rw [h', Equiv.apply_symm_apply]
    · intro h
      have h' : (⟨v.val % K, Nat.mod_lt _ hK0⟩ : Fin K) = s.equivFin ⟨x, hx⟩ := Fin.ext h
      rw [h', Equiv.symm_apply_apply]
  have hpt : ∀ x, |(G.law x).toReal - (uniformOn s x).toReal| ≤ if x ∈ s then 1 / (N : ℝ) else 0 := by
    intro x
    rw [hlaw, uniformOn_apply_toReal _ hs]
    by_cases hx : x ∈ s
    · rw [if_pos hx, if_pos hx]
      obtain ⟨r, hr⟩ := hcnt x hx
      rw [hr]
      have hb := card_mod_eq_near N K hK0 r
      set c := ((Finset.univ.filter fun v : Fin N => v.val % K = r.val).card : ℝ)
      have e : c / N - 1 / K = (c * K - N) / (N * K) := by field_simp
      rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < N * K), div_le_div_iff₀
        (by positivity) hNr]
      nlinarith
    · rw [if_neg hx, if_neg hx, hzero x hx]
      simp
  unfold tvDist
  have hsum : ∑' x, |(G.law x).toReal - (uniformOn s x).toReal| ≤ ∑' x, (if x ∈ s then 1 / (N : ℝ) else 0) := by
    apply Summable.tsum_le_tsum hpt (absDiff_summable _ _)
    exact summable_of_ne_finset_zero (s := s) (fun x hx => if_neg hx)
  have hs' : ∑' x, (if x ∈ s then 1 / (N : ℝ) else 0) = K / N := by
    rw [tsum_eq_sum (s := s) (fun x hx => if_neg hx), Finset.sum_ite_mem, Finset.inter_self,
      Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hs'] at hsum
  have hKN : (K : ℝ) / N ≤ η := by
    rw [div_le_iff₀ hNr, hNm]
    rw [div_lt_iff₀ hη] at hm
    linarith
  linarith

/-- A concept of `C` positive on every point of `S` with the smallest language
(the constant-false concept if there is none). -/
def minConsistent [Fintype α] (C : Set (Concept α)) (S : List α) : Concept α :=
  open Classical in
  if h : ∃ c ∈ C, ∀ x ∈ S, c x = true then
    Function.argminOn (fun c : Concept α => (lang c).card) {c | c ∈ C ∧ ∀ x ∈ S, c x = true} h
  else fun _ => false

/-- ST3: the minimal consistent concept is consistent, lies in `C` and has the
smallest language among consistent concepts of `C`. -/
theorem minConsistent_spec [Fintype α] (C : Set (Concept α)) (S : List α)
    (h : ∃ c ∈ C, ∀ x ∈ S, c x = true) :
    minConsistent C S ∈ C ∧ (∀ x ∈ S, minConsistent C S x = true) ∧
      ∀ c ∈ C, (∀ x ∈ S, c x = true) → (lang (minConsistent C S)).card ≤ (lang c).card := by
  unfold minConsistent
  rw [dif_pos h]
  have hmem := Function.argminOn_mem (fun c : Concept α => (lang c).card)
    {c | c ∈ C ∧ ∀ x ∈ S, c x = true} h
  refine ⟨hmem.1, hmem.2, fun c hc hcS => ?_⟩
  have hc' : c ∈ {c : Concept α | c ∈ C ∧ ∀ x ∈ S, c x = true} := ⟨hc, hcS⟩
  exact Function.argminOn_le (fun c : Concept α => (lang c).card) _ hc' h

/-- ST4: if every consistent concept misses mass at most `ε'` of `U⁺_L`, the
minimal consistent concept is `ε'`-close to `U⁺_L`. -/
theorem tvDist_minConsistent_le [Fintype α] [DecidableEq α] [Inhabited α]
    (C : Set (Concept α)) (f : Concept α) (hf : f ∈ C) (hne : (lang f).Nonempty)
    (S : List α) (hS : S ≠ []) (hSf : ∀ x ∈ S, f x = true) (ε' : ℝ)
    (hmiss : ∀ c ∈ C, (∀ x ∈ S, c x = true) →
      probability (uniformOn (lang f)) ↑(lang f \ lang c) ≤ ε') :
    tvDist (uniformOn (lang (minConsistent C S))) (uniformOn (lang f)) ≤ ε' := by
  obtain ⟨hC, hcons, hmin⟩ := minConsistent_spec C S ⟨f, hf, hSf⟩
  set h := minConsistent C S with hhdef
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil S hS
  have hhne : (lang h).Nonempty := ⟨x, by simp [lang, hcons x hx]⟩
  have hle : ((lang h).card : ℝ) ≤ (lang f).card := by exact_mod_cast hmin f hf hSf
  have hh0 : (0 : ℝ) < (lang h).card := by exact_mod_cast hhne.card_pos
  have hf0 : (0 : ℝ) < (lang f).card := by exact_mod_cast hne.card_pos
  rw [tvDist_uniformOn' _ _ hhne hne]
  have hm := hmiss h hC hcons
  rw [probability_uniformOn_finset _ _ hne, Finset.inter_eq_right.mpr Finset.sdiff_subset,
    Finset.card_sdiff, Nat.cast_sub (Finset.card_le_card Finset.inter_subset_right),
    sub_div, div_self hf0.ne'] at hm
  have ha : (0 : ℝ) ≤ (lang h ∩ lang f).card := Nat.cast_nonneg _
  have h1 : ((lang h ∩ lang f).card : ℝ) / (lang f).card ≤ (lang h ∩ lang f).card / (lang h).card :=
    div_le_div_of_nonneg_left ha hh0 hle
  apply max_le <;> linarith

/-- The learner of Appendix B: a sampler within `ε/2` of the uniform law on the
minimal consistent concept. -/
def learner51 [Fintype α] [Inhabited α] (C : Set (Concept α)) (ε : ℝ) (S : List α) : Sampler α :=
  if h : (lang (minConsistent C S)).Nonempty ∧ 0 < ε then
    Classical.choose (exists_sampler_tvDist_le' _ h.1 (ε / 2) (by linarith [h.2]))
  else ⟨0, fun _ => default⟩

/-- ST5. -/
theorem learner51_tvDist [Fintype α] [Inhabited α] (C : Set (Concept α)) (ε : ℝ) (hε : 0 < ε)
    (S : List α) (h : (lang (minConsistent C S)).Nonempty) :
    tvDist (learner51 C ε S).law (uniformOn (lang (minConsistent C S))) ≤ ε / 2 := by
  unfold learner51
  rw [dif_pos ⟨h, hε⟩]
  exact Classical.choose_spec (exists_sampler_tvDist_le' _ h (ε / 2) (by linarith))

/-- The ε-net theorem, with the body of `Results.EpsNetTheorem`. -/
def EpsNetBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (β : Type) [Fintype β] [DecidableEq β] (D : PMF β)
    (R : Finset (Finset β)) (ε δ : ℝ), 0 < ε → ε < 1 → 0 < δ → δ < 1 → ∀ N : ℕ,
      c * ((R.vcDim : ℝ) * (Real.log (1 / ε) + 1) + Real.log (1 / δ)) / ε ≤ N →
        probability (samples D N) {S | ∃ t ∈ R, ε ≤ probability D ↑t ∧ ∀ x ∈ S, x ∉ t} ≤ δ

/-- The good event of Appendix B: every consistent concept misses less than
`ε'` of `U⁺_L`, so the learner is within `ε` (ST4 + ST5 + TV10). -/
theorem learner51_good [Fintype α] [DecidableEq α] [Inhabited α] (C : Set (Concept α))
    (f : Concept α) (hf : f ∈ C) (hne : (lang f).Nonempty) (ε : ℝ) (hε : 0 < ε)
    (S : List α) (hS : S ≠ []) (hSf : ∀ x ∈ S, f x = true)
    (hmiss : ∀ c ∈ C, (∀ x ∈ S, c x = true) →
      probability (uniformOn (lang f)) ↑(lang f \ lang c) ≤ ε / 2) :
    tvDist (learner51 C ε S).law (uniformOn (lang f)) ≤ ε := by
  obtain ⟨hC, hcons, -⟩ := minConsistent_spec C S ⟨f, hf, hSf⟩
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil S hS
  have hhne : (lang (minConsistent C S)).Nonempty := ⟨x, by simp [lang, hcons x hx]⟩
  have h1 := learner51_tvDist C ε hε S hhne
  have h2 := tvDist_minConsistent_le C f hf hne S hS hSf (ε / 2) hmiss
  linarith [tvDist_triangle' (learner51 C ε S).law (uniformOn (lang (minConsistent C S)))
    (uniformOn (lang f))]

theorem samples_uniformOn_mem [Fintype α] [Inhabited α] (f : Concept α) (hne : (lang f).Nonempty)
    (N : ℕ) (S : List α) (hS : S ∈ (samples (uniformOn (lang f)) N).support) :
    S.length = N ∧ ∀ x ∈ S, f x = true := by
  obtain ⟨h1, h2⟩ := (samples_support _ _ S).mp hS
  refine ⟨h1, fun x hx => ?_⟩
  have := h2 x hx
  rw [support_uniformOn _ hne] at this
  simpa [lang] using this

/-- ST6 (`theorem_5_1_general`). -/
theorem theorem_5_1_general' (hnet : EpsNetBound) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (C : Set (Concept (Word n))),
      ∃ A : ℝ → List (Word n) → Sampler (Word n),
        ∀ ε δ : ℝ, 0 < ε → ε < 1 → 0 < δ → δ < 1 → ∀ N : ℕ,
          c * ((vcDimC C : ℝ) * (Real.log (1 / ε) + 1) + Real.log (1 / δ)) / ε ≤ N →
            ∀ f ∈ C, (lang f).Nonempty →
              1 - δ ≤ probability (samples (uniformOn (lang f)) N)
                {S | tvDist (A ε S).law (uniformOn (lang f)) ≤ ε} := by
  obtain ⟨c0, hc0, hnet⟩ := hnet
  refine ⟨4 * c0, by positivity, fun n C => ⟨learner51 C, ?_⟩⟩
  intro ε δ hε hε1 hδ hδ1 N hN f hf hne
  set R := ((Set.toFinite C).toFinset.image lang).image fun Q => lang f \ Q with hR
  have hR' := vcDim_missed_le' C (lang f)
  have hlogε : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hlogδ : 0 < Real.log (1 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ]; linarith)
  have hd : (R.vcDim : ℝ) ≤ vcDimC C := by exact_mod_cast hR'
  have hd0 : (0 : ℝ) ≤ R.vcDim := Nat.cast_nonneg _
  have hlog2 : Real.log (1 / (ε / 2)) + 1 ≤ 2 * (Real.log (1 / ε) + 1) := by
    rw [show 1 / (ε / 2) = 2 * (1 / ε) by field_simp, Real.log_mul (by norm_num) (by positivity)]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hNet := hnet (Word n) (uniformOn (lang f)) R (ε / 2) δ (by positivity) (by linarith) hδ hδ1 N
    (by
      refine le_trans ?_ hN
      rw [div_le_div_iff₀ (by positivity) hε]
      have h1 : (R.vcDim : ℝ) * (Real.log (1 / (ε / 2)) + 1) ≤
          2 * ((vcDimC C : ℝ) * (Real.log (1 / ε) + 1)) := by
        calc (R.vcDim : ℝ) * (Real.log (1 / (ε / 2)) + 1)
            ≤ R.vcDim * (2 * (Real.log (1 / ε) + 1)) := mul_le_mul_of_nonneg_left hlog2 hd0
          _ ≤ vcDimC C * (2 * (Real.log (1 / ε) + 1)) :=
              mul_le_mul_of_nonneg_right hd (by positivity)
          _ = _ := by ring
      have hin : (R.vcDim : ℝ) * (Real.log (1 / (ε / 2)) + 1) + Real.log (1 / δ) ≤
          2 * ((vcDimC C : ℝ) * (Real.log (1 / ε) + 1) + Real.log (1 / δ)) := by linarith
      have := mul_le_mul_of_nonneg_left hin (mul_pos hc0 hε).le
      calc c0 * ((R.vcDim : ℝ) * (Real.log (1 / (ε / 2)) + 1) + Real.log (1 / δ)) * ε
          = c0 * ε * ((R.vcDim : ℝ) * (Real.log (1 / (ε / 2)) + 1) + Real.log (1 / δ)) := by ring
        _ ≤ c0 * ε * (2 * ((vcDimC C : ℝ) * (Real.log (1 / ε) + 1) + Real.log (1 / δ))) := this
        _ = _ := by ring)
  have hNpos : 0 < N := by
    have : (0 : ℝ) < 4 * c0 * ((vcDimC C : ℝ) * (Real.log (1 / ε) + 1) + Real.log (1 / δ)) / ε := by
      positivity
    exact_mod_cast lt_of_lt_of_le this hN
  have hgood : ∀ S ∈ (samples (uniformOn (lang f)) N).support,
      S ∉ {S | ∃ t ∈ R, ε / 2 ≤ probability (uniformOn (lang f)) ↑t ∧ ∀ x ∈ S, x ∉ t} →
      S ∈ {S | tvDist (learner51 C ε S).law (uniformOn (lang f)) ≤ ε} := by
    intro S hS hSgood
    obtain ⟨hlen, hSf⟩ := samples_uniformOn_mem f hne N S hS
    have hSne : S ≠ [] := by
      intro h; rw [h] at hlen; simp at hlen; omega
    apply learner51_good C f hf hne ε hε S hSne hSf
    intro c hc hcS
    by_contra hlt
    push_neg at hlt
    apply hSgood
    refine ⟨lang f \ lang c, ?_, hlt.le, ?_⟩
    · rw [hR]
      exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).mpr hc))
    · intro x hx hxt
      have := (Finset.mem_sdiff.mp hxt).2
      exact this (by simp [lang, hcS x hx])
  have hc := probability_compl (samples (uniformOn (lang f)) N)
    {S | ∃ t ∈ R, ε / 2 ≤ probability (uniformOn (lang f)) ↑t ∧ ∀ x ∈ S, x ∉ t}
  have hmono : probability (samples (uniformOn (lang f)) N)
      {S | ∃ t ∈ R, ε / 2 ≤ probability (uniformOn (lang f)) ↑t ∧ ∀ x ∈ S, x ∉ t}ᶜ ≤
      probability (samples (uniformOn (lang f)) N)
        {S | tvDist (learner51 C ε S).law (uniformOn (lang f)) ≤ ε} := by
    rw [← probability_inter_support]
    apply probability_mono
    rintro S ⟨h1, h2⟩
    exact hgood S h2 h1
  linarith

/-- ST7 (`theorem_5_1`). -/
theorem theorem_5_1' (hnet : EpsNetBound) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (C : Set (Concept (Word n))),
      ∃ A : ℝ → List (Word n) → Sampler (Word n),
        ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ N : ℕ,
          c * ((vcDimC C : ℝ) * (Real.log (1 / ε) + 1) + 1) / ε ≤ N →
            ∀ f ∈ C, (lang f).Nonempty →
              (99 / 100 : ℝ) ≤ probability (samples (uniformOn (lang f)) N)
                {S | tvDist (A ε S).law (uniformOn (lang f)) ≤ ε} := by
  obtain ⟨c6, hc6, h6⟩ := theorem_5_1_general' hnet
  refine ⟨100 * c6, by positivity, fun n C => ?_⟩
  obtain ⟨A, hA⟩ := h6 n C
  refine ⟨A, fun ε hε hε1 N hN f hf hne => ?_⟩
  have hlog : Real.log (1 / (1 / 100 : ℝ)) ≤ 99 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 100 by norm_num)
    norm_num at this ⊢
    linarith
  have hlogε : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hX : (0 : ℝ) ≤ (vcDimC C : ℝ) * (Real.log (1 / ε) + 1) := by positivity
  have := hA ε (1 / 100) hε hε1 (by norm_num) (by norm_num) N (by
    refine le_trans ?_ hN
    apply div_le_div_of_nonneg_right _ hε.le
    nlinarith) f hf hne
  linarith

/-- ST8 (`theorem_5_1_finite`). -/
theorem theorem_5_1_finite' {n : ℕ} (C : Set (Concept (Word n))) :
    ∃ A : ℝ → List (Word n) → Sampler (Word n),
      ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ N : ℕ, (2 / ε) * Real.log (100 * C.ncard) ≤ N →
        ∀ f ∈ C, (lang f).Nonempty →
          (99 / 100 : ℝ) ≤ probability (samples (uniformOn (lang f)) N)
            {S | tvDist (A ε S).law (uniformOn (lang f)) ≤ ε} := by
  refine ⟨learner51 C, fun ε hε hε1 N hN f hf hne => ?_⟩
  have hC1 : 1 ≤ C.ncard := (Set.ncard_pos (Set.toFinite C)).mpr ⟨f, hf⟩
  have hbad := lemma_6_13' C (lang f) hne (ε / 2) (1 / 100) (by positivity) (by norm_num) N (by
    rw [one_div_div, show (C.ncard : ℝ) / (1 / 100) = 100 * C.ncard by field_simp]
    exact hN)
  have hNpos : 0 < N := by
    have h1 : (1 : ℝ) < 100 * C.ncard := by
      have : (1 : ℝ) ≤ C.ncard := by exact_mod_cast hC1
      linarith
    have : (0 : ℝ) < 2 / ε * Real.log (100 * C.ncard) := by
      have := Real.log_pos h1
      positivity
    exact_mod_cast lt_of_lt_of_le this hN
  have hgood : ∀ S ∈ (samples (uniformOn (lang f)) N).support,
      S ∉ {S | ∃ c ∈ C, (∀ x ∈ S, c x = true) ∧
        probability (uniformOn (lang f)) {x | c x = true} < 1 - ε / 2} →
      S ∈ {S | tvDist (learner51 C ε S).law (uniformOn (lang f)) ≤ ε} := by
    intro S hS hSgood
    obtain ⟨hlen, hSf⟩ := samples_uniformOn_mem f hne N S hS
    have hSne : S ≠ [] := by
      intro h; rw [h] at hlen; simp at hlen; omega
    apply learner51_good C f hf hne ε hε S hSne hSf
    intro c hc hcS
    have hb : 1 - ε / 2 ≤ probability (uniformOn (lang f)) {x | c x = true} := by
      by_contra hlt
      push_neg at hlt
      exact hSgood ⟨c, hc, hcS, hlt⟩
    have hsupp := support_uniformOn (lang f) hne
    have e1 : probability (uniformOn (lang f)) ↑(lang f \ lang c) =
        probability (uniformOn (lang f)) {x | c x = true}ᶜ := by
      rw [← probability_inter_support, ← probability_inter_support (E := {x | c x = true}ᶜ), hsupp]
      congr 1
      ext x
      simp [lang]
      tauto
    rw [e1, probability_compl]
    linarith
  have hc := probability_compl (samples (uniformOn (lang f)) N)
    {S | ∃ c ∈ C, (∀ x ∈ S, c x = true) ∧
        probability (uniformOn (lang f)) {x | c x = true} < 1 - ε / 2}
  have hmono : probability (samples (uniformOn (lang f)) N)
      {S | ∃ c ∈ C, (∀ x ∈ S, c x = true) ∧
        probability (uniformOn (lang f)) {x | c x = true} < 1 - ε / 2}ᶜ ≤
      probability (samples (uniformOn (lang f)) N)
        {S | tvDist (learner51 C ε S).law (uniformOn (lang f)) ≤ ε} := by
    rw [← probability_inter_support]
    apply probability_mono
    rintro S ⟨h1, h2⟩
    exact hgood S h2 h1
  linarith

end

end GenLimit.PACLearningToSample.Proofs
