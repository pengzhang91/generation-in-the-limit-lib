import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Proofs.Feedback

/-!
# Paper 47 proofs: running a P12 generator in this paper's model

Blueprint ids OQ1–OQ5 (added in step 3), for the bridge
`ofOneQueryPerRound_output`. The run keeps three facts: every record has a
round in `1, …, t`; the record of round `i + 1` holds P12's actual response
at P12 round `i`; and the number of records is the number of P12 queries so
far. P12's budget then guarantees that the budget-`f` run never cuts a query.
-/

namespace GenLimit.SampleComplexityNPF.Proofs

open GenLimit.Generic GenLimit.SampleComplexityNPF

variable {α : Type*}

/-- OQ1: the answer recorded for round `r` (same body as the bridge's
`roundResponse`). -/
def respAt (tr : List (QueryRecord α)) (r : ℕ) : Option Bool :=
  (tr.find? fun e => e.round == r).map QueryRecord.answer

theorem respAt_eq_none {l : List (QueryRecord α)} {r : ℕ} (h : ∀ e ∈ l, e.round ≠ r) :
    respAt l r = none := by
  unfold respAt
  rw [List.find?_eq_none.mpr (fun e he => by simpa using h e he)]
  rfl

theorem respAt_append_of_ne {l₁ l₂ : List (QueryRecord α)} {r : ℕ}
    (h : ∀ e ∈ l₂, e.round ≠ r) : respAt (l₁ ++ l₂) r = respAt l₁ r := by
  unfold respAt
  have h2 : l₂.find? (fun e => e.round == r) = none :=
    List.find?_eq_none.mpr (fun e he => by simpa using h e he)
  rw [List.find?_append, h2]
  cases l₁.find? (fun e => e.round == r) <;> rfl

theorem respAt_snoc {l : List (QueryRecord α)} {r : ℕ} {q : α} {b : Bool}
    (h : ∀ e ∈ l, e.round ≠ r) : respAt (l ++ [⟨r, q, b⟩]) r = some b := by
  unfold respAt
  have h2 : l.find? (fun e => e.round == r) = none :=
    List.find?_eq_none.mpr (fun e he => by simpa using h e he)
  rw [List.find?_append, h2]
  simp

/-- OQ2: P12's budget bounds the queries of every prefix of the actual run. -/
theorem actual_queries_le {g : NoiseLossFeedback.FeedbackGenerator α} {f : ℕ}
    (hg : NoiseLossFeedback.HasAtMostQueries g f) (L : Set α) (stream : Generic.Stream α)
    (t : ℕ) :
    ((Finset.range t).filter fun i =>
      (NoiseLossFeedback.actualFeedbackResponse g L stream i).isSome).card ≤ f := by
  obtain ⟨hfin, hcard⟩ := hg stream _ (NoiseLossFeedback.actualFeedbackResponse_compatible g L stream)
  refine le_trans ?_ hcard
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ hfin
  intro i hi
  simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hi ⊢
  rw [NoiseLossFeedback.actualFeedbackResponse_compatible g L stream i]
  exact hi.2

/-- OQ3: the run invariant. -/
theorem oneQuery_invariant (G : FeedbackGenerator α) (g : NoiseLossFeedback.FeedbackGenerator α)
    (f : ℕ) (L : Set α) (stream : Generic.Stream α)
    (hq0 : ∀ xs tr, G.query 0 xs tr = none)
    (hq : ∀ t' xs tr, G.query (t' + 1) xs tr =
      if tr.any (fun e => e.round == t' + 1) then none
      else g.query t' xs (fun i => respAt tr (i.val + 1)))
    (hbud : ∀ t, ((Finset.range t).filter fun i =>
      (NoiseLossFeedback.actualFeedbackResponse g L stream i).isSome).card ≤ f) :
    ∀ t, (∀ e ∈ transcript G f L stream t, 1 ≤ e.round ∧ e.round ≤ t) ∧
      (∀ i, i < t → respAt (transcript G f L stream t) (i + 1) =
        NoiseLossFeedback.actualFeedbackResponse g L stream i) ∧
      (transcript G f L stream t).length = ((Finset.range t).filter fun i =>
        (NoiseLossFeedback.actualFeedbackResponse g L stream i).isSome).card := by
  intro t
  induction t with
  | zero =>
    have : transcript G f L stream 0 = [] := by
      simp only [transcript]
      cases f with
      | zero => rfl
      | succ f => simp [queryPhase, hq0]
    rw [this]
    simp
  | succ t ih =>
    obtain ⟨ha, hb, hc⟩ := ih
    set tr := transcript G f L stream t with htr
    set act := NoiseLossFeedback.actualFeedbackResponse g L stream with hact
    have hnone : ∀ e ∈ tr, e.round ≠ t + 1 := fun e he => by have := ha e he; omega
    have hany : tr.any (fun e => e.round == t + 1) = false := by
      rw [List.any_eq_false]
      intro e he
      simpa using hnone e he
    have hresp : (fun i : Fin t => respAt tr (i.val + 1)) = fun i : Fin t => act i :=
      funext fun i => hb i i.isLt
    have hG : G.query (t + 1) (fun i => stream i) tr =
        g.query t (fun i => stream i) (fun i => act i) := by
      rw [hq, hany, if_neg (by decide), hresp]
    have hact_t := NoiseLossFeedback.actualFeedbackResponse_eq g L stream t
    rw [← hact] at hact_t
    have hstep : transcript G f L stream (t + 1) =
        queryPhase G L (t + 1) (fun i => stream i) (f - tr.length) tr := by
      simp only [transcript]
      rfl
    have hfilter : (Finset.range (t + 1)).filter (fun i => (act i).isSome) =
        if (act t).isSome then insert t ((Finset.range t).filter fun i => (act i).isSome)
        else (Finset.range t).filter fun i => (act i).isSome := by
      rw [Finset.range_add_one, Finset.filter_insert]
    rcases hQ : g.query t (fun i => stream i) (fun i => act i) with _ | q
    · -- no query in this round
      rw [hQ] at hact_t
      have htr' : transcript G f L stream (t + 1) = tr := by
        rw [hstep]
        cases hn : f - tr.length with
        | zero => rfl
        | succ n => simp [queryPhase, hG, hQ]
      rw [htr']
      refine ⟨fun e he => by have := ha e he; omega, ?_, ?_⟩
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · exact hb i hi
        · rw [respAt_eq_none hnone, hact_t]
      · rw [hfilter, hact_t]
        simpa using hc
    · -- one query `q`
      rw [hQ] at hact_t
      have hlen : tr.length < f := by
        have := hbud (t + 1)
        rw [hfilter, hact_t] at this
        simp only [Option.isSome_some, if_true] at this
        rw [Finset.card_insert_of_notMem (by simp)] at this
        omega
      set rec : QueryRecord α := ⟨t + 1, q, NoiseLossFeedback.membershipAnswer L q⟩ with hrec
      have htr' : transcript G f L stream (t + 1) = tr ++ [rec] := by
        rw [hstep]
        obtain ⟨n, hn⟩ : ∃ n, f - tr.length = n + 1 := ⟨f - tr.length - 1, by omega⟩
        rw [hn]
        simp only [queryPhase, hG, hQ]
        cases n with
        | zero => rfl
        | succ n =>
          simp only [queryPhase]
          rw [hq]
          simp [rec]
      rw [htr']
      refine ⟨?_, ?_, ?_⟩
      · intro e he
        rcases List.mem_append.mp he with he | he
        · have := ha e he
          omega
        · rw [List.mem_singleton] at he
          subst he
          simp [rec]
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · rw [respAt_append_of_ne (by
            intro e he
            rw [List.mem_singleton] at he
            subst he
            simp [rec]
            omega)]
          exact hb i hi
        · rw [hact_t, respAt_snoc hnone]
      · rw [hfilter, hact_t]
        simp only [Option.isSome_some, if_true, List.length_append, List.length_singleton]
        rw [Finset.card_insert_of_notMem (by simp), ← hc]

end GenLimit.SampleComplexityNPF.Proofs
