import GenLimit.Paper48_BeyondAdversarialGeneration.Definitions

/-!
# Beyond adversarial generation: Lemma 3.10

If no pair `(a, m)` worked, one could extend lists forever, each time by a
list on which `G` errs and which contains one more example of `x`; the union
of the chain is an enumeration of `K` on which `G` errs infinitely often.
No countability is needed: the choice of the extensions uses choice instead
of the paper's fixed enumeration of lists.
-/

namespace GenLimit.BeyondAdversarialGeneration.Proofs

open GenLimit.BeyondAdversarialGeneration

universe u

variable {α : Type u}

/-- AD1: Lemma 3.10 (statement of `Results.lemma_3_10`). -/
theorem lemma_3_10_proof {G : Generic.Generator α} {C : Generic.LanguageClass α}
    (hG : AdversariallyGenerates .R G C) :
    ∀ K ∈ C, ∀ x, HallucinationRates.Enumeration x K →
      ∃ (a : List α) (m : ℕ), a.Nodup ∧ (∀ y ∈ a, y ∈ K) ∧ 1 ≤ m ∧
        ∀ b : List α, a <+: b → a.length < b.length → b.Nodup → (∀ y ∈ b, y ∈ K) →
          (∀ i, i < m → x i ∈ b) → G b.length b.get ∈ K := by
  intro K hK x hx
  by_contra hcon
  push_neg at hcon
  let Good := {a : List α // a.Nodup ∧ ∀ y ∈ a, y ∈ K}
  have hstep : ∀ (a : Good) (m : ℕ), ∃ b : Good, a.1 <+: b.1 ∧ a.1.length < b.1.length ∧
      (∀ i, i < m + 1 → x i ∈ b.1) ∧ G b.1.length b.1.get ∉ K := by
    intro a m
    obtain ⟨b, h1, h2, h3, h4, h5, h6⟩ := hcon a.1 (m + 1) a.2.1 a.2.2 (by omega)
    exact ⟨⟨b, h3, h4⟩, h1, h2, h5, h6⟩
  choose step hpre hlen hcont hbad using hstep
  let chain : ℕ → Good := fun j =>
    Nat.rec (motive := fun _ => Good) ⟨[], List.nodup_nil, fun _ h => absurd h List.not_mem_nil⟩
      (fun j a => step a j) j
  have hchain : ∀ j, chain (j + 1) = step (chain j) j := fun j => rfl
  have hlenj : ∀ j, j ≤ (chain j).1.length := by
    intro j
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih => rw [hchain]; exact lt_of_le_of_lt ih (hlen _ _)
  have hmono : ∀ i j, i ≤ j → (chain i).1 <+: (chain j).1 := by
    intro i j hij
    induction j with
    | zero => rw [Nat.le_zero.mp hij]
    | succ j ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hij) with h | h
      · rw [hchain]; exact (ih (Nat.le_of_lt_succ h)).trans (hpre _ _)
      · rw [h]
  let z : Generic.Stream α := fun n => (chain (n + 1)).1.getD n (x 0)
  have hz : ∀ j n (hn : n < (chain j).1.length), z n = (chain j).1[n] := by
    intro j n hn
    have hn' : n < (chain (n + 1)).1.length := lt_of_lt_of_le (Nat.lt_succ_self n) (hlenj _)
    simp only [z, List.getD_eq_getElem _ _ hn']
    rcases le_total (n + 1) j with h | h
    · exact (hmono _ _ h).getElem hn'
    · exact ((hmono _ _ h).getElem hn).symm
  have hzinj : Function.Injective z := by
    intro a b hab
    let j := max a b + 1
    have ha : a < (chain j).1.length := lt_of_lt_of_le (by omega) (hlenj j)
    have hb : b < (chain j).1.length := lt_of_lt_of_le (by omega) (hlenj j)
    rw [hz j a ha, hz j b hb] at hab
    exact ((chain j).2.1.getElem_inj_iff).mp hab
  have hzrange : Set.range z = K := by
    apply Set.Subset.antisymm
    · rintro _ ⟨n, rfl⟩
      have hn' : n < (chain (n + 1)).1.length := lt_of_lt_of_le (Nat.lt_succ_self n) (hlenj _)
      rw [hz (n + 1) n hn']
      exact (chain (n + 1)).2.2 _ (List.getElem_mem hn')
    · intro y hy
      rw [← hx.2] at hy
      obtain ⟨i, rfl⟩ := hy
      have hmem : x i ∈ (chain (i + 1)).1 := by
        rw [hchain]; exact hcont _ _ i (Nat.lt_succ_self i)
      obtain ⟨n, hn, hne⟩ := List.getElem_of_mem hmem
      exact ⟨n, by rw [hz (i + 1) n hn, hne]⟩
  obtain ⟨T, hT⟩ := hG K hK z ⟨hzinj, hzrange⟩
  have hTlen : T ≤ (chain (T + 1)).1.length := le_trans (Nat.le_succ T) (hlenj _)
  have hc := (hT _ hTlen).1
  apply hbad (chain T) T
  rw [← hchain]
  have : Generic.output G z (chain (T + 1)).1.length =
      G (chain (T + 1)).1.length (chain (T + 1)).1.get := by
    simp only [Generic.output]
    congr 1
    funext i
    rw [hz (T + 1) i i.2]
    rfl
  rw [← this]
  exact hc

end GenLimit.BeyondAdversarialGeneration.Proofs
