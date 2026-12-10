import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Lattice
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Monotone.Basic

/-!
# The infinite Ramsey theorem for hypergraphs

F. P. Ramsey, *On a problem of formal logic*, Proc. London Math. Soc. 30
(1930), Theorem A: if the `n`-element subsets of an infinite set are coloured
with finitely many colours, then some infinite subset has all of its
`n`-element subsets of one colour.

The statement is relative to an infinite set `X`: the homogeneous set is
found inside `X`. The proof is by induction on `n`: from the least element `a`
of the current reservoir, the induction hypothesis applied to the colouring
`B ↦ χ (insert a B)` gives a smaller infinite reservoir above `a`; iterating
gives an increasing sequence `a 0 < a 1 < ⋯` in which the colour of an
`(n + 1)`-set depends only on its least element, and the pigeonhole principle
picks infinitely many `a i` with the same such colour.

Mathlib has no Ramsey theorem; these are the first in the library.

Paper-independent; first used for P48 (Debmalya Panigrahi, Fan Wei and Ian
Zhang), where it is Theorem B.3 and a step of Lemma B.6.
-/

namespace GenLimit.Support

universe u v

/-- Infinite Ramsey theorem on `ℕ`, inside an infinite set `X`. -/
theorem infiniteRamsey_nat {κ : Type v} [Finite κ] (n : ℕ) (χ : Finset ℕ → κ) {X : Set ℕ}
    (hX : X.Infinite) :
    ∃ T ⊆ X, T.Infinite ∧ ∃ c : κ, ∀ A : Finset ℕ, A.card = n → ↑A ⊆ T → χ A = c := by
  induction n generalizing χ X with
  | zero =>
    refine ⟨X, subset_rfl, hX, χ ∅, fun A hA _ => ?_⟩
    rw [Finset.card_eq_zero.mp hA]
  | succ n ih =>
    classical
    -- One step: the least element `sInf Y` of a reservoir `Y`, and an infinite
    -- reservoir above it on which `B ↦ χ (insert (sInf Y) B)` is constant.
    have step : ∀ Y : {Y : Set ℕ // Y.Infinite}, ∃ Z : {Z : Set ℕ // Z.Infinite}, ∃ c : κ,
        Z.1 ⊆ Y.1 ∩ Set.Ioi (sInf Y.1) ∧
          ∀ B : Finset ℕ, B.card = n → ↑B ⊆ Z.1 → χ (insert (sInf Y.1) B) = c := by
      rintro ⟨Y, hY⟩
      have hY' : (Y ∩ Set.Ioi (sInf Y)).Infinite := by
        have hEq : Y ∩ Set.Ioi (sInf Y) = Y \ Set.Iic (sInf Y) := by
          ext y
          simp [not_le]
        rw [hEq]
        exact hY.diff (Set.finite_Iic _)
      obtain ⟨Z, hZ, hZinf, c, hc⟩ := ih (fun B => χ (insert (sInf Y) B)) hY'
      exact ⟨⟨Z, hZinf⟩, c, hZ, hc⟩
    choose F col hFsub hFcol using step
    let seq : ℕ → {Y : Set ℕ // Y.Infinite} := fun i => Nat.rec ⟨X, hX⟩ (fun _ Y => F Y) i
    have seq_succ : ∀ i, seq (i + 1) = F (seq i) := fun i => rfl
    have seq_zero : (seq 0).1 = X := rfl
    let a : ℕ → ℕ := fun i => sInf (seq i).1
    have a_mem : ∀ i, a i ∈ (seq i).1 := fun i => Nat.sInf_mem (seq i).2.nonempty
    have anti : Antitone (fun i => (seq i).1) := by
      apply antitone_nat_of_succ_le
      intro i
      show (seq (i + 1)).1 ⊆ (seq i).1
      rw [seq_succ]
      exact (hFsub (seq i)).trans Set.inter_subset_left
    have a_later : ∀ i j, i < j → a j ∈ (F (seq i)).1 := by
      intro i j hij
      have h1 : a j ∈ (seq (i + 1)).1 := anti (Nat.succ_le_of_lt hij) (a_mem j)
      rwa [seq_succ] at h1
    have a_mono : StrictMono a := fun i j hij => (hFsub (seq i) (a_later i j hij)).2
    obtain ⟨c, hc⟩ := Finite.exists_infinite_fiber (fun i => col (seq i))
    let I : Set ℕ := {i | col (seq i) = c}
    have hI : I.Infinite := Set.infinite_coe_iff.mp hc
    refine ⟨a '' I, ?_, hI.image a_mono.injective.injOn, c, ?_⟩
    · rintro _ ⟨i, -, rfl⟩
      have h : a i ∈ (seq 0).1 := anti (Nat.zero_le i) (a_mem i)
      rwa [seq_zero] at h
    · intro A hA hAT
      have hne : A.Nonempty := by
        rw [← Finset.card_pos, hA]
        exact Nat.succ_pos n
      obtain ⟨i, hiI, hi⟩ := hAT (A.min'_mem hne)
      have hmem : a i ∈ A := by
        rw [hi]
        exact A.min'_mem hne
      rw [← Finset.insert_erase hmem, ← (show col (seq i) = c from hiI)]
      apply hFcol (seq i)
      · rw [Finset.card_erase_of_mem hmem, hA]
        rfl
      · intro b hb
        rw [Finset.coe_erase] at hb
        obtain ⟨hbA, hbne⟩ := hb
        obtain ⟨j, -, rfl⟩ := hAT hbA
        have hle : a i ≤ a j := by
          rw [hi]
          exact A.min'_le _ hbA
        have hij : a i < a j := lt_of_le_of_ne hle (fun h => hbne (by rw [h]; rfl))
        exact a_later i j (a_mono.lt_iff_lt.mp hij)

/-- Infinite Ramsey theorem for hypergraphs (Ramsey 1930, Theorem A), inside an
infinite subset `X` of an arbitrary type: for finitely many colours on the
`n`-element finite sets, some infinite `T ⊆ X` has all of its `n`-element
subsets of one colour. -/
theorem infiniteRamsey {U : Type u} {κ : Type v} [Finite κ] (n : ℕ) (χ : Finset U → κ)
    {X : Set U} (hX : X.Infinite) :
    ∃ T ⊆ X, T.Infinite ∧ ∃ c : κ, ∀ A : Finset U, A.card = n → ↑A ⊆ T → χ A = c := by
  classical
  let f : ℕ ↪ U := (hX.natEmbedding _).trans (Function.Embedding.subtype _)
  have hf : ∀ i, f i ∈ X := fun i => (hX.natEmbedding _ i).2
  obtain ⟨T, -, hT, c, hc⟩ := infiniteRamsey_nat n (fun B => χ (B.map f)) Set.infinite_univ
  refine ⟨f '' T, ?_, hT.image f.injective.injOn, c, ?_⟩
  · rintro _ ⟨i, -, rfl⟩
    exact hf i
  · intro A hA hAT
    have hAmap : (A.preimage f f.injective.injOn).map f = A := by
      ext u
      simp only [Finset.mem_map, Finset.mem_preimage]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact hi
      · intro hu
        obtain ⟨i, -, rfl⟩ := hAT hu
        exact ⟨i, hu, rfl⟩
    have h := hc (A.preimage f f.injective.injOn) (by rw [← Finset.card_map f, hAmap, hA]) (by
      intro i hi
      rw [Finset.coe_preimage] at hi
      obtain ⟨j, hj, hji⟩ := hAT hi
      rw [← f.injective hji]
      exact hj)
    simpa only [hAmap] using h

end GenLimit.Support
