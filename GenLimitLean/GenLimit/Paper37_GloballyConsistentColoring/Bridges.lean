import GenLimit.Paper37_GloballyConsistentColoring.Results.Overview
import GenLimit.Paper26_IdentificationWithComputationalTrace.Indistinguishable

/-!
# Paper 37: bridges to Core, P00A and P26

* **Core.** The paper's semantic success criterion (every late guess denotes
  the target) is equivalent to Core's strong `IdentifiesInLimit` (one fixed
  index), by passing to the least index of the guessed language.
* **P00A (Angluin).** With a scheme that gives every language the same coloring,
  Theorem 4's condition is Angluin's Condition 2, and colored identification is
  plain semantic inference.
* **P26 (Peng–Saberi–Velegkas).** P26's `common_noise_obstruction` shows that
  annotations that depend on the word only cannot identify the chain
  `{0, …, i}`, `ℕ`. In this paper's terms: a language-independent terminal
  coloring does not identify that chain.
-/

namespace GenLimit.GloballyConsistentColoring

variable {P : Type}

/-! ## Core: semantic versus strong identification -/

/-- The paper's success criterion is equivalent to Core's strong
identification in the limit on the annotated stream. -/
theorem identifiable_iff_core (F : Generic.LanguageFamily ℕ) (c : TerminalScheme P) :
    IdentifiableWithTerminalColors F c ↔
      ∃ A : ColorLearner P, ∀ z, ∀ x : Generic.Stream ℕ, Generic.Presents x (F z) →
        GenLimit.IdentifiesInLimit F A (annotatedStream (c (F z)) x) (F z) := by
  classical
  constructor
  · rintro ⟨A, hA⟩
    have hex : ∀ xs, ∃ j, F j = F (A xs) := fun xs => ⟨A xs, rfl⟩
    refine ⟨fun xs => Nat.find (hex xs), fun z x hx => ?_⟩
    obtain ⟨T, hT⟩ := hA z x hx
    have hz : ∃ j, F j = F z := ⟨z, rfl⟩
    refine ⟨Nat.find hz, Nat.find_spec hz, T, fun t ht => ?_⟩
    have h := hT t ht
    show Nat.find (hex _) = Nat.find hz
    exact le_antisymm (Nat.find_min' _ ((Nat.find_spec hz).trans h.symm))
      (Nat.find_min' _ ((Nat.find_spec (hex _)).trans h))
  · rintro ⟨A, hA⟩
    refine ⟨A, fun z x hx => ?_⟩
    obtain ⟨name, hname, T, hT⟩ := hA z x hx
    exact ⟨T, fun t ht => (congrArg F (hT t ht)).trans hname⟩

/-! ## P00A: language-independent colorings -/

/-- With one coloring for all languages, Theorem 4's condition is Angluin's
Condition 2. -/
theorem tellTaleCondition_constScheme_iff (F : Generic.LanguageFamily ℕ)
    (c₀ : TerminalColoring P) :
    TerminalTellTaleCondition F (constScheme c₀) ↔ Angluin.ConditionTwo F := by
  constructor
  · intro h i
    obtain ⟨T, hTi, hT⟩ := h i
    refine ⟨T, hTi, fun j hTj hji => ?_⟩
    by_contra hij
    rcases hT j ⟨hji, hij⟩ with hno | ⟨x, -, hx⟩
    · exact hno hTj
    · exact hx rfl
  · intro h i
    obtain ⟨T, hTi, hT⟩ := h i
    exact ⟨T, hTi, fun j hss => Or.inl fun hTj => hss.2 (hT j hTj hss.1)⟩

/-- With one coloring for all languages, colored identification is Angluin's
semantic inference: the colors carry no information. -/
theorem identifiable_constScheme_iff [Countable P] (F : Generic.LanguageFamily ℕ)
    (c₀ : TerminalColoring P) :
    IdentifiableWithTerminalColors F (constScheme c₀) ↔ Angluin.SemanticallyInferrable F := by
  rw [Results.theorem_4, tellTaleCondition_constScheme_iff,
    Angluin.semanticallyInferrable_iff_conditionTwo]

/-! ## P26: the corrupted-trace chain -/

/-- Index `0` is `none` (the language `ℕ`), index `i + 1` is `some i`. -/
def chainIndex : ℕ → Option ℕ
  | 0 => none
  | i + 1 => some i

/-- The inverse of `chainIndex`. -/
def chainCode : Option ℕ → ℕ
  | none => 0
  | some m => m + 1

theorem chainIndex_chainCode (i : Option ℕ) : chainIndex (chainCode i) = i := by
  cases i <;> rfl

/-- P26's chain `ℕ, {0}, {0, 1}, …` (`ComputationalTrace.extent`) as an indexed
collection. -/
def extentFamily : Generic.LanguageFamily ℕ :=
  fun n => ComputationalTrace.extent (chainIndex n)

/-- From P26's `common_noise_obstruction`: a language-independent terminal
coloring does not identify the chain `ℕ, {0}, {0, 1}, …` (Gold's
obstruction persists when the annotation depends on the string only). -/
theorem not_identifiable_extentFamily_constScheme (c₀ : TerminalColoring P) :
    ¬ IdentifiableWithTerminalColors extentFamily (constScheme c₀) := by
  rintro ⟨A, hA⟩
  apply ComputationalTrace.common_noise_obstruction id c₀ id
    (fun xs => extentFamily (A xs))
  intro i s hs
  have hz : extentFamily (chainCode i) = ComputationalTrace.extent i := by
    show ComputationalTrace.extent (chainIndex (chainCode i)) = _
    rw [chainIndex_chainCode]
  obtain ⟨T, hT⟩ := hA (chainCode i) s (by rw [hz]; exact hs)
  refine ⟨ComputationalTrace.extent i, fun n => Iff.rfl, T, fun t ht => ?_⟩
  have h := hT t ht
  rw [hz] at h
  exact h

end GenLimit.GloballyConsistentColoring
