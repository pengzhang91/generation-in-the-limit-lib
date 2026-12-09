import GenLimit.FiniteWitness
import GenLimit.FiniteWitness.Simplified
import GenLimit.FiniteWitness.Width
import GenLimit.FiniteWitness.Characterization

/-!
# Paper 41: main-results overview

This is the public results facade for Xiaoyu Li, Andi Han, Jiaojiao Jiang and
Junbin Gao, *Characterizing Language Generation in the Limit: Finite Witnesses and
a Separation-Width Hierarchy* (arXiv:2609.10525v2). Numbering follows arXiv v2.

The proofs are the authors' Lean development, imported under its original module
names in `GenLimit/FiniteWitness/`. Each result below restates one numbered claim
and points to the authors' declaration. Where one paper result has several parts,
the parts are joined with `∧`.

Conventions shared by every statement:

* A language class is a `Set (Set α)` with no countability assumption; `UUS H`
  says that every target in `H` is infinite.
* `GeneratableInLimit H` is the library's sequence-input model: one total generator
  on ordered finite histories, exhaustive positive texts with repetitions, and
  freshness against the observed inputs only.
* `HasFiniteWitnesses H` fixes one finite assignment `T` before all samples and asks
  that every nonempty active family at every finite sample have an infinite common
  intersection (the paper's condition (2.3)).
* `SeparationValue = WithTop (WithTop ℕ)` encodes `0 < 1 < ... < ω < ω + 1`;
  `omegaValue` is `ω` and `⊤` is `ω + 1`.
-/

namespace GenLimit.FiniteWitnessesSeparationWidth.Results

open GenLimit.FiniteWitness

variable {α : Type*}

/-! ## Sections 2–4: the finite-witness characterization -/

/-- Theorem 2.3. For a family of infinite languages over a countably infinite universe,
generation in the limit, set-driven generation, and the finite-witness condition are
equivalent. -/
theorem theorem_2_3 [Countable α] [Infinite α]
    (H : Generic.LanguageClass α) (hUUS : Generic.UUS H) :
    (Generic.GeneratableInLimit H ↔ SetDrivenGeneratable H) ∧
      (SetDrivenGeneratable H ↔ HasFiniteWitnesses H) :=
  Simplified.full_characterization H hUUS

/-- Theorem 3.1. One set-input function `g`, chosen from `G` before any target, locks
every infinite language on which `G` succeeds: some finite `T ⊆ L` makes `g S` a fresh
member of `L` for every finite `S` with `T ⊆ S ⊆ L`. -/
theorem theorem_3_1 [Countable α] [Infinite α] (G : Generic.Generator α) :
    ∃ g : Finset α → α, ∀ L : Set α, L.Infinite →
      (∀ stream : Generic.Stream α, Generic.Presents stream L →
        ∃ t₀, ∀ t, t₀ ≤ t → Generic.CorrectAt G L stream t) → Locks g L :=
  Simplified.universal_normalization G

/-- Corollary 3.2, executable part on `ℕ`. The explicit finite search
`executableNormalization G` locks every infinite target on which `G` succeeds.
No `Computable` predicate is proved; see the paper map. -/
theorem corollary_3_2 (G : Generic.Generator ℕ) :
    ∀ L : Set ℕ, L.Infinite →
      (∀ stream : Generic.Stream ℕ, Generic.Presents stream L →
        ∃ N, ∀ n ≥ N, Generic.CorrectAt G L stream n) →
      Locks (Simplified.executableNormalization G) L :=
  Simplified.executable_universal_normalization G

/-! ## Section 5: recovering known sufficient conditions -/

/-- Corollary 5.1. Every countable family of infinite languages satisfies the
finite-witness condition and is generatable in the limit. -/
theorem corollary_5_1 [Infinite α] {H : Set (Set α)}
    (hH : H.Countable) (hUUS : Generic.UUS H) :
    HasFiniteWitnesses H ∧ Generic.GeneratableInLimit H :=
  ⟨(countable_hasBoundedWitnesses_one hH hUUS).hasFiniteWitnesses,
    countable_ordinary hH hUUS⟩

/-- Corollary 5.3. A family covered by an increasing sequence of classes with
eventually unbounded closure satisfies the finite-witness condition and is
generatable in the limit. -/
theorem corollary_5_3 [Countable α] [Infinite α]
    {H : Set (Set α)} (K : ℕ → Set (Set α)) (hmono : Monotone K)
    (hcover : H = ⋃ n, K n) (hEUC : ∀ n, EventuallyUnboundedClosure (K n)) :
    HasFiniteWitnesses H ∧ Generic.GeneratableInLimit H :=
  ⟨increasing_euc_cover K hmono hcover hEUC,
    increasing_euc_cover_ordinary K hmono hcover hEUC⟩

/-! ## Section 6: positive separation and its width -/

/-- Proposition 6.2. A finite positive assignment satisfies (2.3) exactly when it
separates every nonempty bad subfamily; and for any fixed set-valued assignment it
suffices to test countable bad subfamilies. The paper states the second part for
positive assignments; positivity is not needed. -/
theorem proposition_6_2 [Countable α] (H : Set (Set α)) :
    (∀ T : Set α → Finset α, Valid H T ↔ Positive H T ∧ Separates H T) ∧
      (∀ P : Set α → Set α, SetSeparates H P ↔
        ∀ F : Set (Set α), F ⊆ H → F.Nonempty → F.Countable → (⋂₀ F).Finite →
          ∃ L ∈ F, ∃ K ∈ F, ¬ P L ⊆ K) :=
  ⟨valid_iff_positive_separates H, setSeparates_iff_countable H⟩

/-- Theorem 6.3. Every countable family of infinite languages has a valid singleton
assignment `T L = {p L}` with pairwise distinct points `p L`. -/
theorem theorem_6_3 [Infinite α] {H : Set (Set α)}
    (hH : H.Countable) (hUUS : Generic.UUS H) :
    ∃ p : H → α, Function.Injective p ∧
      ∃ T : Set α → Finset α, Valid H T ∧ ∀ L : H, T L = {p L} :=
  countable_singleton_witnesses hH hUUS

/-- Definition 6.4. The width satisfies the paper's three cases: it is at most `d`
exactly when a valid assignment has all sizes at most `d`; it is `ω` exactly when a
finite assignment exists but no uniform bound does; and it is `ω + 1` exactly when no
finite assignment exists. -/
theorem definition_6_4 (H : Set (Set α)) :
    (∀ d : ℕ, separationWidth H ≤ finiteValue d ↔ HasBoundedWitnesses H d) ∧
      (separationWidth H = omegaValue ↔
        HasFiniteWitnesses H ∧ ∀ d, ¬ HasBoundedWitnesses H d) ∧
      (separationWidth H = ⊤ ↔ ¬ HasFiniteWitnesses H) :=
  ⟨width_le_finite_iff H, width_eq_omega_iff H, width_eq_top_iff H⟩

/-- Corollary 6.5. A family of infinite languages is generatable in the limit exactly
when its positive separation width is at most `ω`. -/
theorem corollary_6_5 [Countable α] [Infinite α] (H : Set (Set α))
    (hUUS : Generic.UUS H) :
    Generic.GeneratableInLimit H ↔ separationWidth H ≤ omegaValue :=
  ordinary_iff_width H hUUS

/-- Proposition 6.6. Width is invariant under bijective relabeling, monotone under
passing to subfamilies, and zero exactly when the full common intersection is
infinite (with `⋂₀ ∅ = univ`). -/
theorem proposition_6_6 {β : Type*} [Infinite α] :
    (∀ (e : α ≃ β) (H : Set (Set α)),
        separationWidth (transportClass e H) = separationWidth H) ∧
      (∀ {H K : Set (Set α)}, H ⊆ K → separationWidth H ≤ separationWidth K) ∧
      (∀ H : Set (Set α), separationWidth H = finiteValue 0 ↔ (⋂₀ H).Infinite) :=
  ⟨width_transport, fun hHK => width_mono hHK, width_zero_iff⟩

/-- Remark 6.7. For a family of infinite languages, the width is the attained minimum,
over separating set-valued assignments, of the supremum of witness costs, where an
infinite witness costs `ω + 1`. -/
theorem remark_6_7 {H : Set (Set α)} (hUUS : Generic.UUS H) :
    IsLeast {w | ∃ P, IsSeparator H P ∧ assignmentCost H P = w} (separationWidth H) :=
  width_isLeast_cost hUUS

/-! ## Section 7: the complete separation-width hierarchy -/

/-- Theorem 7.1. On every countably infinite universe: (i) every countable family of
infinite languages has width at most one; (ii) every value `d ≤ ω` is the width of some
generatable family; (iii) the family of all infinite subsets has width `ω + 1`. -/
theorem theorem_7_1 [Countable α] [Infinite α] :
    (∀ H : Set (Set α), H.Countable → Generic.UUS H →
        separationWidth H ≤ finiteValue 1) ∧
      (∀ v : SeparationValue, v ≤ omegaValue →
        ∃ H : Set (Set α), Generic.UUS H ∧ Generic.GeneratableInLimit H ∧
          separationWidth H = v) ∧
      separationWidth (allInfinite α) = ⊤ := by
  refine ⟨fun H hH hUUS => (width_le_finite_iff H 1).mpr
      (countable_hasBoundedWitnesses_one hH hUUS), ?_, allInfinite_width⟩
  intro v hv
  obtain ⟨H, hUUS, hwidth⟩ := full_range (α := α) v
  exact ⟨H, hUUS, (ordinary_iff_width H hUUS).mpr (hwidth ▸ hv), hwidth⟩

/-- Lemma 7.2. Finite sets of uniformly bounded size can be captured infinitely often
by one set `D` that contains no member of a given countable family of infinite sets. -/
theorem lemma_7_2 {ι : Type*} [Countable ι]
    (d : ℕ) (U : ℕ → Finset α) (hU : ∀ n, (U n).card ≤ d) (C : ι → Set α) :
    ∃ D : Set α, {n | (↑(U n) : Set α) ⊆ D}.Infinite ∧
      ∀ i, (C i).Infinite → ¬ C i ⊆ D :=
  Simplified.bounded_capture_indexed d U hU C

/-- Proposition 7.3. The anchored class `ℋ^(k)` of (7.1)–(7.2) has width `⌈k/2⌉`
and is generatable; hence every natural number is the width of a generatable class. -/
theorem proposition_7_3 :
    (∀ k : ℕ, separationWidth (Anchored.family k) = finiteValue ((k + 1) / 2) ∧
        Generic.GeneratableInLimit (Anchored.family k)) ∧
      ∀ d : ℕ, separationWidth (Anchored.family (2 * d)) = finiteValue d := by
  refine ⟨fun k => ⟨Anchored.exact_width k, ?_⟩, Anchored.realizes_every_finite⟩
  rw [ordinary_iff_width _ (Anchored.family_uus k), Anchored.exact_width k]
  exact finiteValue_le_omega _

/-- Proposition 7.4. The two-core class `ℋ_two` of (7.4) is generatable in the limit
and has width `ω`. -/
theorem proposition_7_4 :
    Generic.GeneratableInLimit TwoCore.family ∧
      separationWidth TwoCore.family = omegaValue :=
  ⟨TwoCore.ordinary, TwoCore.exact_width⟩

/-- Proposition 7.5. The cofinite family has width one and the family of all infinite
subsets has width `ω + 1`, on every countably infinite universe. -/
theorem proposition_7_5 [Countable α] [Infinite α] :
    separationWidth (cofinite α) = finiteValue 1 ∧
      separationWidth (allInfinite α) = ⊤ :=
  ⟨cofinite_width, allInfinite_width⟩

/-! ## Section 8: why local dimensions cannot suffice -/

/-- Theorem 8.1. No invariant with values in `ℕ ∪ {∞}` both characterizes generation by
finiteness and has its infinite values supported on countable subfamilies. -/
theorem theorem_8_1 [Countable α] [Infinite α] :
    ¬ ∃ D : Set (Set α) → WithTop ℕ,
      (∀ H, Generic.UUS H → (Generic.GeneratableInLimit H ↔ D H < ⊤)) ∧
      (∀ H, Generic.UUS H → D H = ⊤ →
        ∃ K ⊆ H, K.Countable ∧ D K = ⊤) :=
  no_countably_supported_dimension

/-- Section 8, text after Theorem 8.1. For every `d`, the anchored class `ℋ^(2d+1)` has
width `d + 1` while each of its countable subfamilies has width at most one. The paper
states this for `d ≥ 1`; the case `d = 0` holds as well. The authors' declaration
`finite_level_not_countably_determined` states the existential form. -/
theorem section_8_finite_level (d : ℕ) :
    separationWidth (Anchored.family (2 * d + 1)) = finiteValue (d + 1) ∧
      ∀ K ⊆ Anchored.family (2 * d + 1), K.Countable →
        separationWidth K ≤ finiteValue 1 := by
  refine ⟨?_, fun K hK hc => (width_le_finite_iff K 1).mpr
    (countable_hasBoundedWitnesses_one hc
      (fun L hL => Anchored.family_uus _ L (hK hL)))⟩
  rw [Anchored.exact_width]
  congr 1
  omega

/-- Proposition 8.2. The cofinite class and the class of all infinite subsets have the
same traces on every finite set and the same positive closure at every finite sample,
but only the first is generatable in the limit. -/
theorem proposition_8_2 [Countable α] [Infinite α] :
    (∀ F : Finset α, finiteTraces (cofinite α) F = finiteTraces (allInfinite α) F) ∧
      (∀ S : Finset α,
        positiveClosure (cofinite α) S = positiveClosure (allInfinite α) S) ∧
      Generic.GeneratableInLimit (cofinite α) ∧
      ¬ Generic.GeneratableInLimit (allInfinite α) :=
  profiles_do_not_determine_ordinary

/-! ## Appendices -/

/-- Appendix A.1. The generator of the appendix succeeds on the single target
`{1, 2, 3, ...}`, but running it on the sorted observed set fails. -/
theorem appendix_A_1 :
    Generic.IsLimitGenerator Sorting.generator {Sorting.language} ∧
      ¬ Generic.IsLimitGenerator (ofSet Sorting.sortedOutput) {Sorting.language} :=
  Sorting.sorting_counterexample

/-- Proposition B.1. For every valid finite assignment on `ℋ_two`, the number of
`B`-points in the witness of `B ∪ {a₀, ..., a_{n-1}}` tends to infinity, and
symmetrically with the blocks interchanged. -/
theorem proposition_B_1 {T : Set TwoCore.Point → Finset TwoCore.Point}
    (hT : Valid TwoCore.family T) :
    Filter.Tendsto (fun n => (TwoCore.rightPart (T (TwoCore.rightChain n))).card)
        Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun n => (TwoCore.leftPart (T (TwoCore.leftChain n))).card)
        Filter.atTop Filter.atTop :=
  ⟨TwoCore.right_witness_tendsto hT, TwoCore.left_witness_tendsto hT⟩

/-- Proposition C.1. Optimizing the size of bad active samples over finite positive
assignments collapses to `0` for generatable families and `∞` otherwise. -/
theorem proposition_C_1 [Countable α] [Infinite α] (H : Set (Set α))
    (hUUS : Generic.UUS H) :
    (Generic.GeneratableInLimit H → paddedDimension H = 0) ∧
      (¬ Generic.GeneratableInLimit H → paddedDimension H = ⊤) :=
  padding_collapse H hUUS

/-- Proposition D.1, first sentence. The class of density-one subsets of `ℕ` is not
generatable in the limit. The second sentence, about the empty assignment, has no Lean
statement; see the paper map. -/
theorem proposition_D_1 : ¬ Generic.GeneratableInLimit densityOneClass :=
  densityOne_not_generatable

end GenLimit.FiniteWitnessesSeparationWidth.Results
