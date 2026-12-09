import GenLimit.Paper37_GloballyConsistentColoring.Definitions

/-!
# Paper 37 proofs: the Borel structures of `[ℕ]^ω` and `Z_P`

* coordinates of `[ℕ]^ω`: the first `n` entries of the increasing enumeration,
  membership of a number, and the carrier map into Cantor space are Borel;
* the σ-algebra of the cylinders (9) is the trace of Cantor space
  (`InfSet.measurableSpace_eq_comap` in `Results.Supporting`);
* the σ-algebra of the cylinders (8) is the product σ-algebra for a countable
  palette (`seqBorel_eq_pi`);
* a map into `Z_P` is Borel as soon as every coordinate fibre is Borel;
* `T ↦ S ∪ T` is Borel, which gives Claim 5.4.
-/

namespace GenLimit.GloballyConsistentColoring

variable {P : Type}

namespace InfSet

theorem enum_strictMono (X : InfSet) : StrictMono X.enum :=
  Nat.nth_strictMono X.infinite

theorem enum_mem (X : InfSet) (i : ℕ) : X.enum i ∈ X.carrier :=
  Nat.nth_mem_of_infinite X.infinite i

open Classical in
theorem enum_count {X : InfSet} {n : ℕ} (h : n ∈ X.carrier) :
    X.enum (Nat.count (· ∈ X.carrier) n) = n :=
  Nat.nth_count (p := (· ∈ X.carrier)) h

/-- The cylinder (9) of a vector `v : Fin n → ℕ`. -/
theorem cylinder_ofFn {n : ℕ} (v : Fin n → ℕ) :
    cylinder (List.ofFn v) = {X | ∀ k : Fin n, X.enum k = v k} := by
  ext X
  simp only [cylinder, Set.mem_setOf_eq, List.length_ofFn, List.getElem_ofFn]
  exact ⟨fun h k => h k k.2, fun h i hi => h ⟨i, hi⟩⟩

theorem measurableSet_cylinder (p : List ℕ) : MeasurableSet (cylinder p) :=
  MeasurableSpace.measurableSet_generateFrom ⟨p, rfl⟩

/-- The first `n` entries of the enumeration, as a map into the countable
discrete space `Fin n → ℕ`, are Borel: their fibres are the cylinders (9). -/
theorem measurable_prefixVec (n : ℕ) :
    Measurable fun X : InfSet => fun k : Fin n => X.enum k := by
  apply measurable_to_countable'
  intro v
  have : (fun X : InfSet => fun k : Fin n => X.enum k) ⁻¹' {v} = cylinder (List.ofFn v) := by
    rw [cylinder_ofFn]
    ext X
    simp [funext_iff]
  rw [this]
  exact measurableSet_cylinder _

theorem measurable_enum (i : ℕ) : Measurable fun X : InfSet => X.enum i :=
  (measurable_pi_apply (⟨i, Nat.lt_succ_self i⟩ : Fin (i + 1))).comp (measurable_prefixVec (i + 1))

/-- `{X | n ∈ X}` is Borel: it is the countable union of the fibres of the
coordinates of the enumeration. -/
theorem measurable_mem (n : ℕ) : Measurable fun X : InfSet => n ∈ X.carrier := by
  classical
  have : (fun X : InfSet => n ∈ X.carrier) = fun X => ∃ i, X.enum i = n := by
    funext X
    apply propext
    constructor
    · intro h
      exact ⟨_, enum_count h⟩
    · rintro ⟨i, rfl⟩
      exact X.enum_mem i
  rw [this]
  exact Measurable.exists fun i => measurableSet_setOf.1 (measurable_enum i (measurableSet_singleton n))

/-- The inclusion `[ℕ]^ω → 2^ℕ` is Borel. -/
theorem measurable_carrier : Measurable InfSet.carrier :=
  measurable_set_iff.2 measurable_mem


/-! ### The trace σ-algebra -/

open Classical in
/-- The number of members of `A` below `m` is a Borel function of `A ∈ 2^ℕ`. -/
theorem measurable_count_mem (m : ℕ) : Measurable fun A : Set ℕ => Nat.count (· ∈ A) m := by
  induction m with
  | zero => simp only [Nat.count_zero]; exact measurable_const
  | succ m ih =>
    simp only [Nat.count_succ]
    have hg : Measurable fun q : ℕ × Prop => q.1 + if q.2 then 1 else 0 := Measurable.of_discrete
    exact hg.comp (ih.prodMk (measurable_set_mem m))

open Classical in
/-- A cylinder (9) is the trace on `[ℕ]^ω` of a Borel subset of Cantor space:
`x_i = p_i` iff `p_i ∈ X` and `X` has exactly `i` members below `p_i`. -/
theorem cylinder_eq_preimage (p : List ℕ) :
    cylinder p = InfSet.carrier ⁻¹'
      {A : Set ℕ | ∀ i (h : i < p.length), p[i] ∈ A ∧ Nat.count (· ∈ A) p[i] = i} := by
  ext X
  simp only [cylinder, Set.mem_preimage, Set.mem_setOf_eq]
  refine forall_congr' fun i => forall_congr' fun h => ?_
  constructor
  · intro hX
    rw [← hX]
    exact ⟨X.enum_mem i, Nat.count_nth_of_infinite (p := (· ∈ X.carrier)) X.infinite i⟩
  · rintro ⟨hmem, hcount⟩
    have := enum_count (X := X) hmem
    rw [hcount] at this
    exact this

open Classical in
theorem measurableSet_cylinder_comap (p : List ℕ) :
    @MeasurableSet _ (MeasurableSpace.comap InfSet.carrier inferInstance) (cylinder p) := by
  rw [cylinder_eq_preimage]
  refine ⟨_, ?_, rfl⟩
  refine measurableSet_setOf.2 (Measurable.forall fun i => Measurable.forall fun h => ?_)
  exact (measurable_set_mem _).and
    (measurableSet_setOf.1 ((measurable_count_mem _) (measurableSet_singleton i)))

/-- The σ-algebra of the cylinders (9) is the trace of the Borel σ-algebra of
Cantor space (Mathlib's product σ-algebra on `Set ℕ`). -/
theorem measurableSpace_eq_comap' :
    (inferInstance : MeasurableSpace InfSet) =
      MeasurableSpace.comap InfSet.carrier (inferInstance : MeasurableSpace (Set ℕ)) := by
  refine le_antisymm ?_ measurable_carrier.comap_le
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨p, rfl⟩
  exact measurableSet_cylinder_comap p

/-- The Borel subsets of `[ℕ]^ω` are the traces of the Borel subsets of
Cantor space. -/
theorem measurableSet_iff_carrier {R : Set InfSet} :
    MeasurableSet R ↔ ∃ R₀ : Set (Set ℕ), MeasurableSet R₀ ∧ InfSet.carrier ⁻¹' R₀ = R := by
  constructor
  · intro hR
    have : @MeasurableSet _ (MeasurableSpace.comap InfSet.carrier inferInstance) R := by
      rw [← measurableSpace_eq_comap']
      exact hR
    exact this
  · rintro ⟨R₀, hR₀, rfl⟩
    exact measurable_carrier hR₀

/-- A map into `[ℕ]^ω` is Borel as soon as its carrier, a map into Cantor
space, is Borel. -/
theorem measurable_of_carrier {α : Type*} [MeasurableSpace α] {f : α → InfSet}
    (h : Measurable fun a => (f a).carrier) : Measurable f := by
  intro R hR
  obtain ⟨R₀, hR₀, rfl⟩ := measurableSet_iff_carrier.1 hR
  exact h hR₀

/-- `T ↦ S ∪ T` is Borel on `[ℕ]^ω` (the map `φ` in the proof of Claim 5.4). -/
theorem measurable_unionFinset (S : Finset ℕ) : Measurable (InfSet.unionFinset S) :=
  measurable_of_carrier (measurable_set_iff.2 fun n =>
    (measurable_const (a := n ∈ (S : Set ℕ))).or (measurable_mem n))

end InfSet

/-- A map into `Z_P` is Borel if every coordinate fibre `{X | J(X)_i = p}` is
Borel (any palette). -/
theorem borelMap_of_coord {J : InfSet → ℕ → P}
    (h : ∀ i p, MeasurableSet {X | J X i = p}) : BorelMap J := by
  unfold BorelMap seqBorel
  refine measurable_generateFrom ?_
  rintro _ ⟨p, rfl⟩
  have : J ⁻¹' seqCylinder p = ⋂ i : Fin p.length, {X | J X i = p[i]} := by
    ext X
    simp only [seqCylinder, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_iInter]
    exact ⟨fun hX i => hX i i.2, fun hX i hi => hX ⟨i, hi⟩⟩
  rw [this]
  exact MeasurableSet.iInter fun i => h i _


/-! ### The σ-algebra of `Z_P` -/

/-- For a countable palette, `{z | z_i ∈ s}` is Borel in `Z_P`: a countable
union of cylinders (8). -/
theorem measurableSet_seqBorel_eval [Countable P] (i : ℕ) (s : Set P) :
    @MeasurableSet _ (seqBorel P) {z : ℕ → P | z i ∈ s} := by
  have : {z : ℕ → P | z i ∈ s} =
      ⋃ v : {v : Fin (i + 1) → P // v (Fin.last i) ∈ s}, seqCylinder (List.ofFn v.1) := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, seqCylinder, List.length_ofFn,
      List.getElem_ofFn]
    constructor
    · intro hz
      exact ⟨⟨fun k => z k, hz⟩, fun j hj => rfl⟩
    · rintro ⟨⟨v, hv⟩, hzv⟩
      rw [hzv i (Nat.lt_succ_self i)]
      exact hv
  rw [this]
  exact MeasurableSet.iUnion fun v => MeasurableSpace.measurableSet_generateFrom ⟨_, rfl⟩

/-- For a countable palette, the σ-algebra of the cylinders (8) is Mathlib's
product σ-algebra with discrete factors. -/
theorem seqBorel_eq_pi' [Countable P] :
    seqBorel P = @MeasurableSpace.pi ℕ (fun _ => P) (fun _ => ⊤) := by
  apply le_antisymm
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨p, rfl⟩
    have : seqCylinder p = ⋂ i : Fin p.length, (fun z : ℕ → P => z i) ⁻¹' {p[i]} := by
      ext z
      simp only [seqCylinder, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage,
        Set.mem_singleton_iff]
      exact ⟨fun h i => h i i.2, fun h i hi => h ⟨i, hi⟩⟩
    rw [this]
    refine @MeasurableSet.iInter _ _ (@MeasurableSpace.pi ℕ (fun _ => P) (fun _ => ⊤)) _ _ ?_
    intro i
    exact @measurable_pi_apply ℕ (fun _ => P) (fun _ => ⊤) i _ (MeasurableSpace.measurableSet_top)
  · refine iSup_le fun i => ?_
    rw [MeasurableSpace.comap_le_iff_le_map]
    intro s _
    exact measurableSet_seqBorel_eval i s

/-- A coordinate fibre of a Borel map with a countable palette is Borel. -/
theorem BorelMap.measurableSet_coord [Countable P] {J : InfSet → ℕ → P} (hJ : BorelMap J)
    (i : ℕ) (p : P) : MeasurableSet {X | J X i = p} :=
  hJ (measurableSet_seqBorel_eval i {p})

/-- Claim 5.4 (p. 20). -/
theorem claim_5_4' [Countable P] (J : InfSet → ℕ → P) (hJ : BorelMap J) (S : Finset ℕ)
    (m : ℕ) (p : P) :
    MeasurableSet {T : InfSet | J (InfSet.unionFinset S T) m = p} :=
  InfSet.measurable_unionFinset S (hJ.measurableSet_coord m p)

end GenLimit.GloballyConsistentColoring
