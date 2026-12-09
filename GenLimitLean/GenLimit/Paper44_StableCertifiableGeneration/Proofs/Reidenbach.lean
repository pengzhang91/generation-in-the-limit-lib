import GenLimit.Paper44_StableCertifiableGeneration.Proofs.Patterns

/-!
# Non-identifiability of erasing pattern languages (Reidenbach)

The last conjuncts of Theorems 3.7 and 3.8 rest on two results that the paper
cites and does not prove. The library does not formalize them; they enter
Theorems 3.7 and 3.8 as explicit hypotheses, stated in the form in which they
are proved, namely as failures of Angluin's tell-tale condition:

* `Reidenbach2006 Γ` (D. Reidenbach, *A non-learnable class of E-pattern
  languages*, Theoretical Computer Science 350(1), 2006): over a binary
  alphabet, some terminal-free E-pattern language has no finite tell-tale
  within the class of terminal-free E-pattern languages;
* `Reidenbach2008 Γ` (D. Reidenbach, *Discontinuities in pattern inference*,
  Theoretical Computer Science 397(1), 2008): over an alphabet of size 3 or 4,
  some E-pattern language has no finite tell-tale within the class of all
  E-pattern languages, variable-free patterns included.

Everything else is proved here: Angluin's direction from identification to
tell-tales gives non-identifiability, and the paper's remark that Reidenbach's
argument survives the removal of variable-free patterns holds
(`ePClass_not_identifiable_of_full`). The binary case of Theorem 3.8 follows
from `Reidenbach2006`, since `eTFP_Σ ⊆ eP_Σ`.
-/

namespace GenLimit.StableCertifiableGeneration

universe u

variable {Γ : Type u}

/-- Reidenbach's class of E-pattern languages: all nonempty patterns,
variable-free ones included (their languages are singletons). The paper's
`eP_Σ` (`ePClass`) drops the variable-free patterns. -/
def ePFullClass (Γ : Type u) : Set (Set (List Γ)) :=
  {L | ∃ p : Pattern Γ, p ≠ [] ∧ L = erasingLanguage p}

/-- The cited result of Reidenbach (2006), as a proposition: over a binary
alphabet, Angluin's tell-tale condition fails for the terminal-free E-pattern
languages. Theorem 3.7 takes it as a hypothesis. -/
def Reidenbach2006 (Γ : Type u) [Fintype Γ] : Prop :=
  Fintype.card Γ = 2 →
    ∃ L ∈ eTFPClass Γ, ∀ T : Finset (List Γ), ¬ Generic.IsFiniteTellTale (eTFPClass Γ) L T

/-- The cited result of Reidenbach (2008), as a proposition: over an alphabet
of size 3 or 4, Angluin's tell-tale condition fails for the E-pattern
languages. Theorem 3.8 takes it as a hypothesis. -/
def Reidenbach2008 (Γ : Type u) [Fintype Γ] : Prop :=
  Fintype.card Γ = 3 ∨ Fintype.card Γ = 4 →
    ∃ L ∈ ePFullClass Γ, ∀ T : Finset (List Γ), ¬ Generic.IsFiniteTellTale (ePFullClass Γ) L T

/-- A countable class of infinite languages with a member that has no finite
tell-tale is not identifiable in the limit (Angluin's direction). -/
theorem not_identifiable_of_no_tellTale {X : Type*} [Countable X] {H : Set (Set X)}
    (hH : Generic.UUS H) (hC : H.Countable) {L : Set X} (hL : L ∈ H)
    (hno : ∀ T : Finset X, ¬ Generic.IsFiniteTellTale H L T) :
    ¬ IdentifiableInLimit H := by
  intro hid
  obtain ⟨T, hT⟩ := (identifiable_iff_tellTale_iff_nonClashing hH hC).1.1 hid
  exact hno (T L) (hT L hL)

/-- Tell-tale transfer. If every member of `H` is a subsingleton or infinite,
and `L ∈ H` has no finite tell-tale relative to `H`, then `L` is infinite and
has no finite tell-tale relative to the infinite members of `H`. -/
theorem tellTale_transfer {X : Type*} {H : Set (Set X)}
    (hshape : ∀ K ∈ H, K.Subsingleton ∨ K.Infinite)
    {L : Set X} (hL : L ∈ H) (hno : ∀ T : Finset X, ¬ Generic.IsFiniteTellTale H L T) :
    L.Infinite ∧ ∀ T : Finset X, ¬ Generic.IsFiniteTellTale {K | K ∈ H ∧ K.Infinite} L T := by
  classical
  have hLinf : L.Infinite := by
    rcases hshape L hL with hs | hi
    · exfalso
      have hfin : L.Finite := hs.finite
      apply hno hfin.toFinset
      refine ⟨by simp, fun K _ hTK hKL => ?_⟩
      exact Set.Subset.antisymm hKL (by simpa using hTK)
    · exact hi
  refine ⟨hLinf, fun T hT => ?_⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := hLinf.nontrivial
  apply hno (T ∪ {x, y})
  refine ⟨?_, fun K hK hTK hKL => ?_⟩
  · intro z hz
    simp only [Finset.coe_union, Finset.coe_insert, Finset.coe_singleton, Set.mem_union,
      Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe] at hz
    rcases hz with hz | rfl | rfl
    · exact hT.1 hz
    · exact hx
    · exact hy
  · have hxK : x ∈ K := hTK (by simp)
    have hyK : y ∈ K := hTK (by simp)
    have hKinf : K.Infinite := by
      rcases hshape K hK with hs | hi
      · exact absurd (hs hxK hyK) hxy
      · exact hi
    exact hT.2 K ⟨hK, hKinf⟩ (fun z hz => hTK (by simp [hz])) hKL

theorem eraseSubst_noVar (p : Pattern Γ) (hp : ¬ p.HasVariable) (h h' : ℕ → List Γ) :
    eraseSubst h p = eraseSubst h' p := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    have hp' : ¬ Pattern.HasVariable p := fun ⟨i, hi⟩ => hp ⟨i, List.mem_cons_of_mem _ hi⟩
    rw [eraseSubst_cons, eraseSubst_cons, ih hp']
    cases x with
    | inl a => rfl
    | inr i => exact absurd ⟨i, by simp⟩ hp

theorem erasingLanguage_subsingleton (p : Pattern Γ) (hp : ¬ p.HasVariable) :
    (erasingLanguage p).Subsingleton := by
  rintro w ⟨h, rfl⟩ w' ⟨h', rfl⟩
  exact eraseSubst_noVar p hp h h'

theorem ePFullClass_shape [Nonempty Γ] :
    ∀ K ∈ ePFullClass Γ, K.Subsingleton ∨ K.Infinite := by
  rintro K ⟨p, -, rfl⟩
  by_cases hp : p.HasVariable
  · exact Or.inr (erasingLanguage_infinite hp)
  · exact Or.inl (erasingLanguage_subsingleton p hp)

/-- `eP_Σ` is exactly the infinite part of Reidenbach's class. -/
theorem ePClass_eq_infinite_part [Nonempty Γ] :
    ePClass Γ = {K | K ∈ ePFullClass Γ ∧ K.Infinite} := by
  ext K
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨⟨p, ?_, rfl⟩, erasingLanguage_infinite hp⟩
    rintro rfl
    obtain ⟨i, hi⟩ := hp
    simp at hi
  · rintro ⟨⟨p, -, rfl⟩, hinf⟩
    refine ⟨p, ?_, rfl⟩
    by_contra hp
    exact hinf (erasingLanguage_subsingleton p hp).finite

/-- The paper's remark in the proof of Theorem 3.8: if Angluin's tell-tale
condition fails for Reidenbach's full class, then `eP_Σ`, which drops the
variable-free patterns, is not identifiable in the limit. -/
theorem ePClass_not_identifiable_of_full [Fintype Γ] [Nonempty Γ]
    (hR : ∃ L ∈ ePFullClass Γ, ∀ T : Finset (List Γ),
      ¬ Generic.IsFiniteTellTale (ePFullClass Γ) L T) :
    ¬ IdentifiableInLimit (ePClass Γ) := by
  obtain ⟨L, hL, hno⟩ := hR
  obtain ⟨hLinf, hno'⟩ := tellTale_transfer ePFullClass_shape hL hno
  rw [← ePClass_eq_infinite_part] at hno'
  have hLe : L ∈ ePClass Γ := by
    rw [ePClass_eq_infinite_part]
    exact ⟨hL, hLinf⟩
  exact not_identifiable_of_no_tellTale ePClass_uus ePClass_countable hLe hno'

/-- Non-identifiability of `eTFP_Σ` over a binary alphabet, from the cited
result of Reidenbach (2006). -/
theorem eTFPClass_not_identifiable_binary (Γ : Type u) [Fintype Γ]
    (hR06 : Reidenbach2006 Γ) (hΓ : Fintype.card Γ = 2) :
    ¬ IdentifiableInLimit (eTFPClass Γ) := by
  haveI : Nonempty Γ := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨L, hL, hno⟩ := hR06 hΓ
  exact not_identifiable_of_no_tellTale eTFPClass_uus
    (ePClass_countable.mono eTFPClass_subset_ePClass) hL hno

/-- Non-identifiability of `eP_Σ` over an alphabet of size 3 or 4, from the
cited result of Reidenbach (2008). -/
theorem ePClass_not_identifiable_three_four (Γ : Type u) [Fintype Γ]
    (hR08 : Reidenbach2008 Γ) (hΓ : Fintype.card Γ = 3 ∨ Fintype.card Γ = 4) :
    ¬ IdentifiableInLimit (ePClass Γ) := by
  haveI : Nonempty Γ := Fintype.card_pos_iff.mp (by omega)
  exact ePClass_not_identifiable_of_full (hR08 hΓ)

theorem ePClass_not_identifiable (Γ : Type u) [Fintype Γ]
    (hR06 : Reidenbach2006 Γ) (hR08 : Reidenbach2008 Γ)
    (hΓ : Fintype.card Γ = 2 ∨ Fintype.card Γ = 3 ∨ Fintype.card Γ = 4) :
    ¬ IdentifiableInLimit (ePClass Γ) := by
  rcases hΓ with h | h
  · exact fun hid => eTFPClass_not_identifiable_binary Γ hR06 h
      (identifiableInLimit_mono eTFPClass_subset_ePClass hid)
  · exact ePClass_not_identifiable_three_four Γ hR08 h

end GenLimit.StableCertifiableGeneration
