import GenLimit.Paper46_PACLearningToSample.Definitions
import Mathlib.Data.List.MinMax

/-!
# The concept classes of Sections 6.2 and 6.5

* **Blum's class** (Section 6.2, from [Blu94] with the GGM tree [GGM86]): for
  any length-doubling map `G : {0,1}ᵏ → {0,1}²ᵏ` (pseudorandomness is not
  modeled), the special strings `x_s^i`, the concepts `c_s`, the hypotheses
  `h_{s,x,b}` and the smallest-positive-index learner of Theorem 6.8.
* **The signature class** (Section 6.5): for an abstract unique signature
  scheme, the sets `V_p`, `W_{p,s}`, `L_{p,s}`, the concepts `f_{p,s}`, the
  exact uniform generator and the statistical query algorithm of the proof of
  Theorem 6.20.

The Blum definitions are computable, so the table of Example 1 is checked by
evaluation in `Probes`.
-/

namespace GenLimit.PACLearningToSample

/-! ## Blum's class (Section 6.2) -/

section Blum

variable {k : ℕ}

/-- The value of a `k`-bit string, first bit most significant (the paper's
"index `i` viewed as a bit string"). -/
def bitsVal (b : Bits k) : ℕ := ∑ i : Fin k, if b i then 2 ^ (k - 1 - i.val) else 0

/-- `G₀(u)`: the first `k` bits of `G(u)`. -/
def prgLeft (G : Bits k → Bits (2 * k)) (u : Bits k) : Bits k :=
  fun i => G u ⟨i.val, by omega⟩

/-- `G₁(u)`: the last `k` bits of `G(u)`. -/
def prgRight (G : Bits k → Bits (2 * k)) (u : Bits k) : Bits k :=
  fun i => G u ⟨k + i.val, by omega⟩

/-- The GGM tree node reached from the root `s` along a path (`false` = left
child `G₀`, `true` = right child `G₁`). -/
def ggmNode (G : Bits k → Bits (2 * k)) (s : Bits k) (path : List Bool) : Bits k :=
  path.foldl (fun u b => if b then prgRight G u else prgLeft G u) s

/-- The pseudorandom function `f_s(i) = G_{i_k}(⋯ G_{i_1}(s))` (Theorem 6.3). -/
def ggmValue (G : Bits k → Bits (2 * k)) (s i : Bits k) : Bits k :=
  ggmNode G s (List.ofFn i)

/-- The least significant (rightmost) bit of a `k`-bit string. -/
def lsb (u : Bits k) : Bool := if h : 0 < k then u ⟨k - 1, by omega⟩ else false

/-- The bits of `x_s^i` before zero padding:
`i ∘ G'_{i₁}(s) ∘ G'_{i₂}(G_{i₁}(s)) ∘ ⋯ ∘ G'_{i_k}(G_{i₁⋯i_{k−1}}(s))`, where
`G'₀ = G₁` (store the right sibling) and `G'₁ = λ` (store nothing). -/
def blumBits (G : Bits k → Bits (2 * k)) (s i : Bits k) : List Bool :=
  List.ofFn i ++
    (List.finRange k).flatMap fun t =>
      if i t then [] else List.ofFn (prgRight G (ggmNode G s ((List.ofFn i).take t.val)))

/-- Zero padding of a bit list to a word of length `n`. -/
def padWord (n : ℕ) (l : List Bool) : Word n := fun j => l.getD j.val false

/-- The special string `x_s^i ∈ {0,1}^{k(k+1)}`. -/
def blumPoint (G : Bits k → Bits (2 * k)) (s i : Bits k) : Word (k * (k + 1)) :=
  padWord (k * (k + 1)) (blumBits G s i)

/-- The label `c_s(x_s^i) = LSB(f_s(i))`. -/
def blumLabel (G : Bits k → Bits (2 * k)) (s i : Bits k) : Bool := lsb (ggmValue G s i)

/-- Blum's concept `c_s`: `c_s(x_s^i) = LSB(f_s(i))` and `c_s(x) = 0` on every
other point. -/
def blumConcept (G : Bits k → Bits (2 * k)) (s : Bits k) : Concept (Word (k * (k + 1))) :=
  fun x => decide (∃ i : Bits k, blumPoint G s i = x ∧ blumLabel G s i = true)

/-- The first `k` bits of a word of length `k(k+1)`. -/
def wordIndex (x : Word (k * (k + 1))) : Bits k :=
  fun i => x ⟨i.val, by have := i.isLt; nlinarith⟩

/-- The hypothesis `h_{s,x,b}` (p. 20). With `i` the index of `x` and `j` that
of `y`: output `0` if `j < i`; output `b` if `y = x`; output
`c_s(x_s^j) · 1[x_s^j = y]` if `j > i`. The printed description leaves the case
`j = i`, `y ≠ x` open; it is `0` here. The seed `s` is used only in the case
`j > i`, where Lemma 6.4 computes the value from `x` alone
(`blumHyp_seed_free`). -/
def blumHyp (G : Bits k → Bits (2 * k)) (s : Bits k) (x : Word (k * (k + 1))) (b : Bool) :
    Concept (Word (k * (k + 1))) := fun y =>
  if bitsVal (wordIndex y) < bitsVal (wordIndex x) then false
  else if bitsVal (wordIndex y) = bitsVal (wordIndex x) then decide (y = x) && b
  else blumLabel G s (wordIndex y) && decide (blumPoint G s (wordIndex y) = y)

/-- The learner of Observation 6.6 and Theorem 6.8: take the training point
with the smallest index `i*` and output `h_{s, x_s^{i*}, 1}` (the training
points are positive). On an empty sample, the empty concept. -/
def blumLearner (G : Bits k → Bits (2 * k)) (s : Bits k) (S : List (Word (k * (k + 1)))) :
    Concept (Word (k * (k + 1))) :=
  match S.argmin (fun x => bitsVal (wordIndex x)) with
  | none => fun _ => false
  | some x => blumHyp G s x true

end Blum

/-! ## The signature class (Section 6.5) -/

section Signature

variable {k ℓ d r : ℕ}

/-- The domain `{0,1}ⁿ ≅ {0,1}ᵏ × {0,1}^ℓ × {0,1}^d × {0,1}^{r+1}` of
Section 6.5, points written `(p, m, σ, t)`. -/
abbrev SigPoint (k ℓ d r : ℕ) := Bits k × Bits ℓ × Bits d × Bits (r + 1)

/-- The last component `0^{r+1}`. -/
def zeroTag (r : ℕ) : Bits (r + 1) := fun _ => false

/-- The last component `1 ∘ s`. -/
def oneTag {r : ℕ} (s : Bits r) : Bits (r + 1) := Fin.cons true s

/-- `x ∈ V_p`: a valid message–signature pair under `p` with tag `0^{r+1}`. -/
abbrev inV (S : UniqueSignatureScheme k ℓ d r) (p : Bits k) (x : SigPoint k ℓ d r) : Prop :=
  x.1 = p ∧ S.vrfy x.2.1 p x.2.2.1 = true ∧ x.2.2.2 = zeroTag r

/-- `x ∈ W_{p,s}`: an invalid pair under `p` with tag `1 ∘ s`, and `W_{p,s} = ∅`
when `pk(s) = p`. -/
abbrev inW (S : UniqueSignatureScheme k ℓ d r) (p : Bits k) (s : Bits r) (x : SigPoint k ℓ d r) :
    Prop :=
  S.pk s ≠ p ∧ x.1 = p ∧ S.vrfy x.2.1 p x.2.2.1 = false ∧ x.2.2.2 = oneTag s

/-- The concept `f_{p,s}` with `f_{p,s}⁻¹(1) = L_{p,s} = V_p ∪ W_{p,s}`. -/
def sigConcept (S : UniqueSignatureScheme k ℓ d r) (p : Bits k) (s : Bits r) :
    Concept (SigPoint k ℓ d r) :=
  fun x => decide (inV S p x ∨ inW S p s x)

/-- The class `C = {f_{p,s} : p ∈ {0,1}ᵏ, s ∈ {0,1}ʳ}`. -/
def sigClass (S : UniqueSignatureScheme k ℓ d r) : Set (Concept (SigPoint k ℓ d r)) :=
  Set.range fun q : Bits k × Bits r => sigConcept S q.1 q.2

/-- The set `V_p` as a finset. -/
def sigV (S : UniqueSignatureScheme k ℓ d r) (p : Bits k) : Finset (SigPoint k ℓ d r) :=
  Finset.univ.filter fun x => inV S p x

/-- The language `L_{p,s}`. -/
def sigLang (S : UniqueSignatureScheme k ℓ d r) (p : Bits k) (s : Bits r) :
    Finset (SigPoint k ℓ d r) :=
  lang (sigConcept S p s)

/-- The exact uniform generator of the proof of Theorem 6.20: if `pk(s) = p`,
sign a uniform message; otherwise draw a uniform pair `(m, σ)` and tag it by
validity. -/
noncomputable def sigSampler (S : UniqueSignatureScheme k ℓ d r) (p : Bits k) (s : Bits r) :
    PMF (SigPoint k ℓ d r) :=
  if S.pk s = p then
    (PMF.uniformOfFintype (Bits ℓ)).map fun m => (p, m, S.sign m s, zeroTag r)
  else
    (PMF.uniformOfFintype (Bits ℓ × Bits d)).map fun md =>
      if S.vrfy md.1 p md.2 then (p, md.1, md.2, zeroTag r) else (p, md.1, md.2, oneTag s)

/-! ### The statistical query algorithm of Theorem 6.20 -/

/-- Ask a list of queries, all with tolerance `τ`, and continue with the list
of answers. -/
def SQProgram.queryAll {β : Type*} :
    List (SQuery β) → ℝ → (List ℝ → SQProgram β) → SQProgram β
  | [], _, k => k []
  | q :: qs, τ, k => .query q τ fun v => SQProgram.queryAll qs τ fun vs => k (v :: vs)

/-- The indicator of a Boolean condition as a real number. -/
def ind (b : Bool) : ℝ := if b then 1 else 0

/-- `q₀(x, y) = 1{y = 1}`. -/
def sqQ0 : SQuery (SigPoint k ℓ d r) := fun _ y => ind y

/-- `q_j(x, y) = 1{y = 1, p_j = 1}`. -/
def sqQ (j : Fin k) : SQuery (SigPoint k ℓ d r) := fun x y => ind (y && x.1 j)

/-- `q₀'(x, y) = 1{y = 1, t₁ = 1}`. -/
def sqQ0' : SQuery (SigPoint k ℓ d r) := fun x y => ind (y && x.2.2.2 0)

/-- `q'_j(x, y) = 1{y = 1, t₁ = 1, t_{j+1} = 1}`. -/
def sqQ' (j : Fin r) : SQuery (SigPoint k ℓ d r) :=
  fun x y => ind (y && x.2.2.2 0 && x.2.2.2 j.succ)

/-- Read bits from answers: bit `j` is `1` iff the `j`-th answer is at least
`ε/5`. -/
noncomputable def bitsOfAnswers (m : ℕ) (ε : ℝ) (vs : List ℝ) : Bits m :=
  fun j => decide (ε / 5 ≤ vs.getD j.val 0)

/-- The concept `x ↦ 1{x ∈ V_p}`. -/
def vConcept (S : UniqueSignatureScheme k ℓ d r) (p : Bits k) : Concept (SigPoint k ℓ d r) :=
  fun x => decide (inV S p x)

/-- The SQ algorithm of the proof of Theorem 6.20 (p. 40), all queries with
tolerance `ε/10`:
1. query `q₀`; if the answer is `≤ ε/2` output `h ≡ −1`;
2. query `q₁, …, q_k` and read `p̂`;
3. query `q₀'`; if the answer is `≤ ε/2` output `1{x ∈ V_{p̂}}`;
4. query `q'₁, …, q'_r`, read `ŝ` and output `f_{p̂,ŝ}`. -/
noncomputable def sigSQProgram (S : UniqueSignatureScheme k ℓ d r) (ε : ℝ) :
    SQProgram (SigPoint k ℓ d r) :=
  .query sqQ0 (ε / 10) fun v₀ =>
    if v₀ ≤ ε / 2 then .output fun _ => false
    else SQProgram.queryAll ((List.finRange k).map sqQ) (ε / 10) fun vs =>
      let p := bitsOfAnswers k ε vs
      .query sqQ0' (ε / 10) fun v₀' =>
        if v₀' ≤ ε / 2 then .output (vConcept S p)
        else SQProgram.queryAll ((List.finRange r).map sqQ') (ε / 10) fun ws =>
          .output (sigConcept S p (bitsOfAnswers r ε ws))

end Signature

end GenLimit.PACLearningToSample
