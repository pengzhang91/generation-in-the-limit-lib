import GenLimit.Paper46_PACLearningToSample.Definitions

/-!
# Algorithm 2 (densifier from ERM and intersection oracles) and the data of Algorithm 3

The algorithms are written as programs that see the concept class only
through the oracles: they take arbitrary oracle implementations as arguments,
and the theorems quantify over all implementations meeting the
specifications of Definitions 9–11. The output is the list `h⁰, …, hⁱ`; the
returned hypothesis is its intersection `interLang`.

* `algorithm2Printed` transcribes Algorithm 2 (p. 26) literally: round `i`
  draws artificial negatives from `⋂_{j<i} hʲ` *before* any mass estimate, so
  round 1 runs even when `h⁰` is already small. On a one-dimensional class it
  fails (`algorithm2_printed_counterexample` in `Results.Supporting`); the
  printed algorithm also leaves the output open when the loop ends without
  returning (here it returns the current list).
* `algorithm2` is the corrected order used for Theorem 6.12: estimate the mass
  of `⋂_{j≤i} hʲ` first, stop if it is small, and only then draw negatives.
  It makes at most `n + 1` ERM calls, at most `n` counting calls and at most
  `n` batches of `N⁻` generation calls, all on intersections of at most `n`
  concepts.

Sample sizes are the ceilings of the printed real values, logarithms are
natural, and a generation failure is replaced by a fixed point `x₀` (the
convention stated after Definition 11).
-/

namespace GenLimit.PACLearningToSample

open GenLimit.DiscreteIID
open scoped ENNReal NNReal

noncomputable section

universe u

variable {α : Type u}

/-- The three oracles of Theorem 6.12 (Definitions 9, 10 and 11). -/
structure DensifierOracles (α : Type u) where
  /-- The ERM oracle. -/
  erm : List (α × Bool) → Concept α
  /-- The approximate uniform generator for intersections (`none` = failure). -/
  gen : List (Concept α) → ℝ → PMF (Option α)
  /-- The approximate counter for intersections: concepts, accuracy, confidence. -/
  count : List (Concept α) → ℝ → ℝ → PMF ℝ

/-- `N⁺ = ⌈((n + 1)/ε) log(4|C|/δ)⌉`. -/
def alg2NPlus (n sizeC : ℕ) (ε δ : ℝ) : ℕ :=
  ⌈((n + 1 : ℝ) / ε) * Real.log (4 * sizeC / δ)⌉₊

/-- `N⁻ = ⌈2 log(8n|C|/δ)⌉`. -/
def alg2NMinus (n sizeC : ℕ) (δ : ℝ) : ℕ :=
  ⌈2 * Real.log (8 * n * sizeC / δ)⌉₊

/-- `γ = δ/(64 n N⁻)`, as in Algorithm 2. With `N⁻` rounded up this is at most
the `γ = δ/(128 n log(8n|C|/δ))` printed in Theorem 6.12. -/
def alg2Gamma (n sizeC : ℕ) (δ : ℝ) : ℝ := δ / (64 * n * alg2NMinus n sizeC δ)

/-- A draw from the generation oracle with a failure replaced by `x₀`. -/
def genDraw (O : DensifierOracles α) (x₀ : α) (hs : List (Concept α)) (δ : ℝ) : PMF α :=
  (O.gen hs δ).map fun o => o.getD x₀

/-- Label every point of a list by `b`. -/
def labelAll (b : Bool) (xs : List α) : List (α × Bool) := xs.map fun x => (x, b)

/-- The rounds of the corrected Algorithm 2. With `hs = [h⁰, …, hⁱ]` and `r`
rounds left: estimate the mass of `⋂ hs` with accuracy `ε` and confidence
`δ/(4n)`; stop if the estimate is at most `α̂/(γ(1+ε)²)`; otherwise draw `N⁻`
artificial negatives from `⋂ hs` (generation accuracy `δ/(8nN⁻)`), call ERM on
the positives and these negatives, and continue. After the last round the
list is returned without a further estimate. -/
def alg2Rounds (O : DensifierOracles α) (x₀ : α) (n sizeC : ℕ) (ε δ αhat : ℝ)
    (Spos : List α) : ℕ → List (Concept α) → PMF (List (Concept α))
  | 0, hs => PMF.pure hs
  | r + 1, hs =>
    (O.count hs ε (δ / (4 * n))).bind fun a =>
      if a ≤ αhat / (alg2Gamma n sizeC δ * (1 + ε) ^ 2) then PMF.pure hs
      else
        (samples (genDraw O x₀ hs (δ / (8 * n * alg2NMinus n sizeC δ)))
            (alg2NMinus n sizeC δ)).bind fun Sneg =>
          alg2Rounds O x₀ n sizeC ε δ αhat Spos r
            (hs ++ [O.erm (labelAll true Spos ++ labelAll false Sneg)])

/-- The corrected Algorithm 2: `N⁺` positive samples from the target sampler
`P = U⁺_{L*}`, `h⁰ = ERM(positives)`, then at most `n` rounds. -/
def algorithm2 (O : DensifierOracles α) (x₀ : α) (P : PMF α) (n sizeC : ℕ) (ε δ αhat : ℝ) :
    PMF (List (Concept α)) :=
  (samples P (alg2NPlus n sizeC ε δ)).bind fun Spos =>
    alg2Rounds O x₀ n sizeC ε δ αhat Spos n [O.erm (labelAll true Spos)]

/-- The rounds of Algorithm 2 as printed (p. 26): draw negatives from
`⋂_{j<i} hʲ`, call ERM, then estimate the mass of `⋂_{j≤i} hʲ` and return if it
is small. -/
def alg2PrintedRounds (O : DensifierOracles α) (x₀ : α) (n sizeC : ℕ) (ε δ αhat : ℝ)
    (Spos : List α) : ℕ → List (Concept α) → PMF (List (Concept α))
  | 0, hs => PMF.pure hs
  | r + 1, hs =>
    (samples (genDraw O x₀ hs (δ / (8 * n * alg2NMinus n sizeC δ)))
        (alg2NMinus n sizeC δ)).bind fun Sneg =>
      (O.count (hs ++ [O.erm (labelAll true Spos ++ labelAll false Sneg)]) ε
          (δ / (4 * n))).bind fun a =>
        if a ≤ αhat / (alg2Gamma n sizeC δ * (1 + ε) ^ 2) then
          PMF.pure (hs ++ [O.erm (labelAll true Spos ++ labelAll false Sneg)])
        else
          alg2PrintedRounds O x₀ n sizeC ε δ αhat Spos r
            (hs ++ [O.erm (labelAll true Spos ++ labelAll false Sneg)])

/-- Algorithm 2 as printed (p. 26). -/
def algorithm2Printed (O : DensifierOracles α) (x₀ : α) (P : PMF α) (n sizeC : ℕ)
    (ε δ αhat : ℝ) : PMF (List (Concept α)) :=
  (samples P (alg2NPlus n sizeC ε δ)).bind fun Spos =>
    alg2PrintedRounds O x₀ n sizeC ε δ αhat Spos n [O.erm (labelAll true Spos)]

/-! ## The two data distributions of Lemma 6.18 (Algorithm 3) -/

/-- The mixture `w·P + (1 − w)·Q`. -/
def mixture (w : ℝ≥0) (hw : w ≤ 1) (P Q : PMF α) : PMF α :=
  (PMF.bernoulli w hw).bind fun b => if b then P else Q

/-- The data Algorithm 3 feeds to the learner: `N⁺ ∼ Bin(N₀, w)`,
`N⁻ ∼ Bin(N₀ − N⁺, p)`, then `N⁺` positives from `U⁺_{L*}` and `N⁻`
artificial negatives from `Dgen`, as a multiset of labeled examples. -/
def simulatedData [Inhabited α] (Lstar : Finset α) (Dgen : PMF α) (w p : ℝ≥0) (hw : w ≤ 1)
    (hp : p ≤ 1) (N₀ : ℕ) : PMF (Multiset (α × Bool)) :=
  (PMF.binomial w hw N₀).bind fun Np =>
    (PMF.binomial p hp (N₀ - (Np : ℕ))).bind fun Nm =>
      (samples (uniformOn Lstar) (Np : ℕ)).bind fun xp =>
        (samples Dgen (Nm : ℕ)).map fun xm =>
          ((labelAll true xp ++ labelAll false xm : List (α × Bool)) : Multiset (α × Bool))

/-- The ideal input `F_p({(xᵢ, L*(xᵢ))}_{i ≤ N₀})` with
`xᵢ ∼ w U⁺_{L*} + (1 − w) U⁺_g` i.i.d. -/
def filteredData [Inhabited α] [DecidableEq α] (Lstar g : Finset α) (w p : ℝ≥0) (hw : w ≤ 1)
    (hp : p ≤ 1) (N₀ : ℕ) : PMF (Multiset (α × Bool)) :=
  (samples (mixture w hw (uniformOn Lstar) (uniformOn g)) N₀).bind fun xs =>
    negFilter p hp (xs.map fun x => (x, decide (x ∈ Lstar)))

end

end GenLimit.PACLearningToSample
