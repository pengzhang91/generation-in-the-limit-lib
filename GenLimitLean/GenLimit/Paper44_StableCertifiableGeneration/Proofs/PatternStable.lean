import GenLimit.Paper44_StableCertifiableGeneration.Proofs.Patterns
import GenLimit.Paper44_StableCertifiableGeneration.Proofs.StableWitness

/-!
# Theorem 3.8: `eP_Σ` is stably generatable

Fix a well-order on `Σ*` in which shorter words come first. For
`L = L_E(α)`, let `s_L` and `w_L` be the two least words of `L` and
`T_L = {s_L, w_L}`.

* Condition (2) holds by minimality.
* `s_L` is the terminal projection of `α` (erase every variable), the unique
  shortest word. With `r = min_x |α|_x`, every other word has length at
  least `|s_L| + r`, and the words of exactly that length map one variable
  `x` with `|α|_x = r` to a single letter `c` and erase the others; so `w_L`
  is `s_L` with `r` copies of one letter `c` inserted.
* Mapping that `x` to `c^k` gives a word `b_k(s_L, w_L)` that depends only on
  `(s_L, w_L)`: its letters other than `c` are those of `s_L`, and its
  `c`-blocks have lengths `q_i + k d_i` where `q_i`, `q_i + d_i` are the
  block lengths of `s_L` and `w_L`. Hence every `L'` with `T_{L'} = T_L`
  contains the infinite set `{b_k(s_L, w_L)}` (condition (1)).

The order used here is length first, then an arbitrary injection of `Σ*`
into `ℕ`; the paper's shortlex order is one instance, and the proof only
uses that lengths come first.
-/

namespace GenLimit.StableCertifiableGeneration

universe u

variable {Γ : Type u}

/-- The terminal projection of a pattern (erase every variable). -/
def terminalProjection (p : Pattern Γ) : List Γ :=
  p.filterMap fun s => Sum.elim some (fun _ => none) s

theorem terminalProjection_mem (p : Pattern Γ) :
    terminalProjection p ∈ erasingLanguage p := by
  sorry

/-- Every word of `L_E(p)` is at least as long as the terminal projection, and
only the terminal projection attains that length. -/
theorem terminalProjection_shortest {p : Pattern Γ} {w : List Γ}
    (hw : w ∈ erasingLanguage p) :
    (terminalProjection p).length ≤ w.length ∧
      (w.length = (terminalProjection p).length → w = terminalProjection p) := by
  sorry

/-- Theorem 3.8, stable part. -/
theorem ePClass_stablyGeneratable [Fintype Γ] [Nonempty Γ] :
    StablyGeneratable (ePClass Γ) := by
  sorry

end GenLimit.StableCertifiableGeneration
