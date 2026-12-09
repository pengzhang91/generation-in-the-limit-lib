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

theorem terminalProjection_inl (a : Γ) (p : Pattern Γ) :
    terminalProjection (Sum.inl a :: p) = a :: terminalProjection p := by
  simp [terminalProjection]

theorem terminalProjection_inr (i : ℕ) (p : Pattern Γ) :
    terminalProjection (Sum.inr i :: p) = terminalProjection p := by
  simp [terminalProjection]

/-- Total length of the images of the variable occurrences. -/
def vlen (h : ℕ → List Γ) (p : Pattern Γ) : ℕ :=
  (p.map (Sum.elim (fun _ => 0) (fun z => (h z).length))).sum

theorem vlen_nil (h : ℕ → List Γ) : vlen h ([] : Pattern Γ) = 0 := rfl

theorem vlen_inl (h : ℕ → List Γ) (a : Γ) (p : Pattern Γ) :
    vlen h (Sum.inl a :: p) = vlen h p := by
  simp [vlen]

theorem vlen_inr (h : ℕ → List Γ) (i : ℕ) (p : Pattern Γ) :
    vlen h (Sum.inr i :: p) = (h i).length + vlen h p := by
  simp [vlen]

theorem length_eraseSubst_eq (h : ℕ → List Γ) (p : Pattern Γ) :
    (eraseSubst h p).length = (terminalProjection p).length + vlen h p := by
  induction p with
  | nil => simp [eraseSubst_nil, terminalProjection, vlen_nil]
  | cons s p ih =>
    rcases s with a | i
    · rw [eraseSubst_cons, terminalProjection_inl, vlen_inl]
      simp [ih]; omega
    · rw [eraseSubst_cons, terminalProjection_inr, vlen_inr]
      simp [ih]; omega

theorem eraseSubst_congr {h h' : ℕ → List Γ} {p : Pattern Γ}
    (H : ∀ y, (Sum.inr y : Γ ⊕ ℕ) ∈ p → h y = h' y) : eraseSubst h p = eraseSubst h' p := by
  unfold eraseSubst
  apply List.flatMap_congr
  intro s hs
  rcases s with a | i
  · rfl
  · simpa using H i hs

theorem eraseSubst_empty (p : Pattern Γ) :
    eraseSubst (fun _ => []) p = terminalProjection p := by
  induction p with
  | nil => simp [eraseSubst_nil, terminalProjection]
  | cons s p ih =>
    rcases s with a | i
    · rw [eraseSubst_cons, terminalProjection_inl, ih]; rfl
    · rw [eraseSubst_cons, terminalProjection_inr, ih]; rfl

theorem vlen_eq_zero {h : ℕ → List Γ} {p : Pattern Γ} (H : vlen h p = 0) :
    ∀ y, (Sum.inr y : Γ ⊕ ℕ) ∈ p → h y = [] := by
  induction p with
  | nil => intro y hy; simp at hy
  | cons s p ih =>
    intro y hy
    rcases s with a | i
    · rw [vlen_inl] at H
      rcases List.mem_cons.1 hy with h1 | h1
      · simp at h1
      · exact ih H y h1
    · rw [vlen_inr] at H
      rcases List.mem_cons.1 hy with h1 | h1
      · have : i = y := by simpa using h1.symm
        subst this
        exact List.eq_nil_of_length_eq_zero (by omega)
      · exact ih (by omega) y h1

/-- Number of occurrences of the variable `z`. -/
def occ (z : ℕ) (p : Pattern Γ) : ℕ :=
  (p.map (Sum.elim (fun _ => 0) (fun y => if y = z then 1 else 0))).sum

theorem occ_nil (z : ℕ) : occ z ([] : Pattern Γ) = 0 := rfl

theorem occ_inl (z : ℕ) (a : Γ) (p : Pattern Γ) : occ z (Sum.inl a :: p) = occ z p := by
  simp [occ]

theorem occ_inr (z i : ℕ) (p : Pattern Γ) :
    occ z (Sum.inr i :: p) = (if i = z then 1 else 0) + occ z p := by
  simp [occ]

theorem occ_pos {z : ℕ} {p : Pattern Γ} (hz : (Sum.inr z : Γ ⊕ ℕ) ∈ p) : 1 ≤ occ z p := by
  induction p with
  | nil => simp at hz
  | cons s p ih =>
    rcases s with a | i
    · rw [occ_inl]
      rcases List.mem_cons.1 hz with h1 | h1
      · simp at h1
      · exact ih h1
    · rw [occ_inr]
      rcases List.mem_cons.1 hz with h1 | h1
      · have : i = z := by simpa using h1.symm
        simp [this]
      · have := ih h1
        omega

theorem vlen_split (h : ℕ → List Γ) (z : ℕ) (p : Pattern Γ) :
    vlen h p = occ z p * (h z).length + vlen (fun y => if y = z then [] else h y) p := by
  induction p with
  | nil => simp [vlen_nil, occ_nil]
  | cons s p ih =>
    rcases s with a | i
    · rw [vlen_inl, vlen_inl, occ_inl, ih]
    · rw [vlen_inr, vlen_inr, occ_inr, ih]
      by_cases hi : i = z
      · subst hi; simp [add_mul]; omega
      · simp [hi]
        omega

theorem eraseSubst_empty_of_vlen {h : ℕ → List Γ} {p : Pattern Γ} (H : vlen h p = 0) :
    eraseSubst h p = terminalProjection p := by
  rw [← eraseSubst_empty p]
  exact eraseSubst_congr fun y hy => vlen_eq_zero H y hy

theorem terminalProjection_mem (p : Pattern Γ) :
    terminalProjection p ∈ erasingLanguage p :=
  ⟨fun _ => [], eraseSubst_empty p⟩

/-- Every word of `L_E(p)` is at least as long as the terminal projection, and
only the terminal projection attains that length. -/
theorem terminalProjection_shortest {p : Pattern Γ} {w : List Γ}
    (hw : w ∈ erasingLanguage p) :
    (terminalProjection p).length ≤ w.length ∧
      (w.length = (terminalProjection p).length → w = terminalProjection p) := by
  obtain ⟨h, rfl⟩ := hw
  rw [length_eraseSubst_eq]
  refine ⟨by omega, fun H => eraseSubst_empty_of_vlen (by omega)⟩

/-- Map the variable `x` to `c^k` and erase all other variables. -/
def phi (x : ℕ) (c : Γ) (k : ℕ) (p : Pattern Γ) : List Γ :=
  eraseSubst (fun y => if y = x then List.replicate k c else []) p

theorem phi_nil (x : ℕ) (c : Γ) (k : ℕ) : phi x c k ([] : Pattern Γ) = [] := by
  simp [phi, eraseSubst_nil]

theorem phi_inl (x : ℕ) (c : Γ) (k : ℕ) (a : Γ) (p : Pattern Γ) :
    phi x c k (Sum.inl a :: p) = a :: phi x c k p := by
  simp [phi, eraseSubst_cons]

theorem phi_inr (x : ℕ) (c : Γ) (k : ℕ) (i : ℕ) (p : Pattern Γ) :
    phi x c k (Sum.inr i :: p) =
      (if i = x then List.replicate k c else []) ++ phi x c k p := by
  simp [phi, eraseSubst_cons]

theorem phi_zero (x : ℕ) (c : Γ) (p : Pattern Γ) : phi x c 0 p = terminalProjection p := by
  unfold phi
  rw [← eraseSubst_empty p]
  simp

theorem length_phi (x : ℕ) (c : Γ) (k : ℕ) (p : Pattern Γ) :
    (phi x c k p).length = (terminalProjection p).length + k * occ x p := by
  induction p with
  | nil => simp [phi_nil, terminalProjection, occ_nil]
  | cons s p ih =>
    rcases s with a | i
    · rw [phi_inl, terminalProjection_inl, occ_inl]
      simp [ih]; omega
    · rw [phi_inr, terminalProjection_inr, occ_inr]
      by_cases hi : i = x
      · simp [hi, ih, mul_add]; omega
      · simp [hi, ih]

theorem count_phi [DecidableEq Γ] (x : ℕ) (c d : Γ) (k : ℕ) (p : Pattern Γ) :
    (phi x d k p).count c =
      (terminalProjection p).count c + (if d = c then k * occ x p else 0) := by
  induction p with
  | nil => simp [phi_nil, terminalProjection, occ_nil]
  | cons s p ih =>
    rcases s with a | i
    · rw [phi_inl, terminalProjection_inl, occ_inl, List.count_cons, List.count_cons, ih]
      split_ifs <;> simp_all <;> omega
    · rw [phi_inr, terminalProjection_inr, occ_inr]
      by_cases hi : i = x
      · by_cases hd : d = c
        · subst hd
          simp [hi, ih, List.count_replicate, mul_add]; omega
        · simp [hi, hd, ih, List.count_replicate]
      · simp [hi, ih]

/-- Peeling the leading run of `c`-symbols and `x`-variables. -/
theorem phi_peel (x : ℕ) (c : Γ) [DecidableEq Γ] (p : Pattern Γ) :
    ∃ (a b : ℕ) (rest : Pattern Γ), rest.length ≤ p.length ∧
      (rest = [] ∨ ∃ y r, y ≠ c ∧ rest = Sum.inl y :: r) ∧
      ∀ k, phi x c k p = List.replicate (a + k * b) c ++ phi x c k rest := by
  induction p with
  | nil => exact ⟨0, 0, [], le_rfl, Or.inl rfl, fun k => by simp [phi_nil]⟩
  | cons s p ih =>
    obtain ⟨a, b, rest, hl, hr, hk⟩ := ih
    rcases s with d | i
    · by_cases hd : d = c
      · subst hd
        refine ⟨a + 1, b, rest, (by simp; omega), hr, fun k => ?_⟩
        have e : a + 1 + k * b = (a + k * b) + 1 := by omega
        rw [phi_inl, hk k, e, List.replicate_succ]
        simp
      · refine ⟨0, 0, Sum.inl d :: p, le_rfl, Or.inr ⟨d, p, hd, rfl⟩, fun k => by simp⟩
    · by_cases hi : i = x
      · subst hi
        refine ⟨a, b + 1, rest, (by simp; omega), hr, fun k => ?_⟩
        have e : a + k * (b + 1) = k + (a + k * b) := by rw [Nat.mul_add, Nat.mul_one]; omega
        rw [phi_inr, hk k, e, if_pos rfl, ← List.append_assoc, List.replicate_append_replicate]
      · refine ⟨a, b, rest, (by simp; omega), hr, fun k => ?_⟩
        rw [phi_inr, hk k]
        simp [hi]

theorem replicate_append_inj {c : Γ} {m m' : ℕ} {u u' : List Γ}
    (hu : u.head? ≠ some c) (hu' : u'.head? ≠ some c)
    (H : List.replicate m c ++ u = List.replicate m' c ++ u') : m = m' ∧ u = u' := by
  induction m generalizing m' with
  | zero =>
    cases m' with
    | zero => simpa using H
    | succ m' =>
      exfalso
      apply hu
      simp [List.replicate_succ] at H
      rw [H]; rfl
  | succ m ih =>
    cases m' with
    | zero =>
      exfalso
      apply hu'
      simp [List.replicate_succ] at H
      rw [← H]; rfl
    | succ m' =>
      simp [List.replicate_succ] at H
      obtain ⟨h1, h2⟩ := ih (m' := m') (by simpa using H)
      exact ⟨by omega, h2⟩

theorem phi_head {x : ℕ} {c : Γ} {rest : Pattern Γ}
    (hr : rest = [] ∨ ∃ y r, y ≠ c ∧ rest = Sum.inl y :: r) (j : ℕ) :
    (phi x c j rest).head? ≠ some c := by
  rcases hr with rfl | ⟨y, r, hy, rfl⟩
  · simp [phi_nil]
  · rw [phi_inl]; simpa using hy

/-- Key invariance: the words `phi x c k p` for `k = 0, 1` determine all of them. -/
theorem phi_invariance [DecidableEq Γ] (c : Γ) (n : ℕ) :
    ∀ (p p' : Pattern Γ) (x x' : ℕ), p.length ≤ n →
      phi x c 0 p = phi x' c 0 p' → phi x c 1 p = phi x' c 1 p' →
        ∀ k, phi x c k p = phi x' c k p' := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p p' x x' hn h0 h1 k
  obtain ⟨a, b, rest, hl, hr, hk⟩ := phi_peel x c p
  obtain ⟨a', b', rest', hl', hr', hk'⟩ := phi_peel x' c p'
  rw [hk 0, hk' 0] at h0
  rw [hk 1, hk' 1] at h1
  obtain ⟨e0, f0⟩ := replicate_append_inj (phi_head hr 0) (phi_head hr' 0) h0
  obtain ⟨e1, f1⟩ := replicate_append_inj (phi_head hr 1) (phi_head hr' 1) h1
  have hab : a = a' := by simpa using e0
  have hbb : b = b' := by simp at e1; omega
  rw [hk k, hk' k, hab, hbb]
  congr 1
  rcases hr with rfl | ⟨y, r, hy, rfl⟩
  · rcases hr' with rfl | ⟨y', r', hy', rfl⟩
    · rfl
    · rw [phi_nil, phi_inl] at f1; simp at f1
  · rcases hr' with rfl | ⟨y', r', hy', rfl⟩
    · rw [phi_nil, phi_inl] at f1; simp at f1
    · simp only [phi_inl, List.cons.injEq] at f0 f1
      obtain ⟨rfl, g0⟩ := f0
      obtain ⟨-, g1⟩ := f1
      rw [phi_inl, phi_inl, ih r.length (by simp at hl; omega) r r' x x' le_rfl g0 g1 k]

theorem same_letter [DecidableEq Γ] {p p' : Pattern Γ} {x x' : ℕ} {c c' : Γ}
    (hx : (Sum.inr x : Γ ⊕ ℕ) ∈ p) (hπ : terminalProjection p = terminalProjection p')
    (h : phi x c 1 p = phi x' c' 1 p') : c = c' := by
  by_contra hne
  have h1 := count_phi x c c 1 p
  have h2 := count_phi x' c c' 1 p'
  rw [h, hπ] at h1
  rw [if_neg (Ne.symm hne)] at h2
  rw [if_pos rfl] at h1
  have := occ_pos hx
  omega

/-! ### The order on words -/

section Order

open Classical

variable [Countable Γ]

/-- An injection of words into `ℕ`. -/
noncomputable def enc (Γ : Type u) [Countable Γ] : List Γ → ℕ :=
  Classical.choose (Countable.exists_injective_nat (List Γ))

theorem enc_injective : Function.Injective (enc Γ) :=
  Classical.choose_spec (Countable.exists_injective_nat (List Γ))

/-- Length first, then the injection. -/
noncomputable def key (w : List Γ) : ℕ ×ₗ ℕ := toLex (w.length, enc Γ w)

theorem key_injective : Function.Injective (key : List Γ → ℕ ×ₗ ℕ) := by
  intro a b h
  simp only [key, toLex_inj, Prod.mk.injEq] at h
  exact enc_injective h.2

theorem key_lt_of_length_lt {a b : List Γ} (h : a.length < b.length) : key a < key b := by
  simp [key, Prod.Lex.toLex_lt_toLex, h]

theorem length_le_of_key_le {a b : List Γ} (h : key a ≤ key b) : a.length ≤ b.length := by
  simp [key, Prod.Lex.toLex_le_toLex] at h
  omega

theorem key_wf : WellFounded (fun a b : List Γ => key a < key b) :=
  InvImage.wf key wellFounded_lt

/-- The `key`-least element of a set (junk if empty). -/
noncomputable def wmin (S : Set (List Γ)) : List Γ :=
  open Classical in if h : S.Nonempty then key_wf.min S h else []

theorem wmin_mem {S : Set (List Γ)} (h : S.Nonempty) : wmin S ∈ S := by
  unfold wmin
  rw [dif_pos h]
  exact key_wf.min_mem S h

theorem wmin_le {S : Set (List Γ)} {x : List Γ} (hx : x ∈ S) : key (wmin S) ≤ key x := by
  have h : S.Nonempty := ⟨x, hx⟩
  unfold wmin
  rw [dif_pos h]
  exact not_lt.1 (key_wf.not_lt_min S h hx)

/-- Least element. -/
noncomputable def m1 (L : Set (List Γ)) : List Γ := wmin L

/-- Second least element. -/
noncomputable def m2 (L : Set (List Γ)) : List Γ := wmin (L \ {m1 L})

theorem m1_mem {L : Set (List Γ)} (hL : L.Infinite) : m1 L ∈ L := wmin_mem hL.nonempty

theorem m1_le {L : Set (List Γ)} {x : List Γ} (hx : x ∈ L) : key (m1 L) ≤ key x := wmin_le hx

theorem m2_mem' {L : Set (List Γ)} (hL : L.Infinite) : m2 L ∈ L \ {m1 L} :=
  wmin_mem (hL.diff (Set.finite_singleton _)).nonempty

theorem m2_mem {L : Set (List Γ)} (hL : L.Infinite) : m2 L ∈ L := (m2_mem' hL).1

theorem m2_ne {L : Set (List Γ)} (hL : L.Infinite) : m2 L ≠ m1 L := by
  simpa using (m2_mem' hL).2

theorem m2_le {L : Set (List Γ)} {x : List Γ} (hx : x ∈ L) (hne : x ≠ m1 L) :
    key (m2 L) ≤ key x :=
  wmin_le (x := x) ⟨hx, by simpa using hne⟩

theorem key_m1_lt_m2 {L : Set (List Γ)} (hL : L.Infinite) : key (m1 L) < key (m2 L) :=
  lt_of_le_of_ne (m1_le (m2_mem hL)) fun h => m2_ne hL (key_injective h).symm

open Classical in
/-- The witness assignment. -/
noncomputable def ePT (L : Set (List Γ)) : Finset (List Γ) :=
  if L.Infinite then {m1 L, m2 L} else ∅

theorem ePT_eq {L : Set (List Γ)} (hL : L.Infinite) : ePT L = {m1 L, m2 L} := by
  unfold ePT
  rw [if_pos hL]

theorem pair_eq {a b a' b' : List Γ} (h1 : key a < key b) (h2 : key a' < key b')
    (h : ({a, b} : Finset (List Γ)) = {a', b'}) : a = a' ∧ b = b' := by
  classical
  have ha : a ∈ ({a', b'} : Finset (List Γ)) := h ▸ (by simp)
  have hb : b ∈ ({a', b'} : Finset (List Γ)) := h ▸ (by simp)
  have ha' : a' ∈ ({a, b} : Finset (List Γ)) := h ▸ (by simp)
  have hb' : b' ∈ ({a, b} : Finset (List Γ)) := h ▸ (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb ha' hb'
  rcases ha with rfl | rfl
  · rcases hb with rfl | rfl
    · exact absurd h1 (lt_irrefl _)
    · exact ⟨rfl, rfl⟩
  · rcases ha' with rfl | rfl
    · exact absurd h2 (lt_irrefl _)
    · exact absurd (lt_trans h1 h2) (lt_irrefl _)

theorem ePT_consistent {L L' : Set (List Γ)} (hL : L.Infinite) (hL' : L'.Infinite)
    (h1 : (↑(ePT L) : Set (List Γ)) ⊆ L') (h2 : (↑(ePT L') : Set (List Γ)) ⊆ L) :
    ePT L = ePT L' := by
  rw [ePT_eq hL] at h1 ⊢
  rw [ePT_eq hL'] at h2 ⊢
  have a1 : m1 L ∈ L' := h1 (by simp)
  have a2 : m2 L ∈ L' := h1 (by simp)
  have b1 : m1 L' ∈ L := h2 (by simp)
  have b2 : m2 L' ∈ L := h2 (by simp)
  have e1 : m1 L = m1 L' := key_injective (le_antisymm (m1_le b1) (m1_le a1))
  have e2 : m2 L = m2 L' := by
    apply key_injective
    apply le_antisymm
    · exact m2_le b2 (by rw [e1]; exact m2_ne hL')
    · exact m2_le a2 (by rw [← e1]; exact m2_ne hL)
  rw [e1, e2]

end Order

section Shape

open Classical

variable [Countable Γ] [Nonempty Γ]

theorem m1_erasing {p : Pattern Γ} (hp : p.HasVariable) :
    m1 (erasingLanguage p) = terminalProjection p := by
  have hinf := erasingLanguage_infinite hp
  apply key_injective
  apply le_antisymm
  · exact m1_le (terminalProjection_mem p)
  · obtain ⟨h1, h2⟩ := terminalProjection_shortest (m1_mem hinf)
    rcases Nat.lt_or_ge (terminalProjection p).length (m1 (erasingLanguage p)).length with h | h
    · exact (key_lt_of_length_lt h).le
    · rw [h2 (by omega)]

theorem m2_erasing {p : Pattern Γ} (hp : p.HasVariable) :
    ∃ (x : ℕ) (c : Γ), (Sum.inr x : Γ ⊕ ℕ) ∈ p ∧ m2 (erasingLanguage p) = phi x c 1 p := by
  have hinf := erasingLanguage_infinite hp
  have hm1 := m1_erasing hp
  obtain ⟨c₀⟩ := ‹Nonempty Γ›
  obtain ⟨i, hi⟩ := hp
  -- the variable with the fewest occurrences
  let V : Finset ℕ := (p.filterMap (Sum.elim (fun _ => none) some)).toFinset
  have hV : ∀ y, y ∈ V ↔ (Sum.inr y : Γ ⊕ ℕ) ∈ p := by
    intro y
    simp only [V, List.mem_toFinset, List.mem_filterMap]
    constructor
    · rintro ⟨s, hs, h⟩
      rcases s with a | z
      · simp at h
      · simp at h; subst h; exact hs
    · intro h; exact ⟨_, h, rfl⟩
  obtain ⟨x₀, hx₀, hmin⟩ := Finset.exists_min_image V (fun y => occ y p) ⟨i, (hV i).2 hi⟩
  have hx₀p := (hV x₀).1 hx₀
  have hw₀ : phi x₀ c₀ 1 p ∈ erasingLanguage p := ⟨_, rfl⟩
  have hocc₀ := occ_pos hx₀p
  have hw₀ne : phi x₀ c₀ 1 p ≠ m1 (erasingLanguage p) := by
    intro h
    have := length_phi x₀ c₀ 1 p
    rw [h, hm1] at this
    omega
  have hle := length_le_of_key_le (m2_le hw₀ hw₀ne)
  rw [length_phi] at hle
  obtain ⟨h, hh⟩ := m2_mem hinf
  have hne := m2_ne hinf
  rw [← hh, hm1] at hne
  rw [← hh] at hle
  rw [length_eraseSubst_eq] at hle
  have hv : vlen h p ≤ occ x₀ p := by omega
  have hex : ∃ z, (Sum.inr z : Γ ⊕ ℕ) ∈ p ∧ h z ≠ [] := by
    by_contra hcon
    push_neg at hcon
    apply hne
    rw [← eraseSubst_empty p]
    exact eraseSubst_congr fun y hy => hcon y hy
  obtain ⟨z, hz, hhz⟩ := hex
  have hocc : occ x₀ p ≤ occ z p := hmin z ((hV z).2 hz)
  have hlen : 1 ≤ (h z).length := List.length_pos_iff.2 hhz
  have hsplit := vlen_split h z p
  have hmul : occ z p * 1 ≤ occ z p * (h z).length := Nat.mul_le_mul_left _ hlen
  have hz1 : (h z).length = 1 := by
    by_contra hne1
    have h2 : 2 ≤ (h z).length := by omega
    have : occ z p * 2 ≤ occ z p * (h z).length := Nat.mul_le_mul_left _ h2
    have := occ_pos hz
    omega
  have hv0 : vlen (fun y => if y = z then [] else h y) p = 0 := by
    rw [hz1] at hsplit
    omega
  obtain ⟨c, hc⟩ := List.length_eq_one_iff.1 hz1
  refine ⟨z, c, hz, ?_⟩
  rw [← hh]
  unfold phi
  apply eraseSubst_congr
  intro y hy
  by_cases hyz : y = z
  · subst hyz; simp [hc]
  · have := vlen_eq_zero hv0 y hy
    simp only [hyz, if_false] at this ⊢
    exact this

end Shape

/-- Theorem 3.8, stable part. -/
theorem ePClass_stablyGeneratable [Fintype Γ] [Nonempty Γ] :
    StablyGeneratable (ePClass Γ) := by
  classical
  haveI : Countable Γ := inferInstance
  haveI : Infinite (List Γ) := infinite_list
  have huus := ePClass_uus (Γ := Γ)
  refine stablyGeneratable_of_assignment (T := ePT) ⟨?_, ?_, ?_⟩
  · intro L hL
    rw [ePT_eq (huus L hL)]
    intro w hw
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · exact m1_mem (huus L hL)
    · exact m2_mem (huus L hL)
  · intro L hL
    obtain ⟨p, hp, rfl⟩ := hL
    obtain ⟨x, c, hx, hm2⟩ := m2_erasing hp
    have hinj : Function.Injective fun k : ℕ => phi x c k p := by
      intro k k' h
      have h1 := length_phi x c k p
      have h2 := length_phi x c k' p
      simp only at h
      rw [h] at h1
      have := occ_pos hx
      have h3 : k * occ x p = k' * occ x p := by omega
      exact Nat.eq_of_mul_eq_mul_right this h3
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨k, rfl⟩ L' ⟨hL', hT⟩
    obtain ⟨p', hp', rfl⟩ := hL'
    have hinf := erasingLanguage_infinite hp
    have hinf' := erasingLanguage_infinite hp'
    rw [ePT_eq hinf', ePT_eq hinf] at hT
    obtain ⟨e1, e2⟩ := pair_eq (key_m1_lt_m2 hinf') (key_m1_lt_m2 hinf) hT
    obtain ⟨x', c', hx', hm2'⟩ := m2_erasing hp'
    rw [m1_erasing hp', m1_erasing hp] at e1
    rw [hm2', hm2] at e2
    have hcc : c = c' := same_letter hx e1.symm e2.symm
    subst hcc
    have := phi_invariance c p.length p p' x x' le_rfl
      (by rw [phi_zero, phi_zero, e1]) e2.symm k
    exact ⟨fun y => if y = x' then List.replicate k c else [], this.symm⟩
  · intro L hL L' hL' h1 h2
    exact ePT_consistent (huus L hL) (huus L' hL') h1 h2


end GenLimit.StableCertifiableGeneration
