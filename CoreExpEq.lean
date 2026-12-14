import CoreExp

/-!
# The copy expansion `Σ'`: exact correspondence with the core

A solution of `Σ'` (`CoreExp`) with the bits `B` is the same as a solution of the core tests with
the bits `B`, and the outputs are read at the copies `xSig`, `ySig`.

* `lift C z β`: the expanded assignment `a ↦ val z β (sig C a)` of a core assignment (every copy
  of `k` gets `z k`, every copy of bit `j` gets `β j` as `0`/`1`);
* `readZ C u`: the core assignment read off from `u`, the value at the first copy of `k`
  (`0` for a variable with no copy);
* `outS C`: the outputs of `Σ'`, the pairs `(xSig C p, ySig C p)` with the angle of output `p`, so
  that `clipSum (outS C) u` is the clip sum read at the copies.

Main statements:

* `complete`: a core solution lifts to a solution of `Σ'` with the same clip sum;
* `sound`: a solution of `Σ'` gives a core solution `readZ C u`, with `u (xSig C p)` and
  `u (ySig C p)` the coordinates of output `p` and the same clip sum;
* `exact_iff`: the solvability of `Σ'` with the bits `B` (inside the unit box) is the
  solvability of the core tests with the bits `B`;
* `yes_iff`: the core question in terms of `Σ'` and `outS`.
-/

namespace Hull.Core.Expand

open Hull.Core

variable {C : Instance}

/-! ## Evaluation of the rows -/

theorem Row.eval_mk (ro : Role) (ts : List (ℕ × ℤ)) (k : ℤ) (u : ℕ → ℝ) :
    Row.eval ⟨ro, ts, k⟩ u = ((ts.map fun t => (t.2 : ℝ) * u t.1).sum + k) / ro.den := rfl

theorem sum_div_den (l : List (ℕ × ℤ)) (u : ℕ → ℝ) (d : ℝ) :
    (l.map fun t => (t.2 : ℝ) * u t.1).sum / d = (l.map fun t => ((t.2 : ℝ) / d) * u t.1).sum := by
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons, List.sum_cons, ← ih]
    ring

/-- The rational form of a row. -/
theorem Row.eval_eq_coef (r : Row) (u : ℕ → ℝ) :
    r.eval u = (r.coef.map fun t => (t.2 : ℝ) * u t.1).sum + (r.cst : ℝ) := by
  rw [Row.eval, Row.lhs, Row.coef, Row.cst, add_div, sum_div_den, List.map_map]
  congr 1
  · refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    simp
  · simp

theorem sum_half (l : List (Var × ℤ)) (w : Var → ℝ) :
    (l.map fun t => ((t.2 : ℝ) / 2) * w t.1).sum = (l.map fun t => (t.2 : ℝ) * w t.1).sum / 2 := by
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

theorem evalT_eq (T : Test) (z : ℕ → ℝ) (β : ℕ → Bool) :
    evalT T z β = ((T.1.map fun t => (t.2 : ℝ) * val z β t.1).sum + T.2) / 2 := by
  rw [evalT, sum_half, add_div]

theorem copyTerms_sum (ws : List (Var × ℤ)) (o : ℕ) {u : ℕ → ℝ} {w : Var → ℝ}
    (h : ∀ l v, (ws.map Prod.fst)[l]? = some v → u (o + l) = w v) :
    ((copyTerms ws o).map fun t => (t.2 : ℝ) * u t.1).sum =
      (ws.map fun t => (t.2 : ℝ) * w t.1).sum := by
  induction ws generalizing o with
  | nil => rfl
  | cons x ws ih =>
    have h0 : u o = w x.1 := by simpa using h 0 x.1 (by simp)
    have h1 := ih (o + 1) fun l v hv => by
      rw [show o + 1 + l = o + (l + 1) by ring]
      exact h (l + 1) v (by simpa using hv)
    simp only [copyTerms, List.map_cons, List.sum_cons, h0, h1]

/-- The values of the use rows are the values of the core tests. -/
theorem useAux_eval (Ts : List Test) (t o : ℕ) {u z : ℕ → ℝ} {β : ℕ → Bool}
    (h : ∀ l v, (Ts.flatMap fun T => T.1.map Prod.fst)[l]? = some v → u (o + l) = val z β v) :
    (useAux Ts t o).map (fun r => r.eval u) = Ts.map fun T => evalT T z β := by
  induction Ts generalizing t o with
  | nil => rfl
  | cons T Ts ih =>
    simp only [List.flatMap_cons] at h
    have h0 : ∀ l v, (T.1.map Prod.fst)[l]? = some v → u (o + l) = val z β v := by
      intro l v hv
      have hl : l < (T.1.map Prod.fst).length := by
        by_contra hl
        rw [List.getElem?_eq_none (by omega)] at hv
        exact absurd hv (by simp)
      exact h l v (by rw [List.getElem?_append_left hl]; exact hv)
    have h1 : ∀ l v, (Ts.flatMap fun T => T.1.map Prod.fst)[l]? = some v →
        u (o + T.1.length + l) = val z β v := by
      intro l v hv
      have := h (T.1.length + l) v (by
        rw [List.getElem?_append_right (by simp), List.length_map,
          Nat.add_sub_cancel_left]
        exact hv)
      rwa [← add_assoc] at this
    simp only [useAux, List.map_cons, ih (t + 1) (o + T.1.length) h1, Row.eval_mk, Role.den,
      Nat.cast_ofNat, evalT_eq, copyTerms_sum T.1 o h0]

/-! ## Agreement with a core assignment -/

/-- `u` agrees with the core assignment `z, β` on all signals. -/
def Agree (C : Instance) (u z : ℕ → ℝ) (β : ℕ → Bool) : Prop :=
  ∀ a < nS C, u a = val z β (sig C a)

theorem Agree.useRows_eval {u z : ℕ → ℝ} {β : ℕ → Bool} (h : Agree C u z β) :
    (useRows C).map (fun r => r.eval u) = C.1.map fun T => evalT T z β := by
  refine useAux_eval C.1 0 0 fun l v hv => ?_
  have hl : l < nT C := by
    by_contra hl
    rw [nT] at hl
    rw [← termVars, List.getElem?_eq_none (by omega)] at hv
    exact absurd hv (by simp)
  rw [zero_add, h l (hl.trans_le nT_le), sig_of_get (by rw [sig_term hl]; exact hv)]

/-- Under agreement, the use rows hold iff the core tests hold. -/
theorem Agree.use_iff {u z : ℕ → ℝ} {β : ℕ → Bool} (h : Agree C u z β) :
    (∀ r ∈ useRows C, r.eval u ≤ 0) ↔ ∀ T ∈ C.1, evalT T z β ≤ 0 := by
  have e := h.useRows_eval
  constructor
  · intro H T hT
    have : evalT T z β ∈ (useRows C).map (fun r => r.eval u) := by
      rw [e]; exact List.mem_map_of_mem hT
    obtain ⟨r, hr, hr'⟩ := List.mem_map.mp this
    rw [← hr']
    exact H r hr
  · intro H r hr
    have : r.eval u ∈ C.1.map fun T => evalT T z β := by
      rw [← e]; exact List.mem_map_of_mem hr
    obtain ⟨T, hT, hT'⟩ := List.mem_map.mp this
    rw [← hT']
    exact H T hT

/-! ## Outputs -/

/-- The outputs of `Σ'` with the first copy at `b`. -/
def outAux : List Out → ℕ → List Out
  | [], _ => []
  | o :: os, b => (b, b + 1, o.2.2) :: outAux os (b + 2)

/-- The outputs of `Σ'`: the copies `xSig C p`, `ySig C p` and the angle of output `p`. -/
def outS (C : Instance) : List Out := outAux C.2.1 (nT C)

theorem outAux_get (O : List Out) (b p : ℕ) :
    (outAux O b)[p]? = O[p]?.map fun o => (b + 2 * p, b + 2 * p + 1, o.2.2) := by
  induction O generalizing b p with
  | nil => rfl
  | cons o O ih =>
    cases p with
    | zero => simp [outAux]
    | succ p =>
      simp only [outAux, List.getElem?_cons_succ, ih]
      congr 1
      funext o'
      congr 1 <;> ring_nf

theorem outS_get (p : ℕ) :
    (outS C)[p]? = C.2.1[p]?.map fun o => (xSig C p, ySig C p, o.2.2) := by
  rw [outS, outAux_get]
  rfl

theorem outS_length : (outS C).length = nO C := by
  have key : ∀ (O : List Out) b, (outAux O b).length = O.length := by
    intro O
    induction O with
    | nil => intro b; rfl
    | cons o O ih => intro b; simp [outAux, ih]
  exact key _ _

theorem outAux_clip (O : List Out) (b : ℕ) {u z : ℕ → ℝ} {β : ℕ → Bool}
    (h : ∀ l v, (O.flatMap fun o => [Var.re o.1, Var.re o.2.1])[l]? = some v →
      u (b + l) = val z β v) :
    clipSum (outAux O b) u = clipSum O z := by
  induction O generalizing b with
  | nil => rfl
  | cons o O ih =>
    have hx : u b = z o.1 := by simpa [val] using h 0 (Var.re o.1) (by simp)
    have hy : u (b + 1) = z o.2.1 := by simpa [val] using h 1 (Var.re o.2.1) (by simp)
    have ht := ih (b + 2) fun l v hv => by
      have := h (l + 2) v (by simpa using hv)
      rwa [show b + (l + 2) = b + 2 + l by ring] at this
    simp only [outAux, clipSum, List.map_cons, List.sum_cons] at ht ⊢
    rw [hx, hy, ht]

/-- Under agreement, the clip sum read at the copies is the clip sum of the core. -/
theorem Agree.clipSum_eq {u z : ℕ → ℝ} {β : ℕ → Bool} (h : Agree C u z β) :
    clipSum (outS C) u = clipSum C.2.1 z := by
  refine outAux_clip (β := β) C.2.1 (nT C) fun l v hv => ?_
  have hl : l < (outVars C).length := by
    by_contra hl
    rw [← outVars, List.getElem?_eq_none (by omega)] at hv
    exact absurd hv (by simp)
  have hs : (sigVars C)[nT C + l]? = some v := by
    rw [sigVars, List.getElem?_append_right (by unfold nT; omega),
      show nT C + l - (termVars C).length = l by unfold nT; omega,
      List.getElem?_append_left hl]
    exact hv
  have hlt : nT C + l < nS C := by
    by_contra hn
    rw [List.getElem?_eq_none (by unfold nS at hn; omega)] at hs
    exact absurd hs (by simp)
  rw [h _ hlt, sig_of_get hs]

/-! ## Lifting a core assignment -/

/-- The expanded assignment of a core assignment: every copy gets the value of its variable. -/
noncomputable def lift (C : Instance) (z : ℕ → ℝ) (β : ℕ → Bool) (a : ℕ) : ℝ :=
  val z β (sig C a)

theorem agree_lift (z : ℕ → ℝ) (β : ℕ → Bool) : Agree C (lift C z β) z β := fun _ _ => rfl

theorem abs_val_le {z : ℕ → ℝ} (hz : ∀ k, |z k| ≤ 1) (β : ℕ → Bool) (v : Var) :
    |val z β v| ≤ 1 := by
  cases v with
  | re k => exact hz k
  | bit j => by_cases hb : β j <;> simp [val, hb]

theorem abs_lift_le {z : ℕ → ℝ} (hz : ∀ k, |z k| ≤ 1) (β : ℕ → Bool) (a : ℕ) :
    |lift C z β a| ≤ 1 :=
  abs_val_le hz β _

theorem lift_xSig (z : ℕ → ℝ) (β : ℕ → Bool) {p : ℕ} (hp : p < nO C) :
    lift C z β (xSig C p) = z (C.2.1[p]'hp).1 := by
  rw [lift, sig_xSig hp]
  rfl

theorem lift_ySig (z : ℕ → ℝ) (β : ℕ → Bool) {p : ℕ} (hp : p < nO C) :
    lift C z β (ySig C p) = z (C.2.1[p]'hp).2.1 := by
  rw [lift, sig_ySig hp]
  rfl

/-! ## Membership in the rows -/

theorem mem_rows_use {B : ℕ → Bool} {r : Row} (hr : r ∈ useRows C) : r ∈ rows C B := by
  simp [rows, fixedRows, hr]

theorem mem_rows_chain {B : ℕ → Bool} {a b : ℕ} (h : next C a = some b) {r : Row}
    (hr : r ∈ chainPair C a) : r ∈ rows C B := by
  have := (next_eq_some.mp h)
  simp only [rows, fixedRows, chainRows, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inl (Or.inl (Or.inr ⟨a, by omega, hr⟩))

theorem mem_rows_box {B : ℕ → Bool} {a : ℕ} (ha : a < nS C) {r : Row} (hr : r ∈ boxPair a) :
    r ∈ rows C B := by
  simp only [rows, fixedRows, boxRows, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inl (Or.inr ⟨a, ha, hr⟩)

theorem mem_rows_bit {B : ℕ → Bool} {i : ℕ} (hi : i < nB C) {r : Row}
    (hr : r ∈ bitPair (bBase C + i) (bitAt C i) (B (bitAt C i))) : r ∈ rows C B := by
  simp only [rows, bitRows, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inr ⟨i, hi, hr⟩

/-- The rows of `Σ'`, by family. -/
theorem mem_rows {B : ℕ → Bool} {r : Row} :
    r ∈ rows C B ↔ r ∈ useRows C ∨ (∃ a b, next C a = some b ∧ r ∈ chainPair C a) ∨
      (∃ a < nS C, r ∈ boxPair a) ∨
      ∃ i < nB C, r ∈ bitPair (bBase C + i) (bitAt C i) (B (bitAt C i)) := by
  constructor
  · intro hr
    simp only [rows, fixedRows, chainRows, boxRows, bitRows, List.mem_append, List.mem_flatMap,
      List.mem_range] at hr
    rcases hr with ((hr | ⟨a, -, hr⟩) | ⟨a, ha, hr⟩) | ⟨i, hi, hr⟩
    · exact Or.inl hr
    · cases h : next C a with
      | none => simp [chainPair_none h] at hr
      | some b => exact Or.inr (Or.inl ⟨a, b, h, hr⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨a, ha, hr⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi, hr⟩))
  · rintro (hr | ⟨a, b, h, hr⟩ | ⟨a, ha, hr⟩ | ⟨i, hi, hr⟩)
    · exact mem_rows_use hr
    · exact mem_rows_chain h hr
    · exact mem_rows_box ha hr
    · exact mem_rows_bit hi hr

/-! ## Completeness: a core solution lifts -/

theorem lift_sol {z : ℕ → ℝ} {B : ℕ → Bool} (hz : ∀ k, |z k| ≤ 1)
    (hT : ∀ T ∈ C.1, evalT T z B ≤ 0) : Sol C B (lift C z B) := by
  intro r hr
  rcases mem_rows.mp hr with hr | ⟨a, b, h, hr⟩ | ⟨a, -, hr⟩ | ⟨i, hi, hr⟩
  · exact (agree_lift z B).use_iff.mpr hT r hr
  · have hs : lift C z B b = lift C z B a := by
      rw [lift, lift, (next_eq_some.mp h).2.2.1]
    rw [chainPair_some h] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp [Row.eval_mk, Role.den, hs]
  · have := abs_le.mp (abs_lift_le hz B (C := C) a)
    simp only [boxPair, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp [Row.eval_mk, Role.den] <;> linarith
  · have hv : lift C z B (bBase C + i) = bitVal (B (bitAt C i)) := by
      rw [lift, sig_bit hi, val, bitVal]
      split <;> simp
    simp only [bitPair, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp [Row.eval_mk, Role.den, hv]

/-! ## Soundness: a solution of `Σ'` is a core solution -/

/-- The first copy of the real variable `k` (`nS C` if there is none). -/
def firstCopy (C : Instance) (k : ℕ) : ℕ := (sigVars C).idxOf (.re k)

/-- The core assignment read off from `u`: the value at the first copy, `0` if there is none. -/
noncomputable def readZ (C : Instance) (u : ℕ → ℝ) (k : ℕ) : ℝ :=
  if firstCopy C k < nS C then u (firstCopy C k) else 0

variable {B : ℕ → Bool} {u : ℕ → ℝ}

theorem Sol.box (h : Sol C B u) {a : ℕ} (ha : a < nS C) : |u a| ≤ 1 := by
  have h1 := h _ (mem_rows_box ha (List.mem_cons_self ..))
  have h2 := h _ (mem_rows_box ha (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  simp only [Row.eval_mk, Role.den] at h1 h2
  simp at h1 h2
  rw [abs_le]
  constructor <;> linarith

theorem Sol.chain (h : Sol C B u) {a b : ℕ} (hn : next C a = some b) : u a = u b := by
  have h1 := h _ (mem_rows_chain hn (by rw [chainPair_some hn]; exact List.mem_cons_self ..))
  have h2 := h _ (mem_rows_chain hn (by
    rw [chainPair_some hn]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  simp only [Row.eval_mk, Role.den] at h1 h2
  simp at h1 h2
  linarith

theorem Sol.copies_eq_aux (h : Sol C B u) (d : ℕ) :
    ∀ a b, b = a + d → a < b → b < nS C → sig C b = sig C a → u a = u b := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro a b hd hab hb hs
    obtain ⟨c, hc, hcb⟩ := next_exists hab hb hs
    rw [h.chain hc]
    rcases Nat.lt_or_eq_of_le hcb with hlt | rfl
    · obtain ⟨hac, -, hsc, -⟩ := next_eq_some.mp hc
      exact ih (b - c) (by omega) c b (by omega) hlt hb (hs.trans hsc.symm)
    · rfl

/-- All copies of a variable carry the same value. -/
theorem Sol.copies_eq (h : Sol C B u) {a b : ℕ} (ha : a < nS C) (hb : b < nS C)
    (hs : sig C a = sig C b) : u a = u b := by
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact h.copies_eq_aux (b - a) a b (by omega) hab hb hs.symm
  · rfl
  · exact (h.copies_eq_aux (a - b) b a (by omega) hab ha hs).symm

theorem Sol.bit (h : Sol C B u) {i : ℕ} (hi : i < nB C) :
    u (bBase C + i) = bitVal (B (bitAt C i)) := by
  have h1 := h _ (mem_rows_bit hi (List.mem_cons_self ..))
  have h2 := h _ (mem_rows_bit hi (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  simp only [Row.eval_mk, Role.den] at h1 h2
  simp at h1 h2
  linarith

theorem first_spec {k : ℕ} {a : ℕ} (ha : a < nS C) (hs : sig C a = .re k) :
    firstCopy C k < nS C ∧ sig C (firstCopy C k) = .re k := by
  have hm : Var.re k ∈ sigVars C := by
    rw [← hs, sig, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha]
    exact List.getElem_mem ha
  have hl : firstCopy C k < nS C := List.idxOf_lt_length_iff.mpr hm
  have e : (sigVars C)[firstCopy C k]'hl = .re k := List.getElem_idxOf hl
  refine ⟨hl, ?_⟩
  rw [sig, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, e]
  rfl

/-- A solution of `Σ'` agrees with the core assignment read off from it. -/
theorem Sol.agree (h : Sol C B u) : Agree C u (readZ C u) B := by
  intro a ha
  cases hs : sig C a with
  | re k =>
    obtain ⟨hl, hf⟩ := first_spec ha hs
    rw [val, readZ, if_pos hl]
    exact h.copies_eq ha hl (hs.trans hf.symm)
  | bit j =>
    have hj := bit_mem ha hs
    rw [h.copies_eq ha (bSig_lt hj) (hs.trans (sig_bSig hj).symm), bSig,
      h.bit (idxOf_lt hj), bitAt_idxOf hj, val, bitVal]
    split <;> simp

theorem Sol.abs_readZ_le (h : Sol C B u) (k : ℕ) : |readZ C u k| ≤ 1 := by
  unfold readZ
  split
  · exact h.box ‹_›
  · simp

theorem Sol.tests (h : Sol C B u) : ∀ T ∈ C.1, evalT T (readZ C u) B ≤ 0 :=
  h.agree.use_iff.mp fun r hr => h r (mem_rows_use hr)

theorem Sol.xSig_eq (h : Sol C B u) {p : ℕ} (hp : p < nO C) :
    u (xSig C p) = readZ C u (C.2.1[p]'hp).1 := by
  rw [h.agree _ (by rw [nS_eq]; unfold xSig; omega), sig_xSig hp]
  rfl

theorem Sol.ySig_eq (h : Sol C B u) {p : ℕ} (hp : p < nO C) :
    u (ySig C p) = readZ C u (C.2.1[p]'hp).2.1 := by
  rw [h.agree _ (by rw [nS_eq]; unfold ySig; omega), sig_ySig hp]
  rfl

/-! ## The correspondence -/

/-- **Completeness.** A core solution `z, β` lifts to the solution `lift C z β` of `Σ'` with the
bits `β`, inside the unit box, with the outputs at the copies and the same clip sum. -/
theorem complete {z : ℕ → ℝ} {β : ℕ → Bool} (hz : ∀ k, |z k| ≤ 1)
    (hT : ∀ T ∈ C.1, evalT T z β ≤ 0) :
    Sol C β (lift C z β) ∧ (∀ a, |lift C z β a| ≤ 1) ∧
      clipSum (outS C) (lift C z β) = clipSum C.2.1 z ∧
      ∀ p (hp : p < nO C), lift C z β (xSig C p) = z (C.2.1[p]'hp).1 ∧
        lift C z β (ySig C p) = z (C.2.1[p]'hp).2.1 :=
  ⟨lift_sol hz hT, abs_lift_le hz β, (agree_lift z β).clipSum_eq,
    fun _ hp => ⟨lift_xSig z β hp, lift_ySig z β hp⟩⟩

/-- **Soundness.** A solution `u` of `Σ'` with the bits `B` gives the core solution `readZ C u`
with the bits `B`, inside the unit box; the coordinates of output `p` are `u (xSig C p)` and
`u (ySig C p)`, and the clip sums agree. -/
theorem sound (h : Sol C B u) :
    (∀ k, |readZ C u k| ≤ 1) ∧ (∀ T ∈ C.1, evalT T (readZ C u) B ≤ 0) ∧
      clipSum (outS C) u = clipSum C.2.1 (readZ C u) ∧
      ∀ p (hp : p < nO C), u (xSig C p) = readZ C u (C.2.1[p]'hp).1 ∧
        u (ySig C p) = readZ C u (C.2.1[p]'hp).2.1 :=
  ⟨h.abs_readZ_le, h.tests, h.agree.clipSum_eq, fun _ hp => ⟨h.xSig_eq hp, h.ySig_eq hp⟩⟩

/-- **Exact correspondence.** `Σ'` with the bits `B` has a solution in the unit box iff the core
tests with the bits `B` have one. -/
theorem exact_iff (C : Instance) (B : ℕ → Bool) :
    (∃ u : ℕ → ℝ, (∀ a, |u a| ≤ 1) ∧ Sol C B u) ↔
      ∃ z : ℕ → ℝ, (∀ k, |z k| ≤ 1) ∧ ∀ T ∈ C.1, evalT T z B ≤ 0 := by
  constructor
  · rintro ⟨u, -, hu⟩
    exact ⟨readZ C u, hu.abs_readZ_le, hu.tests⟩
  · rintro ⟨z, hz, hT⟩
    exact ⟨lift C z B, abs_lift_le hz B, lift_sol hz hT⟩

/-- **The core question through `Σ'`.** -/
theorem yes_iff (C : Instance) :
    yes C ↔ ∃ B : ℕ → Bool, ∃ u : ℕ → ℝ,
      (∀ a, |u a| ≤ 1) ∧ Sol C B u ∧ clipSum (outS C) u ≤ C.2.2 := by
  constructor
  · rintro ⟨z, hz, β, hT, hc⟩
    obtain ⟨hs, hb, he, -⟩ := complete (C := C) hz hT
    exact ⟨β, lift C z β, hb, hs, he ▸ hc⟩
  · rintro ⟨B, u, -, hu, hc⟩
    obtain ⟨hb, hT, he, -⟩ := sound hu
    exact ⟨readZ C u, hb, B, hT, he ▸ hc⟩

end Hull.Core.Expand
