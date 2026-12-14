import CoreExpEq
import HoffmanInh

/-!
# Lemma B: a uniform Hoffman bound for the copy expansion `Σ'`

The rows of `Σ'` (`CoreExp`) with the bits `B`, multiplied by their denominators (`2` for use
rows, `1` otherwise), form an integer system `mat C B · u ≤ rhs C B` with one row per row of
`rows C B` and one column per signal (`Fin (nS C)`). The box rows stay exactly `±u_a ≤ 1`, so
`HoffmanInh.Box` holds and `HoffmanInh.inhomogeneous` applies. The constant

  `MB C = 2 * Minh (nR C) (nS C) (bnd C)`

depends only on `C` (not on `B`): `nR C` is the number of rows (the same for every `B`) and
`bnd C = nR C + nS C + wt C + 2` bounds the size of the augmented matrix, `wt C` being the total
absolute value of all coefficients and constants of the tests (in half units). The factor `2`
converts the residual in the rational scaling of the rows to the integer scaling.

Main statements:

* `lemmaB`: if every row of `Σ'(B)` is at most `R ≥ 0` at `u` and `Σ'(B)` has a real solution,
  there is an exact solution `v` (inside the unit box) with `|u a - v a| ≤ MB C * R` for every
  signal `a < nS C`;
* `lemmaB_infeasible`: if `Σ'(B)` has no real solution, then `1 ≤ MB C * R` for every `u` at which
  every row is at most `R`;
* `MB_le`: `MB C ≤ 2 ^ (10 ^ 4 * sz C ^ 3)`, where `sz C = #tests + #terms + #outputs + wt C + 1`
  (`MB_le_log` is the sharper bound with `Nat.log 2 (bnd C)`); for a core in normal form
  `sz C ≤ 5 * (#tests + #terms + #outputs + 1)` (`sz_le_of_WF`).
-/

open Matrix

namespace Hull.Core.Expand

open Hull.Core Hull.Hoffman

variable {C : Instance}

/-! ## The integer system -/

/-- The coefficient of signal `j` in a list of terms. -/
def coefOf (ts : List (ℕ × ℤ)) (j : ℕ) : ℤ := (ts.map fun t => if t.1 = j then t.2 else 0).sum

/-- The number of rows of `Σ'` (the same for every bit assignment, `rows_length`). -/
def nR (C : Instance) : ℕ := (rows C fun _ => false).length

/-- Row number `i` of `Σ'(B)`. -/
def rowAt (C : Instance) (B : ℕ → Bool) (i : Fin (rows C B).length) : Row := (rows C B)[i.1]'i.2

/-- The integer matrix of `Σ'(B)`: the rows times their denominators. -/
def mat (C : Instance) (B : ℕ → Bool) : Matrix (Fin (rows C B).length) (Fin (nS C)) ℤ :=
  Matrix.of fun i j => coefOf (rowAt C B i).terms j

/-- The right-hand side of `Σ'(B)`: `mat C B · u ≤ rhs C B`. -/
def rhs (C : Instance) (B : ℕ → Bool) : Fin (rows C B).length → ℤ :=
  fun i => -(rowAt C B i).const

/-- The weight of a test: the absolute values of its coefficients and constant (half units). -/
def testWt (T : Test) : ℕ := (T.1.map fun w => w.2.natAbs).sum + T.2.natAbs

/-- The total weight of the tests. -/
def wt (C : Instance) : ℕ := (C.1.map testWt).sum

/-- The weight of a row. -/
def rowWt (r : Row) : ℕ := (r.terms.map fun t => t.2.natAbs).sum + r.const.natAbs

/-- The size bound `S` of the augmented matrix of `Σ'(B)`. -/
def bnd (C : Instance) : ℕ := nR C + nS C + wt C + 2

/-- **The constant of Lemma B.** -/
def MB (C : Instance) : ℕ := 2 * Minh (nR C) (nS C) (bnd C)

/-- The size of a core instance: tests, terms, outputs and the weight of the tests. -/
def sz (C : Instance) : ℕ := C.1.length + nT C + nO C + wt C + 1

theorem bitRows_length (B B' : ℕ → Bool) : (bitRows C B).length = (bitRows C B').length := by
  simp [bitRows, List.length_flatMap, bitPair]

theorem rows_length (B : ℕ → Bool) : (rows C B).length = nR C := by
  simp only [nR, rows, List.length_append, bitRows_length B (fun _ => false)]

/-! ## Weights -/

theorem testWt_le {T : Test} (hT : T ∈ C.1) : testWt T ≤ wt C :=
  List.le_sum_of_mem (List.mem_map_of_mem hT)

theorem rowWt_useAux {Ts : List Test} {t o : ℕ} {r : Row} (hr : r ∈ useAux Ts t o) :
    ∃ T ∈ Ts, rowWt r = testWt T := by
  obtain ⟨T, hT, o', h1, h2⟩ := mem_useAux hr
  refine ⟨T, hT, ?_⟩
  have e : (copyTerms T.1 o').map (fun t => t.2.natAbs) = T.1.map fun w => w.2.natAbs := by
    have := congrArg (List.map Int.natAbs) (copyTerms_snd T.1 o')
    rw [List.map_map, List.map_map] at this
    exact this
  rw [rowWt, testWt, h1, h2, e]

theorem rowWt_le {B : ℕ → Bool} {r : Row} (hr : r ∈ rows C B) : rowWt r ≤ wt C + 2 := by
  rcases mem_rows.mp hr with hr | ⟨a, b, h, hr⟩ | ⟨a, -, hr⟩ | ⟨i, -, hr⟩
  · obtain ⟨T, hT, e⟩ := rowWt_useAux hr
    rw [e]
    exact (testWt_le hT).trans (Nat.le_add_right _ _)
  · rw [chainPair_some h] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp [rowWt]
  · simp only [boxPair, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp [rowWt]
  · simp only [bitPair, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp only [rowWt, bitVal] <;> split <;> simp

theorem abs_coefOf_le (ts : List (ℕ × ℤ)) (j : ℕ) :
    |coefOf ts j| ≤ (((ts.map fun t => t.2.natAbs).sum : ℕ) : ℤ) := by
  induction ts with
  | nil => simp [coefOf]
  | cons t ts ih =>
    simp only [coefOf, List.map_cons, List.sum_cons] at ih ⊢
    push_cast at ih ⊢
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    split
    · simp
    · simp

/-! ## Rows of the integer system -/

theorem sum_coefOf (ts : List (ℕ × ℤ)) {n : ℕ} (h : ∀ t ∈ ts, t.1 < n) (u : ℕ → ℝ) :
    ∑ j : Fin n, (coefOf ts j : ℝ) * u j = (ts.map fun t => (t.2 : ℝ) * u t.1).sum := by
  induction ts with
  | nil => simp [coefOf]
  | cons t ts ih =>
    have ht : t.1 < n := h t (by simp)
    have e : ∀ j : Fin n, (coefOf (t :: ts) j : ℝ) * u j =
        (if j = ⟨t.1, ht⟩ then (t.2 : ℝ) * u t.1 else 0) + (coefOf ts j : ℝ) * u j := by
      intro j
      simp only [coefOf, List.map_cons, List.sum_cons]
      push_cast
      by_cases hj : j = ⟨t.1, ht⟩
      · subst hj; simp; ring
      · have : t.1 ≠ (j : ℕ) := fun e => hj (Fin.ext e.symm)
        simp [this, hj]
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_add_distrib, Finset.sum_ite_eq',
      if_pos (Finset.mem_univ _), ih fun t' ht' => h t' (by simp [ht'])]
    simp

theorem rowAt_mem {B : ℕ → Bool} (i : Fin (rows C B).length) : rowAt C B i ∈ rows C B :=
  List.getElem_mem _

theorem terms_lt {B : ℕ → Bool} {r : Row} (hr : r ∈ rows C B) : ∀ t ∈ r.terms, t.1 < nS C :=
  fun _ ht => sigs_lt hr (List.mem_map_of_mem ht)

theorem dot_eq (B : ℕ → Bool) (i : Fin (rows C B).length) (u : ℕ → ℝ) :
    real (mat C B) i ⬝ᵥ (fun j => u j) =
      ((rowAt C B i).terms.map fun t => (t.2 : ℝ) * u t.1).sum := by
  rw [← sum_coefOf _ (terms_lt (rowAt_mem i)) u]
  simp [real, mat, dotProduct]

theorem lhs_eq (B : ℕ → Bool) (i : Fin (rows C B).length) (u : ℕ → ℝ) :
    (rowAt C B i).lhs u = real (mat C B) i ⬝ᵥ (fun j => u j) - rhs C B i := by
  rw [dot_eq, Row.lhs, rhs]
  push_cast
  ring

theorem den_pos (r : Row) : (0 : ℝ) < r.role.den := by
  cases r.role <;> simp [Role.den]

theorem den_le (r : Row) : (r.role.den : ℝ) ≤ 2 := by
  cases r.role <;> simp [Role.den]

theorem holds_iff (B : ℕ → Bool) (i : Fin (rows C B).length) (u : ℕ → ℝ) :
    (rowAt C B i).eval u ≤ 0 ↔ real (mat C B) i ⬝ᵥ (fun j => u j) ≤ rhs C B i := by
  rw [Row.eval, div_nonpos_iff]
  have := den_pos (rowAt C B i)
  rw [lhs_eq]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · linarith
    · linarith
  · intro h
    exact Or.inr ⟨by linarith, this.le⟩

/-- A row at most `R` in its rational scaling is at most `2 R` in the integer scaling. -/
theorem resid_le (B : ℕ → Bool) (i : Fin (rows C B).length) {u : ℕ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (h : (rowAt C B i).eval u ≤ R) :
    real (mat C B) i ⬝ᵥ (fun j => u j) - rhs C B i ≤ 2 * R := by
  have hp := den_pos (rowAt C B i)
  have hd := den_le (rowAt C B i)
  rw [Row.eval, div_le_iff₀ hp, lhs_eq] at h
  nlinarith

/-- An `ℕ`-indexed assignment from a `Fin n`-indexed one (`0` outside). -/
noncomputable def extFin {n : ℕ} (z : Fin n → ℝ) (a : ℕ) : ℝ := if h : a < n then z ⟨a, h⟩ else 0

theorem extFin_fin {n : ℕ} (z : Fin n → ℝ) : (fun j : Fin n => extFin z j) = z := by
  funext j
  simp [extFin]

theorem sol_of_mat {B : ℕ → Bool} {z : Fin (nS C) → ℝ}
    (hz : ∀ i, real (mat C B) i ⬝ᵥ z ≤ rhs C B i) : Sol C B (extFin z) := by
  intro r hr
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hr
  exact (holds_iff B ⟨n, hn⟩ (extFin z)).mpr (by rw [extFin_fin]; exact hz _)

theorem mat_of_sol {B : ℕ → Bool} {u : ℕ → ℝ} (hu : Sol C B u) (i : Fin (rows C B).length) :
    real (mat C B) i ⬝ᵥ (fun j => u j) ≤ rhs C B i :=
  (holds_iff B i u).mp (hu _ (rowAt_mem i))

theorem abs_ext_le {B : ℕ → Bool} {z : Fin (nS C) → ℝ} (hz : Sol C B (extFin z)) (a : ℕ) :
    |extFin z a| ≤ 1 := by
  by_cases ha : a < nS C
  · exact hz.box ha
  · simp [extFin, ha]

/-! ## The hypotheses of the inhomogeneous Hoffman bound -/

theorem matBounds (B : ℕ → Bool) : InhBounds (mat C B) (rhs C B) (bnd C) where
  one := by unfold bnd; omega
  rows := by rw [Fintype.card_fin, rows_length]; unfold bnd; omega
  cols := by rw [Fintype.card_fin]; unfold bnd; omega
  entry i j := by
    have h1 := abs_coefOf_le (rowAt C B i).terms j
    have h2 := rowWt_le (rowAt_mem i) (B := B)
    unfold rowWt at h2
    simp only [mat, of_apply]
    refine h1.trans ?_
    unfold bnd
    omega
  rhs i := by
    have h2 := rowWt_le (rowAt_mem i) (B := B)
    unfold rowWt at h2
    simp only [rhs, abs_neg]
    rw [Int.abs_eq_natAbs]
    unfold bnd
    omega

theorem mem_rows_index {B : ℕ → Bool} {r : Row} (hr : r ∈ rows C B) :
    ∃ i : Fin (rows C B).length, rowAt C B i = r := by
  obtain ⟨n, hn, e⟩ := List.mem_iff_getElem.mp hr
  exact ⟨⟨n, hn⟩, e⟩

theorem matBox (B : ℕ → Bool) : Box (mat C B) (rhs C B) where
  pos j := by
    obtain ⟨i, hi⟩ := mem_rows_index (B := B) (mem_rows_box j.isLt (List.mem_cons_self ..))
    refine ⟨i, ?_, by simp [rhs, hi]⟩
    funext k
    simp only [mat, of_apply, hi, coefOf, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, Pi.single_apply, Fin.ext_iff, eq_comm]
  neg j := by
    obtain ⟨i, hi⟩ := mem_rows_index (B := B)
      (mem_rows_box j.isLt (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    refine ⟨i, ?_, by simp [rhs, hi]⟩
    funext k
    simp only [mat, of_apply, hi, coefOf, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, Pi.neg_apply, Pi.single_apply, Fin.ext_iff, eq_comm]
    split <;> simp

theorem minh_eq (B : ℕ → Bool) :
    (Minh (Fintype.card (Fin (rows C B).length)) (Fintype.card (Fin (nS C))) (bnd C) : ℝ) * 2 =
      MB C := by
  rw [Fintype.card_fin, Fintype.card_fin, rows_length, MB]
  push_cast
  ring

/-! ## Lemma B -/

/-- **Lemma B, feasible case.** If every row of `Σ'(B)` is at most `R ≥ 0` at `u` (in the
rational scaling of the rows) and `Σ'(B)` has a real solution, then there is an exact solution
`v` inside the unit box with `|u a - v a| ≤ MB C * R` for every signal `a`. -/
theorem lemmaB (C : Instance) (B : ℕ → Bool) {u : ℕ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hu : ∀ r ∈ rows C B, r.eval u ≤ R) (feas : ∃ v, Sol C B v) :
    ∃ v, Sol C B v ∧ (∀ a, |v a| ≤ 1) ∧ ∀ a < nS C, |u a - v a| ≤ (MB C : ℝ) * R := by
  obtain ⟨v, hv⟩ := feas
  obtain ⟨z, hz, hd⟩ := inhomogeneous (matBounds B) (matBox B) ⟨fun j => v j, mat_of_sol hv⟩
    (fun j => u j) (by positivity : (0 : ℝ) ≤ 2 * R)
    (fun i => resid_le B i hR (hu _ (rowAt_mem i)))
  have hs := sol_of_mat hz
  refine ⟨extFin z, hs, abs_ext_le hs, fun a ha => ?_⟩
  have h := hd ⟨a, ha⟩
  rw [show (MB C : ℝ) * R = _ * (2 * R) by rw [← minh_eq B]; ring]
  simpa [extFin, ha] using h

/-- **Lemma B, infeasible case.** If `Σ'(B)` has no real solution, every `u` violates some row by
at least `1 / MB C`. -/
theorem lemmaB_infeasible (C : Instance) (B : ℕ → Bool) (infeas : ¬ ∃ v, Sol C B v)
    {u : ℕ → ℝ} {R : ℝ} (hu : ∀ r ∈ rows C B, r.eval u ≤ R) : 1 ≤ (MB C : ℝ) * R := by
  have hR : 0 ≤ R := by
    by_contra hR
    exact infeas ⟨u, fun r hr => (hu r hr).trans (by linarith)⟩
  have h := inhomogeneous_infeasible (matBounds B) (fun ⟨z, hz⟩ => infeas ⟨extFin z, sol_of_mat hz⟩)
    (fun j => u j) (2 * R) (fun i => resid_le B i hR (hu _ (rowAt_mem i)))
  rw [show (MB C : ℝ) * R = _ * (2 * R) by rw [← minh_eq B]; ring]
  exact h

/-! ## The size of the constant -/

theorem length_flatMap_le (l : List ℕ) (f : ℕ → List Row) (k : ℕ)
    (h : ∀ x ∈ l, (f x).length ≤ k) : (l.flatMap f).length ≤ k * l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, mul_add, mul_one]
    have := h x (by simp)
    have := ih fun y hy => h y (by simp [hy])
    omega

theorem useAux_length (Ts : List Test) (t o : ℕ) : (useAux Ts t o).length = Ts.length := by
  induction Ts generalizing t o with
  | nil => rfl
  | cons T Ts ih => simp [useAux, ih]

theorem nB_le : nB C ≤ nT C :=
  (List.dedup_sublist _).length_le.trans (List.length_filterMap_le _ _)

theorem nR_le : nR C ≤ C.1.length + 4 * nS C + 2 * nB C := by
  have h1 : (useRows C).length = C.1.length := useAux_length _ _ _
  have h2 : (chainRows C).length ≤ 2 * nS C := by
    have := length_flatMap_le (List.range (nS C)) (chainPair C) 2 fun a _ => by
      cases h : next C a with
      | none => simp [chainPair_none h]
      | some b => simp [chainPair_some h]
    rw [List.length_range] at this
    exact this
  have h3 : (boxRows C).length ≤ 2 * nS C := by
    have := length_flatMap_le (List.range (nS C)) boxPair 2 fun a _ => by simp [boxPair]
    rw [List.length_range] at this
    exact this
  have h4 : (bitRows C fun _ => false).length ≤ 2 * nB C := by
    have := length_flatMap_le (List.range (nB C))
      (fun i => bitPair (bBase C + i) (bitAt C i) false) 2 fun i _ => by simp [bitPair]
    rw [List.length_range] at this
    exact this
  simp only [nR, rows, fixedRows, List.length_append]
  omega

/-- The constant of Lemma B, with the logarithm of the entry bound. -/
theorem MB_le_log (C : Instance) :
    MB C ≤ 2 ^ (1 + 8 * (nR C + 1) ^ 2 * (Nat.log 2 (bnd C) + 1)) := by
  have h := minh_le (m := nR C) (show nS C + 1 ≤ bnd C by unfold bnd; omega)
  rw [MB, pow_add, pow_one]
  omega

theorem nR_add_one_le : nR C + 1 ≤ 10 * sz C := by
  have := nR_le (C := C)
  have := nB_le (C := C)
  have := nS_eq C
  unfold sz
  omega

theorem bnd_le : bnd C ≤ 12 * sz C := by
  have := nR_le (C := C)
  have := nB_le (C := C)
  have := nS_eq C
  unfold bnd sz
  omega

/-- **The size of the constant of Lemma B**: its binary length is at most `10 ^ 4 * sz C ^ 3`. -/
theorem MB_le (C : Instance) : MB C ≤ 2 ^ (10 ^ 4 * sz C ^ 3) := by
  refine (MB_le_log C).trans (Nat.pow_le_pow_right (by norm_num) ?_)
  have hs : 1 ≤ sz C := by unfold sz; omega
  have hl : Nat.log 2 (bnd C) + 1 ≤ 12 * sz C :=
    (Nat.log_lt_self 2 (by unfold bnd; omega)).trans_le bnd_le
  have hr : (nR C + 1) ^ 2 ≤ (10 * sz C) ^ 2 := Nat.pow_le_pow_left nR_add_one_le 2
  have hp : (nR C + 1) ^ 2 * (Nat.log 2 (bnd C) + 1) ≤ (10 * sz C) ^ 2 * (12 * sz C) :=
    Nat.mul_le_mul hr hl
  have h3 : 1 ≤ sz C ^ 3 := Nat.one_le_pow _ _ hs
  have e : (10 * sz C) ^ 2 * (12 * sz C) = 1200 * sz C ^ 3 := by ring
  rw [e] at hp
  nlinarith

/-! ## Normal form -/

theorem testWt_le_of_ok {T : Test} (hT : okTest T) : testWt T ≤ 4 * T.1.length + 4 := by
  obtain ⟨-, -, hc, h0⟩ := hT
  have hs : (T.1.map fun w => w.2.natAbs).sum ≤ (T.1.map fun _ => 4).sum :=
    List.sum_le_sum fun w hw => by
      rcases hc w hw with h | h | h | h | h | h <;> rw [h] <;> decide
  have h4 : T.2.natAbs ≤ 4 := by have := abs_le.mp h0; omega
  rw [List.map_const', List.sum_replicate, smul_eq_mul] at hs
  unfold testWt
  omega

theorem nT_eq (C : Instance) : nT C = (C.1.map fun T => T.1.length).sum := by
  simp [nT, termVars, List.length_flatMap]

/-- For a core in normal form the size `sz C` is linear in the numbers of tests, terms and
outputs. -/
theorem sz_le_of_WF (hC : WF C) : sz C ≤ 5 * (C.1.length + nT C + nO C + 1) := by
  have h : wt C ≤ (C.1.map fun T => 4 * T.1.length + 4).sum :=
    List.sum_le_sum fun T hT => testWt_le_of_ok (hC.1 T hT)
  have e : (C.1.map fun T => 4 * T.1.length + 4).sum = 4 * nT C + 4 * C.1.length := by
    rw [nT_eq, List.sum_map_add, List.sum_map_mul_left, List.map_const', List.sum_replicate,
      smul_eq_mul]
    ring
  unfold sz
  omega

end Hull.Core.Expand

#print axioms Hull.Core.Expand.yes_iff
#print axioms Hull.Core.Expand.lemmaB
#print axioms Hull.Core.Expand.lemmaB_infeasible
#print axioms Hull.Core.Expand.MB_le
