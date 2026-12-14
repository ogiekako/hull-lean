import Per.LaySys

/-!
# The residuals of the tests of the layout

The tests of the layout of a core instance `C` (`tests C k`: the bit tests, the ordinary tests and
the join tests) evaluated at a signal vector `U`, each with a bonus `bon i` added to its constant
(the bit tests get the height of the tall plug in their slot). `Rsum` is the sum of their positive
parts. It bounds:

* every row of `Σ'` with the bits `B` read from the bonuses (`rows_le`): a fixed row is an ordinary
  test (`rowRaw`, the terms sorted), a bit row is a bit test with the bonus `bitVal`;
* the halving errors `|2 U (h (i+1)) - U (h i)|` of the halving chains of the outputs
  (`halvX_le`, `halvY_le`), as the two ordinary tests of each halving;
* the sum over the outputs of the join residuals `J p` (`sumJ_le`), where
  `|c_u U_u + U_z - c_v U_v| ≤ J p` (`join_le`).
-/

namespace Hull.Per

open Hull.Core Hull.Core.Expand

noncomputable section

namespace Sys

variable (C : Instance) (k : ℕ)

/-- The value of a test at `U`, with bonus `b` on its constant. -/
def tv (T : GTest) (b : ℝ) (U : ℕ → ℝ) : ℝ :=
  (T.c0 : ℝ) + b + (T.terms.map fun t => (t.2.1 : ℝ) * U t.1).sum

/-- The default test. -/
def gt0 : GTest := ⟨[], 0, 0, none⟩

/-- The positive part of test `i`. -/
def tpos (bon U : ℕ → ℝ) (i : ℕ) : ℝ := max 0 (tv ((tests C k).getD i gt0) (bon i) U)

/-- The sum of the positive parts of all tests. -/
def Rsum (bon U : ℕ → ℝ) : ℝ := ∑ i ∈ Finset.range (tests C k).length, tpos C k bon U i

variable {C k}

theorem tpos_nonneg (bon U : ℕ → ℝ) (i : ℕ) : 0 ≤ tpos C k bon U i := le_max_left _ _

theorem Rsum_nonneg (bon U : ℕ → ℝ) : 0 ≤ Rsum C k bon U :=
  Finset.sum_nonneg fun i _ => tpos_nonneg bon U i

theorem tpos_le_Rsum (bon U : ℕ → ℝ) {i : ℕ} (hi : i < (tests C k).length) :
    tpos C k bon U i ≤ Rsum C k bon U :=
  Finset.single_le_sum (fun j _ => tpos_nonneg bon U j) (Finset.mem_range.2 hi)

theorem tv_le_Rsum (bon U : ℕ → ℝ) {i : ℕ} {T : GTest} (h : (tests C k)[i]? = some T) :
    tv T (bon i) U ≤ Rsum C k bon U := by
  have hi : i < (tests C k).length := (List.getElem?_eq_some_iff.1 h).1
  have := tpos_le_Rsum (C := C) (k := k) bon U hi
  unfold tpos at this
  rw [List.getD_eq_getElem?_getD, h, Option.getD_some] at this
  exact (le_max_right _ _).trans this

/-! ## Ordinary tests -/

/-- An ordinary test with zero bonus is its raw test. -/
theorem raw_le (bon U : ℕ → ℝ) {R : Raw} (hR : R ∈ ordRaw C k)
    (hb : ∀ i, 2 * nB C ≤ i → i < 2 * nB C + nOrd C k → bon i = 0) :
    (R.2 : ℝ) + (R.1.map fun t => (t.2 : ℝ) * U t.1).sum ≤ Rsum C k bon U := by
  obtain ⟨j, hj, hjR⟩ := List.getElem_of_mem hR
  have hj' : (ordRaw C k)[j]? = some R := by rw [List.getElem?_eq_getElem hj, hjR]
  have ht : (tests C k)[2 * nB C + j]? = some (ordTest (nC C k) j R) := by
    rw [tests_ord C k (by omega), if_pos (by unfold nOrd; omega),
      show 2 * nB C + j - 2 * nB C = j by omega, hj']
    rfl
  have := tv_le_Rsum bon U ht
  rw [hb _ (by omega) (by unfold nOrd; omega)] at this
  simp only [tv, ordTest, List.map_map, add_zero] at this
  convert this using 3
  exact List.map_congr_left fun t _ => rfl

theorem list_sum_div {α : Type*} (l : List α) (f : α → ℝ) (c : ℝ) :
    (l.map f).sum / c = (l.map fun x => f x / c).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, add_div, ih]

theorem Row.eval_eq (r : Row) (U : ℕ → ℝ) :
    r.eval U = (r.cst : ℝ) + (r.coef.map fun t => (t.2 : ℝ) * U t.1).sum := by
  unfold Row.eval Row.lhs Row.cst Row.coef
  rw [List.map_map, add_div, add_comm]
  congr 1
  · push_cast; ring
  · rw [list_sum_div]
    congr 1
    refine List.map_congr_left fun t _ => ?_
    simp only [Function.comp_apply]
    push_cast; ring

/-- **A fixed row of `Σ'`** is bounded by the sum. -/
theorem fixed_le (bon U : ℕ → ℝ) (hb : ∀ i, 2 * nB C ≤ i → i < 2 * nB C + nOrd C k → bon i = 0)
    {r : Row} (hr : r ∈ fixedRows C) : r.eval U ≤ Rsum C k bon U := by
  have hR : rowRaw r ∈ ordRaw C k := by
    unfold ordRaw; exact List.mem_append_left _ (List.mem_map_of_mem hr)
  have := raw_le bon U hR hb
  rw [Row.eval_eq]
  simp only [rowRaw] at this
  rwa [((List.mergeSort_perm _ _).map _).sum_eq] at this

/-! ## Bit rows -/

/-- The bonuses of the bit tests encode the bits `B`. -/
def BitBon (C : Instance) (B : ℕ → Bool) (bon : ℕ → ℝ) : Prop :=
  ∀ i < nB C, bon (2 * i) = bitVal (B (bitAt C i)) ∧ bon (2 * i + 1) = 1 - bitVal (B (bitAt C i))

theorem bit_le (bon U : ℕ → ℝ) {B : ℕ → Bool} (hB : BitBon C B bon) {r : Row}
    (hr : r ∈ bitRows C B) : r.eval U ≤ Rsum C k bon U := by
  simp only [bitRows, List.mem_flatMap, List.mem_range] at hr
  obtain ⟨i, hi, hr⟩ := hr
  obtain ⟨b0, b1⟩ := hB i hi
  have t0 := tv_le_Rsum (C := C) (k := k) bon U (tests_bit C k (i := 2 * i) (by omega))
  have t1 := tv_le_Rsum (C := C) (k := k) bon U (tests_bit C k (i := 2 * i + 1) (by omega))
  rw [show 2 * i / 2 = i by omega, show 2 * i % 2 = 0 by omega] at t0
  rw [show (2 * i + 1) / 2 = i by omega, show (2 * i + 1) % 2 = 1 by omega] at t1
  simp only [bitPair, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · simp [tv, bitT, b0] at t0
    simp [Row.eval, Row.lhs, Role.den]
    linarith
  · simp [tv, bitT, b1] at t1
    simp [Row.eval, Row.lhs, Role.den]
    linarith

/-- **All rows of `Σ'`** are bounded by the sum. -/
theorem rows_le (bon U : ℕ → ℝ) {B : ℕ → Bool} (hB : BitBon C B bon)
    (hb : ∀ i, 2 * nB C ≤ i → i < 2 * nB C + nOrd C k → bon i = 0) {r : Row} (hr : r ∈ rows C B) :
    r.eval U ≤ Rsum C k bon U := by
  unfold rows at hr
  rcases List.mem_append.1 hr with h | h
  · exact fixed_le bon U hb h
  · exact bit_le bon U hB h

/-! ## Halvings -/

theorem halv_le (bon U : ℕ → ℝ) (hb : ∀ i, 2 * nB C ≤ i → i < 2 * nB C + nOrd C k → bon i = 0)
    {s s' : ℕ} (h : halvRaw s s' ⊆ ordRaw C k) :
    |2 * U s' - U s| ≤ Rsum C k bon U := by
  have h1 := raw_le bon U (h (by simp [halvRaw] : ([(s, -1), (s', 2)], (0 : ℚ)) ∈ halvRaw s s')) hb
  have h2 := raw_le bon U (h (by simp [halvRaw] : ([(s, 1), (s', -2)], (0 : ℚ)) ∈ halvRaw s s')) hb
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h1 h2
  push_cast at h1 h2
  rw [abs_le]; constructor <;> linarith

theorem halvX_le (bon U : ℕ → ℝ) (hb : ∀ i, 2 * nB C ≤ i → i < 2 * nB C + nOrd C k → bon i = 0)
    {p i : ℕ} (hp : p < nO C) (hi : i < k) :
    |2 * U (hX C k p (i + 1)) - U (hX C k p i)| ≤ Rsum C k bon U := by
  refine halv_le bon U hb fun R hR => ?_
  unfold ordRaw halvAll
  refine List.mem_append_right _ (List.mem_flatMap.2 ⟨p, List.mem_range.2 hp,
    List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_append_left _ hR⟩⟩)

theorem halvY_le (bon U : ℕ → ℝ) (hb : ∀ i, 2 * nB C ≤ i → i < 2 * nB C + nOrd C k → bon i = 0)
    {p i : ℕ} (hp : p < nO C) (hi : i < k) :
    |2 * U (hY C k p (i + 1)) - U (hY C k p i)| ≤ Rsum C k bon U := by
  refine halv_le bon U hb fun R hR => ?_
  unfold ordRaw halvAll
  refine List.mem_append_right _ (List.mem_flatMap.2 ⟨p, List.mem_range.2 hp,
    List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_append_right _ hR⟩⟩)

/-! ## Joins -/

/-- The index of the first join test. -/
def jBase (C : Instance) (k : ℕ) : ℕ := 2 * nB C + nOrd C k

/-- The join residual of output `p`: the positive parts of its two join tests. -/
def J (bon U : ℕ → ℝ) (p : ℕ) : ℝ :=
  tpos C k bon U (jBase C k + 2 * p) + tpos C k bon U (jBase C k + 2 * p + 1)

theorem tests_join {p e : ℕ} (hp : p < nO C) (he : e < 2) :
    (tests C k)[jBase C k + 2 * p + e]? = some (joinT C k (nC C k) p e) := by
  unfold jBase
  rw [tests_ord C k (by omega), if_neg (by omega)]
  rw [show 2 * nB C + nOrd C k + 2 * p + e - 2 * nB C - nOrd C k = 2 * p + e by omega,
    List.getElem?_map, List.getElem?_range (by omega)]
  simp only [Option.map_some]
  rw [show (2 * p + e) / 2 = p by omega, show (2 * p + e) % 2 = e by omega]

theorem join_le (bon U : ℕ → ℝ) (hj : ∀ i, jBase C k ≤ i → bon i = 0) {p : ℕ} (hp : p < nO C) :
    |(ccu (nC C k) p : ℝ) * U (hX C k p k) + U (zS C k p) - (ccv (nC C k) p : ℝ) * U (hY C k p k)| ≤
      J (C := C) (k := k) bon U p := by
  have t0 := tests_join (C := C) (k := k) hp (show 0 < 2 by omega)
  rw [add_zero] at t0
  have t1 := tests_join (C := C) (k := k) hp (show 1 < 2 by omega)
  have a0 : tv (joinT C k (nC C k) p 0) (bon (jBase C k + 2 * p)) U ≤ tpos C k bon U (jBase C k + 2 * p) := by
    unfold tpos; rw [List.getD_eq_getElem?_getD, t0, Option.getD_some]; exact le_max_right _ _
  have a1 : tv (joinT C k (nC C k) p 1) (bon (jBase C k + 2 * p + 1)) U ≤ tpos C k bon U (jBase C k + 2 * p + 1) := by
    unfold tpos; rw [List.getD_eq_getElem?_getD, t1, Option.getD_some]; exact le_max_right _ _
  rw [hj _ (by omega)] at a0 a1
  simp [tv, joinT] at a0 a1
  have n0 := tpos_nonneg (C := C) (k := k) bon U (jBase C k + 2 * p)
  have n1 := tpos_nonneg (C := C) (k := k) bon U (jBase C k + 2 * p + 1)
  unfold J
  rw [abs_le]; constructor <;> linarith

theorem J_nonneg (bon U : ℕ → ℝ) (p : ℕ) : 0 ≤ J (C := C) (k := k) bon U p :=
  add_nonneg (tpos_nonneg bon U _) (tpos_nonneg bon U _)

theorem sum_J_eq (bon U : ℕ → ℝ) : ∀ n, ∑ p ∈ Finset.range n, J (C := C) (k := k) bon U p =
    ∑ i ∈ Finset.Ico (jBase C k) (jBase C k + 2 * n), tpos C k bon U i
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_J_eq bon U n, show jBase C k + 2 * (n + 1) =
      jBase C k + 2 * n + 1 + 1 by ring, Finset.sum_Ico_succ_top (by omega),
      Finset.sum_Ico_succ_top (by omega)]
    unfold J; ring

/-- **The join residuals** sum to at most the sum. -/
theorem sumJ_le (bon U : ℕ → ℝ) :
    ∑ p ∈ Finset.range (nO C), J (C := C) (k := k) bon U p ≤ Rsum C k bon U := by
  rw [sum_J_eq]
  unfold Rsum
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => tpos_nonneg bon U i
  rw [Finset.mem_Ico] at hi
  rw [Finset.mem_range, length_tests]
  unfold jBase at hi
  omega

end Sys

end

end Hull.Per
