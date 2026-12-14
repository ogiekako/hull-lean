import Cham.Layout
import Cham.Seams
import Cham.TmplGrid
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# The concrete zero tiling

The seams of `sec:tileproof` in the form of `Cham.Seams`: the independent parameters are the
offsets of the seams in the first row (column), and the staggers `l` at the junctions; parameter
`q` is `N^{-rk q}` with distinct ranks. A seam of a line is its index plus the parameters on it at
or below the line. Staggers carry the coefficient `-1` for widths and `-λ` for heights.
-/

namespace Hull.Cham.Lay

open Sig Finset

variable (S : Sys) (n : ℕ)

/-- A common denominator of the slopes `λ₀`. -/
def Dlam : ℕ := 1760 * (nT S + 1) * ((H n - 1) * (W S - 1) + 1)

/-- The base `N` of the parameters. -/
def Nb : ℕ := 10 ^ 4 * Dlam S n * ((W S + 1) * (H n + 1)) ^ 2

/-- Ranks: staggers first, then the offsets of the widths and of the heights. -/
def rkL (r s : ℕ) : ℕ := (r - 1) * (W S - 1) + s

def rkX (q : ℕ × ℕ) : ℕ := if q.1 = 0 then (H n - 1) * (W S - 1) + q.2 else rkL S q.1 q.2

def rkY (q : ℕ × ℕ) : ℕ :=
  if q.1 = 0 then (H n - 1) * (W S - 1) + (W S - 1) + q.2 else rkL S q.2 q.1

def aX (q : ℕ × ℕ) : ℚ := if q.1 = 0 then 1 else -1

def aY (lam : ℕ → ℕ → ℚ) (q : ℕ × ℕ) : ℚ := if q.1 = 0 then 1 else -lam q.2 q.1

/-- The parameter of rank `k`. -/
def par (k : ℕ) : ℚ := (1 / (Nb S n : ℚ)) ^ k

/-- `X r s`: abscissa of the seam before column `s` in row `r`. -/
def Xq (r s : ℕ) : ℚ :=
  s + ∑ q ∈ Par (H n) (W S), if q.2 = s ∧ q.1 ≤ r then aX q * par S n (rkX S n q) else 0

/-- `Y r s`: height of the seam below row `r` in column `s`, for slopes `lam`. -/
def Yq (lam : ℕ → ℕ → ℚ) (r s : ℕ) : ℚ :=
  r + ∑ q ∈ Par (W S) (H n), if q.2 = r ∧ q.1 ≤ s then aY lam q * par S n (rkY S n q) else 0

/-! ## Seams at the ends and staggers -/

variable {S n}

theorem Xq_zero (r : ℕ) : Xq S n r 0 = 0 := by
  unfold Xq
  rw [sum_eq_zero fun q hq => if_neg fun h => by have := (mem_par.1 hq).2.1; omega]
  simp

theorem Xq_W (r : ℕ) : Xq S n r (W S) = W S := by
  unfold Xq
  rw [sum_eq_zero fun q hq => if_neg fun h => by have := (mem_par.1 hq).2.2; omega]
  simp

theorem Yq_zero (lam : ℕ → ℕ → ℚ) (s : ℕ) : Yq S n lam 0 s = 0 := by
  unfold Yq
  rw [sum_eq_zero fun q hq => if_neg fun h => by have := (mem_par.1 hq).2.1; omega]
  simp

theorem Yq_H (lam : ℕ → ℕ → ℚ) (s : ℕ) : Yq S n lam (H n) s = H n := by
  unfold Yq
  rw [sum_eq_zero fun q hq => if_neg fun h => by have := (mem_par.1 hq).2.2; omega]
  simp

/-- The difference of two consecutive lines is the parameter at the junction. -/
theorem sum_step {m' n' r s : ℕ} (hr : 1 ≤ r) (hrn : r < n') (hs : 0 < s) (hsm : s < m')
    (A : ℕ × ℕ → ℚ) :
    (∑ q ∈ Par n' m', if q.2 = s ∧ q.1 ≤ r - 1 then A q else 0) -
      (∑ q ∈ Par n' m', if q.2 = s ∧ q.1 ≤ r then A q else 0) = -A (r, s) := by
  rw [← sum_sub_distrib]
  have e : ∀ q ∈ Par n' m', ((if q.2 = s ∧ q.1 ≤ r - 1 then A q else 0) -
      (if q.2 = s ∧ q.1 ≤ r then A q else 0)) = -(if (r, s) = q then A q else 0) := by
    intro q _
    obtain ⟨q1, q2⟩ := q
    by_cases h2 : q2 = s
    · subst h2
      by_cases h1 : q1 = r
      · subst h1; simp only [true_and, le_refl, if_true]; rw [if_neg (by omega)]; ring
      · have : (r, q2) ≠ (q1, q2) := fun e => h1 (Prod.ext_iff.1 e).1.symm
        rw [if_neg this]
        by_cases h3 : q1 ≤ r - 1
        · rw [if_pos ⟨rfl, h3⟩, if_pos ⟨rfl, by omega⟩]; ring
        · rw [if_neg (fun h => h3 h.2), if_neg (fun h => by omega)]; ring
    · have : (r, s) ≠ (q1, q2) := fun e => h2 (Prod.ext_iff.1 e).2.symm
      rw [if_neg (fun h => h2 h.1), if_neg (fun h => h2 h.1), if_neg this]; ring
  rw [sum_congr rfl e, sum_neg_distrib, sum_ite_eq]
  rw [if_pos (mem_par.2 ⟨hrn, hs, hsm⟩)]

theorem Xq_step {r s : ℕ} (hr : 1 ≤ r) (hrH : r < H n) (hs : 1 ≤ s) (hsW : s < W S) :
    Xq S n (r - 1) s - Xq S n r s = par S n (rkL S r s) := by
  unfold Xq
  rw [add_sub_add_left_eq_sub, sum_step hr hrH hs hsW]
  simp only [aX, rkX, if_neg (show r ≠ 0 by omega)]
  ring

theorem Yq_step (lam : ℕ → ℕ → ℚ) {r s : ℕ} (hr : 1 ≤ r) (hrH : r < H n) (hs : 1 ≤ s)
    (hsW : s < W S) :
    Yq S n lam r (s - 1) - Yq S n lam r s = lam r s * par S n (rkL S r s) := by
  unfold Yq
  rw [add_sub_add_left_eq_sub, sum_step hs hsW hr hrH]
  simp only [aY, rkY, if_neg (show s ≠ 0 by omega)]
  ring

/-! ## Sizes of the offsets -/

theorem sum_pow_le {P : Finset (ℕ × ℕ)} {rk : ℕ × ℕ → ℕ} (hinj : Set.InjOn rk P)
    (h1 : ∀ q ∈ P, 1 ≤ rk q) {x : ℚ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    ∑ q ∈ P, x ^ rk q ≤ 2 * x := by
  rw [← sum_image (f := fun k => x ^ k) hinj]
  set M := (P.image rk).sup id
  have hsub : P.image rk ⊆ Ico 1 (M + 1) := by
    intro k hk
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hk
    simp only [mem_Ico]
    exact ⟨h1 q hq, Nat.lt_succ_of_le (le_sup (f := id) hk)⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hx0 _).trans ?_
  refine (geom_sum_Ico_le_of_lt_one hx0 (by linarith)).trans ?_
  rw [pow_one, div_le_iff₀ (by linarith)]
  nlinarith

theorem abs_sum_le {P : Finset (ℕ × ℕ)} {rk : ℕ × ℕ → ℕ} (hinj : Set.InjOn rk P)
    (h1 : ∀ q ∈ P, 1 ≤ rk q) {x : ℚ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) {a : ℕ × ℕ → ℚ} {C : ℚ}
    (hC : 0 ≤ C) (ha : ∀ q ∈ P, |a q| ≤ C) (c : ℕ × ℕ → Prop) [DecidablePred c] :
    |∑ q ∈ P, if c q then a q * x ^ rk q else 0| ≤ C * (2 * x) := by
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun q hq => ?_ : _ ≤ ∑ q ∈ P, C * x ^ rk q).trans ?_
    · split_ifs
      · rw [abs_mul, abs_of_nonneg (pow_nonneg hx0 _)]
        exact mul_le_mul_of_nonneg_right (ha q hq) (pow_nonneg hx0 _)
      · simp only [abs_zero]; exact mul_nonneg hC (pow_nonneg hx0 _)
    · rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (sum_pow_le hinj h1 hx0 hx) hC


/-! ## Well-formed signal systems and the blocks -/

/-- What the construction needs of a signal system with `n` signals. -/
structure WF (S : Sys) (n : ℕ) : Prop where
  n1 : 1 ≤ n
  lin_ne : S.lin ≠ []
  len : ∀ l ∈ S.lin, 1 ≤ l.terms.length ∧ l.terms.length ≤ 3
  sorted : ∀ l ∈ S.lin, l.terms.Pairwise (fun p q => p.1 < q.1)
  idx : ∀ l ∈ S.lin, ∀ p ∈ l.terms, p.1 < n
  coef : ∀ l ∈ S.lin, ∀ p ∈ l.terms, p.2 = 1 / 2 ∨ p.2 = -1 / 2 ∨ p.2 = 1 ∨ p.2 = -1
  c1 : ∀ l ∈ S.lin, |l.c1| ≤ 2
  c2 : ∀ l ∈ S.lin, |l.c2| ≤ 4
  fs : ∀ f ∈ S.fs, f.1 < n ∧ f.2 < n

theorem getElem?_flatMap4 {α β : Type} (f : α → List β) (hf : ∀ a, (f a).length = 4)
    (L : List α) (j : ℕ) :
    (L.flatMap f)[j]? = (L[j / 4]?).bind fun a => (f a)[j % 4]? := by
  induction L generalizing j with
  | nil => simp
  | cons a L ih =>
    rw [List.flatMap_cons]
    by_cases hj : j < 4
    · rw [List.getElem?_append_left (by rw [hf]; exact hj), Nat.div_eq_of_lt hj,
        Nat.mod_eq_of_lt hj]
      rfl
    · rw [List.getElem?_append_right (by rw [hf]; omega), hf, ih]
      have e1 : j / 4 = (j - 4) / 4 + 1 := by omega
      have e2 : j % 4 = (j - 4) % 4 := by omega
      rw [e1, e2]
      rfl

theorem blocks_getElem? (S : Sys) (j : ℕ) :
    (blocks S)[j]? = if j < S.lin.length then (S.lin[j]?).map .lin else
      (S.fs[(j - S.lin.length) / 4]?).bind fun f =>
        [Blk.fP f.1 f.2 true, .fB f.1 f.2 true, .fP f.1 f.2 false, .fB f.1 f.2 false][
          (j - S.lin.length) % 4]? := by
  unfold blocks
  split_ifs with h
  · rw [List.getElem?_append_left (by simpa using h), List.getElem?_map]
  · rw [List.getElem?_append_right (by simp; omega), List.length_map,
      getElem?_flatMap4 _ (fun _ => rfl)]

theorem blocks_lin {S : Sys} {j : ℕ} {l : LinT} (h : (blocks S)[j]? = some (.lin l)) :
    j < S.lin.length ∧ l ∈ S.lin := by
  rw [blocks_getElem?] at h
  split_ifs at h with hj
  · obtain ⟨l', hl', e⟩ := Option.map_eq_some_iff.1 h
    cases e
    exact ⟨hj, List.mem_of_getElem? hl'⟩
  · obtain ⟨f, _, hf⟩ := Option.bind_eq_some_iff.1 h
    have : (j - S.lin.length) % 4 < 4 := Nat.mod_lt _ (by norm_num)
    interval_cases (j - S.lin.length) % 4 <;> simp at hf

theorem blocks_fP {S : Sys} {j r t : ℕ} {σ : Bool} (h : (blocks S)[j]? = some (.fP r t σ)) :
    S.lin.length ≤ j ∧ (r, t) ∈ S.fs ∧ (j - S.lin.length) % 2 = 0 ∧
      j - S.lin.length + 1 < nT S ∧ (σ = true ↔ (j - S.lin.length) % 4 = 0) := by
  rw [blocks_getElem?] at h
  split_ifs at h with hj
  · obtain ⟨l', _, e⟩ := Option.map_eq_some_iff.1 h
    cases e
  · obtain ⟨f, hf1, hf⟩ := Option.bind_eq_some_iff.1 h
    have hmem := List.mem_of_getElem? hf1
    have hlt : (j - S.lin.length) / 4 < S.fs.length := by
      by_contra hc; rw [List.getElem?_eq_none (by omega)] at hf1; cases hf1
    have : (j - S.lin.length) % 4 < 4 := Nat.mod_lt _ (by norm_num)
    unfold nT
    interval_cases hm : (j - S.lin.length) % 4 <;> simp at hf <;> obtain ⟨rfl, rfl, rfl⟩ := hf <;>
      refine ⟨by omega, hmem, by omega, by omega, by simp⟩

theorem blocks_fB {S : Sys} {j r t : ℕ} {σ : Bool} (h : (blocks S)[j]? = some (.fB r t σ)) :
    S.lin.length ≤ j ∧ (r, t) ∈ S.fs := by
  rw [blocks_getElem?] at h
  split_ifs at h with hj
  · obtain ⟨l', _, e⟩ := Option.map_eq_some_iff.1 h
    cases e
  · obtain ⟨f, hf1, hf⟩ := Option.bind_eq_some_iff.1 h
    have hmem := List.mem_of_getElem? hf1
    have : (j - S.lin.length) % 4 < 4 := Nat.mod_lt _ (by norm_num)
    interval_cases hm : (j - S.lin.length) % 4 <;> simp at hf <;> obtain ⟨rfl, rfl, rfl⟩ := hf <;>
      exact ⟨by omega, hmem⟩

theorem blocks_lt {S : Sys} {j : ℕ} {b : Blk} (h : (blocks S)[j]? = some b) : j < nB S := by
  by_contra hc
  rw [List.getElem?_eq_none (by unfold nB at hc; omega)] at h
  cases h

/-! ## The slopes of the designated diagonals -/

/-- The number of junctions plus one. -/
def Qp (S : Sys) (n : ℕ) : ℕ := (H n - 1) * (W S - 1) + 1

theorem Dlam_eq : (Dlam S n : ℚ) = 1760 * ((nT S : ℚ) + 1) * Qp S n := by
  unfold Dlam Qp; push_cast; ring

theorem gOf_gt (jt : ℕ) : 1 < gOf S jt := by
  unfold gOf; have : (0 : ℚ) < (jt + 1) / (5 * (nT S + 1)) := by positivity
  linarith

theorem gOf_lt {jt : ℕ} (h : jt < nT S) : gOf S jt < 6 / 5 := by
  unfold gOf
  have h' : (jt : ℚ) + 1 < nT S + 1 := by exact_mod_cast Nat.succ_lt_succ h
  rw [show (6 : ℚ) / 5 = 1 + 1 / 5 by norm_num, add_lt_add_iff_left,
    div_lt_iff₀ (by positivity)]
  linarith

theorem int_of_lin {x : ℚ} (h : x = 1 / 4 ∨ x = 1 / 2 ∨ x = 1) :
    ∃ z : ℤ, (Dlam S n : ℚ) * x = z := by
  rw [Dlam_eq]
  rcases h with rfl | rfl | rfl
  · exact ⟨440 * (nT S + 1) * Qp S n, by push_cast; ring⟩
  · exact ⟨880 * (nT S + 1) * Qp S n, by push_cast; ring⟩
  · exact ⟨1760 * (nT S + 1) * Qp S n, by push_cast; ring⟩

/-- The slopes `λ₀` of the diagonals under the top triangles, with `D_λ λ₀ ∈ ℤ`. -/
theorem int_tri (jt : ℕ) :
    (∃ z : ℤ, (Dlam S n : ℚ) * (kk * (dd - gOf S jt)) = z) ∧
    (∃ z : ℤ, (Dlam S n : ℚ) * (kk * (gOf S jt + dd) / 2) = z) ∧
    (∃ z : ℤ, (Dlam S n : ℚ) * (2 * gOf S jt * kk) = z) ∧
    (∃ z : ℤ, (Dlam S n : ℚ) * (kk * (gOf S jt + DD) / 2) = z) ∧
    (∃ z : ℤ, (Dlam S n : ℚ) * (kk * (DD - gOf S jt)) = z) ∧
    (∃ z : ℤ, (Dlam S n : ℚ) * (kk * DD) = z) ∧
    (∃ z : ℤ, (Dlam S n : ℚ) * (kk * DD / 2) = z) := by
  have hn : ((nT S : ℚ) + 1) ≠ 0 := by positivity
  refine ⟨⟨Qp S n * (10500 * (nT S + 1) - 840 * (jt + 1)), ?_⟩,
    ⟨Qp S n * (9450 * (nT S + 1) + 420 * (jt + 1)), ?_⟩,
    ⟨Qp S n * (8400 * (nT S + 1) + 1680 * (jt + 1)), ?_⟩,
    ⟨Qp S n * (17850 * (nT S + 1) + 420 * (jt + 1)), ?_⟩,
    ⟨Qp S n * (27300 * (nT S + 1) - 840 * (jt + 1)), ?_⟩,
    ⟨31500 * (nT S + 1) * Qp S n, ?_⟩, ⟨15750 * (nT S + 1) * Qp S n, ?_⟩⟩ <;>
  · rw [Dlam_eq]; simp only [gOf, kk, dd, DD]; push_cast; field_simp; ring

/-- Bounds on the same slopes for `jt < nT`. -/
theorem bound_tri {jt : ℕ} (h : jt < nT S) :
    (4 ≤ kk * (dd - gOf S jt) ∧ kk * (dd - gOf S jt) ≤ 18) ∧
    (4 ≤ kk * (gOf S jt + dd) / 2 ∧ kk * (gOf S jt + dd) / 2 ≤ 18) ∧
    (4 ≤ 2 * gOf S jt * kk ∧ 2 * gOf S jt * kk ≤ 18) ∧
    (4 ≤ kk * (gOf S jt + DD) / 2 ∧ kk * (gOf S jt + DD) / 2 ≤ 18) ∧
    (4 ≤ kk * (DD - gOf S jt) ∧ kk * (DD - gOf S jt) ≤ 18) ∧
    (4 ≤ kk * DD ∧ kk * DD ≤ 18) ∧ (4 ≤ kk * DD / 2 ∧ kk * DD / 2 ≤ 18) := by
  have h1 := gOf_gt (S := S) jt
  have h2 := gOf_lt h
  unfold kk dd DD
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

theorem linStep_spec {ts : List (ℕ × ℚ)} {q r : ℕ} {st : StepD} (h : linStep ts q r = some st) :
    ∃ p ∈ ts, 6 < q + ts.length ∧ q ≤ 6 ∧ st.a = p.1 ∧ r = 3 * st.a + 2 + st.bd ∧ st.bd ≤ 1 ∧
      st.lam0 = (if p.2 < 0 then -p.2 else p.2 / 2) := by
  unfold linStep at h
  by_cases hc : 6 < q + ts.length ∧ q ≤ 6
  · rw [dif_pos hc] at h
    dsimp only at h
    set p := ts[q + ts.length - 7]'(by omega)
    by_cases hr : r = 3 * p.1 + 2 + (if p.2 < 0 then 0 else 1)
    · rw [if_pos hr, Option.some.injEq] at h
      subst h
      exact ⟨p, List.getElem_mem _, hc.1, hc.2, rfl, hr, by dsimp only; split_ifs <;> omega, rfl⟩
    · rw [if_neg hr] at h; cases h
  · rw [dif_neg hc] at h; cases h

theorem pStep_spec {S : Sys} {j rs ts : ℕ} {σ : Bool} {q r : ℕ} {st : StepD}
    (h : pStep S j rs ts σ q r = some st) :
    (q = 3 ∨ q = 4 ∨ q = 7 ∨ q = 8) ∧ (st.a = rs ∨ st.a = ts) ∧ r = 3 * st.a + 2 + st.bd ∧
      st.bd ≤ 2 ∧
      (st.lam0 = kk * (dd - gOf S (j - S.lin.length)) ∨
        st.lam0 = kk * (gOf S (j - S.lin.length) + dd) / 2 ∨
        st.lam0 = 2 * gOf S (j - S.lin.length) * kk ∨
        st.lam0 = kk * (gOf S (j - S.lin.length + 1) + DD) / 2 ∨
        st.lam0 = kk * (DD - gOf S (j - S.lin.length + 1)) ∨
        st.lam0 = 2 * gOf S (j - S.lin.length + 1) * kk) := by
  unfold pStep at h
  dsimp only at h
  by_cases h3 : q = 3
  · rw [if_pos h3] at h
    by_cases hr : r = 3 * rs + 2 + (if σ then 0 else 1)
    · rw [if_pos hr, Option.some.injEq] at h
      subst h
      cases σ <;> simp at hr ⊢ <;> omega
    · rw [if_neg hr] at h; cases h
  rw [if_neg h3] at h
  by_cases h4 : q = 4
  · rw [if_pos h4] at h
    by_cases hr : r = 3 * rs + 4
    · rw [if_pos hr, Option.some.injEq] at h
      subst h
      simp; omega
    · rw [if_neg hr] at h; cases h
  rw [if_neg h4] at h
  by_cases h7 : q = 7
  · rw [if_pos h7] at h
    by_cases hr : r = 3 * ts + 2 + (if σ then 1 else 0)
    · rw [if_pos hr, Option.some.injEq] at h
      subst h
      cases σ <;> simp at hr ⊢ <;> omega
    · rw [if_neg hr] at h; cases h
  rw [if_neg h7] at h
  by_cases h8 : q = 8
  · rw [if_pos h8] at h
    by_cases hr : r = 3 * ts + 4
    · rw [if_pos hr, Option.some.injEq] at h
      subst h
      simp; omega
    · rw [if_neg hr] at h; cases h
  rw [if_neg h8] at h
  cases h

theorem bStep_spec {ts : ℕ} {σ : Bool} {q r : ℕ} {st : StepD} (h : bStep ts σ q r = some st) :
    q = 6 ∧ st.a = ts ∧ r = 3 * st.a + 2 + st.bd ∧ st.bd ≤ 1 ∧
      (st.lam0 = kk * DD ∨ st.lam0 = kk * DD / 2) := by
  unfold bStep at h
  dsimp only at h
  by_cases h6 : q = 6
  · rw [if_pos h6] at h
    by_cases hr : r = 3 * ts + 2 + (if σ then 0 else 1)
    · rw [if_pos hr, Option.some.injEq] at h
      subst h
      cases σ <;> simp at hr ⊢ <;> omega
    · rw [if_neg hr] at h; cases h
  · rw [if_neg h6] at h; cases h

/-- **Facts on a designated diagonal.** -/
theorem step_spec (hW : WF S n) {r s : ℕ} {st : StepD} (h : step S r s = some st) :
    st.a < n ∧ r = 3 * st.a + 2 + st.bd ∧ st.bd ≤ 2 ∧ 3 ≤ s ∧ s < W S ∧
    (st.lam0 = 1 / 4 ∨ st.lam0 = 1 / 2 ∨ st.lam0 = 1 ∨ (4 ≤ st.lam0 ∧ st.lam0 ≤ 18)) ∧
    ∃ z : ℤ, (Dlam S n : ℚ) * st.lam0 = z := by
  unfold step at h
  split_ifs at h with hs0
  dsimp only at h
  set j := (s - 1) / 12 with hj
  set q := s - 12 * j with hq
  have hq1 : 1 ≤ q := by omega
  have hsq : s = 12 * j + q := by omega
  rcases hb : (blocks S)[j]? with _ | b
  · rw [hb] at h; cases h
  rw [hb] at h
  have hjB := blocks_lt hb
  have hWdef : W S = 12 * nB S + 1 := rfl
  cases b with
  | lin l =>
    obtain ⟨-, hl⟩ := blocks_lin hb
    obtain ⟨p, hpm, hc1, hc2, ha, hr, hbd, hlam⟩ := linStep_spec h
    have hlen := (hW.len l hl).2
    refine ⟨ha ▸ hW.idx l hl p hpm, hr, by omega, by omega, by omega, ?_⟩
    have hv : st.lam0 = 1 / 4 ∨ st.lam0 = 1 / 2 ∨ st.lam0 = 1 := by
      rw [hlam]
      rcases hW.coef l hl p hpm with e | e | e | e <;> rw [e] <;> norm_num
    refine ⟨?_, int_of_lin hv⟩
    rcases hv with e | e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inl e))
  | fP rs ts σ =>
    obtain ⟨hlj, hmem, hev, hlt, -⟩ := blocks_fP hb
    obtain ⟨hrs, hts⟩ := hW.fs _ hmem
    obtain ⟨hq4, ha, hr, hbd, hlam⟩ := pStep_spec h
    have hT1 : j - S.lin.length < nT S := by omega
    obtain ⟨b1, b2, b3, -, -, -, -⟩ := bound_tri (S := S) hT1
    obtain ⟨-, -, c3, c4, c5, -, -⟩ := bound_tri (S := S) hlt
    obtain ⟨z1, z2, z3, -, -, -, -⟩ := int_tri (S := S) (n := n) (j - S.lin.length)
    obtain ⟨-, -, z3', z4, z5, -, -⟩ := int_tri (S := S) (n := n) (j - S.lin.length + 1)
    refine ⟨by rcases ha with e | e <;> rw [e] <;> assumption, hr, hbd, by omega, by omega, ?_⟩
    rcases hlam with e | e | e | e | e | e <;> rw [e] <;>
      exact ⟨Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith⟩)), by assumption⟩
  | fB rs ts σ =>
    obtain ⟨-, hmem⟩ := blocks_fB hb
    obtain ⟨-, hts⟩ := hW.fs _ hmem
    obtain ⟨hq6, ha, hr, hbd, hlam⟩ := bStep_spec h
    have hnT : 0 < nT S := by unfold nT; have := List.length_pos_of_mem hmem; omega
    obtain ⟨-, -, -, -, -, b6, b7⟩ := bound_tri (S := S) hnT
    obtain ⟨-, -, -, -, -, z6, z7⟩ := int_tri (S := S) (n := n) 0
    refine ⟨by rw [ha]; exact hts, hr, by omega, by omega, by omega, ?_⟩
    rcases hlam with e | e <;> rw [e] <;>
      exact ⟨Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith⟩)), by assumption⟩

end Hull.Cham.Lay
