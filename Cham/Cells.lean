import Cham.Cell
import Cham.ConcreteOK

/-!
# The grid pieces at scale `τ`

One family of cells covers both the zero tiling (`τ = hc = 0`, no roofs) and the output pieces
(`hc = τ`, roofs on the posts and vertical outputs). The horizontal seams use the slopes
`λ(τ) = λ₀ + λ₁ τ`; undesignated diagonals and the sides of paired rows facing the walls are
recessed by `hc`; the first row starts at the floors `-(a τ² + b τ⁴)`; the top row ends at
`H - hc`.
-/

namespace Hull.Cham.Lay

open Sig

variable (S : Sys) (n : ℕ)

/-- The slopes and horizontal seams at scale `τ`. -/
def lamt (τ : ℚ) (r s : ℕ) : ℚ := lamT S n r s τ

def Yt (τ : ℚ) (r s : ℕ) : ℚ := Yq S n (lamt S n τ) r s

/-- The recession of the diagonal at the junction `(r, s)`. -/
def del (hc : ℚ) (r s : ℕ) : ℚ := if (step S r s).isSome then 0 else hc

/-- Rows `3a + 2, 3a + 3` carry the signal `a` and are recessed at the walls. -/
def paired (r : ℕ) : Prop := 2 ≤ r ∧ r ≤ 3 * n ∧ r % 3 ≠ 1

instance (r : ℕ) : Decidable (paired n r) := by unfold paired; infer_instance

/-- The anchor at the seam `r = 3a + 3`. -/
def ancOf (r : ℕ) : Option ℕ := if r % 3 = 0 ∧ 3 ≤ r ∧ r ≤ 3 * n then some (r / 3 - 1) else none

/-- The top triangle at the column seam `s`. -/
def triOf (s : ℕ) : Option ℕ :=
  if s % 12 = 4 ∧ S.lin.length ≤ s / 12 ∧ (s / 12 - S.lin.length) % 2 = 0 ∧
      s / 12 - S.lin.length < nT S then some (s / 12 - S.lin.length)
  else if s % 12 = 8 ∧ S.lin.length ≤ s / 12 ∧ (s / 12 - S.lin.length) % 2 = 0 ∧
      s / 12 - S.lin.length + 1 < nT S then some (s / 12 - S.lin.length + 1)
  else none

/-- The floor of column `s` at scale `τ`. -/
def fl (τ : ℚ) (s : ℕ) : ℚ := (floor S s).1 * τ ^ 2 + (floor S s).2 * τ ^ 4

/-- The height of a roof tip above `H`. -/
def tipY (τ : ℚ) (s : ℕ) : ℚ := τ * (s + 1 / 2) * (W S - s - 1 / 2)

/-- **The cell `(s, r)`** at scale `τ` with clearance `hc`; `out` puts on the roofs. -/
def cg (τ hc : ℚ) (out : Bool) (s r : ℕ) : CellG where
  xL := if paired n r ∧ s = 0 then hc else Xq S n r s
  xR := if paired n r ∧ s + 1 = W S then W S - hc else Xq S n r (s + 1)
  yB := if r = 0 then -fl S τ s else Yt S n τ r s
  yT := if r + 1 = H n then H n - hc else Yt S n τ (r + 1) s
  sw := if 1 ≤ r ∧ 1 ≤ s then
      some (Xq S n (r - 1) s + del S hc r s / lamt S n τ r s, Yt S n τ r (s - 1) + del S hc r s)
    else if s = 0 then
      (ancOf n r).map fun a => (aL S n a / 5, Yt S n τ r 0 + 1 / 5 - hc / aL S n a)
    else none
  se := if s + 1 = W S then
      (ancOf n r).map fun a => (W S - aR S n a / 5, Yt S n τ r (W S - 1) + 1 / 5 - hc / aR S n a)
    else none
  ne := if r + 1 < H n ∧ s + 1 < W S then
      some (Yt S n τ (r + 1) (s + 1) - del S hc (r + 1) (s + 1),
        Xq S n (r + 1) (s + 1) - del S hc (r + 1) (s + 1) / lamt S n τ (r + 1) (s + 1))
    else if s + 1 = W S then
      (ancOf n (r + 1)).map fun a =>
        (Yt S n τ (r + 1) (W S - 1) - 1 / 5 + hc / aR S n a, W S - aR S n a / 5)
    else if r + 1 = H n then
      (triOf S (s + 1)).map fun j => (H n - 1 / 5, Xq S n (H n - 1) (s + 1) - (1 / 5 - hc) / gOf S j)
    else none
  nw := if s = 0 then
      (ancOf n (r + 1)).map fun a => (aL S n a / 5, Yt S n τ (r + 1) 0 - 1 / 5 + hc / aL S n a)
    else if r + 1 = H n then
      (triOf S s).map fun j => (Xq S n (H n - 1) s + (1 / 5 - hc) / gOf S j, H n - 1 / 5)
    else none
  roof := if out ∧ r + 1 = H n ∧ top S s ≠ .plain then some (s + 1 / 2, H n + tipY S τ s) else none

/-! ## Bounds at small scale -/

/-- The scale bound: `τ, hc ≤ κ = α / 1000`. -/
def κ : ℚ := alpha S / 1000

variable {S n}

theorem κ_pos : 0 < κ S := by unfold κ; have := alpha_pos (S := S); positivity

theorem κ_le : κ S ≤ 1 / (10 ^ 12 * W S) := by
  unfold κ alpha
  have := W_pos (S := S)
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem κ_le' : κ S ≤ 1 / 10 ^ 12 := by
  have h := κ_le (S := S)
  have hW : (1 : ℚ) ≤ W S := by exact_mod_cast (show 1 ≤ W S by unfold W; omega)
  calc κ S ≤ 1 / (10 ^ 12 * W S) := h
    _ ≤ 1 / 10 ^ 12 := by
      rw [div_le_div_iff₀ (by have := W_pos (S := S); positivity) (by norm_num)]; nlinarith

theorem sCo_abs (j : ℕ) (hj : 12 * j < W S) : |sCo S j| ≤ W S + 9 := by
  unfold sCo
  have : (12 * j : ℚ) < W S := by exact_mod_cast hj
  have : (0 : ℚ) ≤ j := by positivity
  rw [abs_le]; constructor <;> linarith

theorem step_lam1 {r s : ℕ} {st : StepD} (h : step S r s = some st) :
    |st.lam1| ≤ 3 * (W S + 9) := by
  unfold step at h
  split_ifs at h with hs0
  dsimp only at h
  set j := (s - 1) / 12 with hj
  set q := s - 12 * j with hq
  have hkk : kk = 105 / 44 := rfl
  have hW : (0 : ℚ) ≤ W S := by positivity
  rcases hb : (blocks S)[j]? with _ | b
  · rw [hb] at h; cases h
  rw [hb] at h
  have hjB := blocks_lt hb
  have hjW : 12 * j < W S := by unfold W; omega
  have hc := sCo_abs (S := S) j hjW
  cases b with
  | lin l =>
    have h' : linStep l.terms q r = some st := h
    unfold linStep at h'
    split_ifs at h'
    simp at h'
    rw [← h'.2]; simp; positivity
  | fP rs ts σ =>
    have h' : pStep S j rs ts σ q r = some st := h
    clear h
    unfold pStep at h'
    dsimp only at h'
    have h1 : |kk * sCo S j| ≤ 3 * (W S + 9) := by
      rw [abs_mul, hkk, abs_of_pos (by norm_num)]; nlinarith [abs_nonneg (sCo S j)]
    split_ifs at h' <;> cases σ <;> simp at h' <;> subst h' <;> simp only [abs_neg] <;>
      first
        | exact h1
        | (rw [show |kk * sCo S j / 2| = |kk * sCo S j| / 2 by rw [abs_div]; norm_num]; linarith [abs_nonneg (kk * sCo S j)])
        | (simp; positivity)
  | fB rs ts σ =>
    have h' : bStep ts σ q r = some st := h
    clear h
    unfold bStep at h'
    dsimp only at h'
    split_ifs at h' <;> cases σ <;> simp at h' <;> subst h' <;> simp [hkk] <;>
      (rw [abs_of_pos (by norm_num)]; linarith)

/-- Small scale and clearance. -/
structure Sm (S : Sys) (τ hc : ℚ) : Prop where
  τ0 : 0 ≤ τ
  τκ : τ ≤ κ S
  h0 : 0 ≤ hc
  hκ : hc ≤ κ S

theorem lamt_bd (hW : WF S n) {τ hc : ℚ} (hs : Sm S τ hc) {r s : ℕ} (hr : 1 ≤ r) (hrH : r < H n)
    (h1 : 1 ≤ s) (hsW : s < W S) : 1 / 5 ≤ lamt S n τ r s ∧ lamt S n τ r s ≤ 19 := by
  unfold lamt lamT
  rcases hst : step S r s with _ | st
  · obtain ⟨u1, u2⟩ := lamU_mem (S := S) (n := n) hr hrH h1 hsW
    show 1 / 5 ≤ lamU S n r s ∧ lamU S n r s ≤ 19
    constructor <;> linarith
  · obtain ⟨-, -, -, -, -, hv, -⟩ := step_spec hW hst
    have hl1 := step_lam1 hst
    have hτ : |st.lam1 * τ| ≤ 1 / 1000 := by
      rw [abs_mul, abs_of_nonneg hs.τ0]
      have hk := κ_le (S := S)
      have hWp := W_pos (S := S)
      have h1W : (1 : ℚ) ≤ W S := by exact_mod_cast (show 1 ≤ W S by unfold W; omega)
      calc |st.lam1| * τ ≤ 3 * (W S + 9) * (1 / (10 ^ 12 * W S)) :=
            mul_le_mul hl1 (hs.τκ.trans hk) hs.τ0 (by positivity)
        _ ≤ 1 / 1000 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have := abs_le.1 hτ
    show 1 / 5 ≤ st.lam0 + st.lam1 * τ ∧ st.lam0 + st.lam1 * τ ≤ 19
    rcases hv with e | e | e | ⟨e1, e2⟩
    · rw [e]; constructor <;> linarith
    · rw [e]; constructor <;> linarith
    · rw [e]; constructor <;> linarith
    · constructor <;> linarith

theorem lamt_pos (hW : WF S n) {τ hc : ℚ} (hs : Sm S τ hc) {r s : ℕ} (hr : 1 ≤ r) (hrH : r < H n)
    (h1 : 1 ≤ s) (hsW : s < W S) : 0 < lamt S n τ r s := by
  have := (lamt_bd hW hs hr hrH h1 hsW).1; linarith

theorem Yt_zero (τ : ℚ) (s : ℕ) : Yt S n τ 0 s = 0 := Yq_zero _ s

theorem Yt_H (τ : ℚ) (s : ℕ) : Yt S n τ (H n) s = H n := Yq_H _ s

theorem Yt_step (τ : ℚ) {r s : ℕ} (hr : 1 ≤ r) (hrH : r < H n) (h1 : 1 ≤ s) (hsW : s < W S) :
    Yt S n τ r (s - 1) - Yt S n τ r s = lamt S n τ r s * par S n (rkL S r s) :=
  Yq_step _ hr hrH h1 hsW

theorem Yt_lt (hW : WF S n) {τ hc : ℚ} (hs : Sm S τ hc) {r s : ℕ} (hr : 1 ≤ r) (hrH : r < H n)
    (h1 : 1 ≤ s) (hsW : s < W S) : Yt S n τ r s < Yt S n τ r (s - 1) := by
  have := Yt_step (S := S) (n := n) τ hr hrH h1 hsW
  have := mul_pos (lamt_pos hW hs hr hrH h1 hsW) (par_pos (S := S) (n := n) (rkL S r s))
  linarith

theorem Xq_lt {r s : ℕ} (hr : 1 ≤ r) (hrH : r < H n) (h1 : 1 ≤ s) (hsW : s < W S) :
    Xq S n r s < Xq S n (r - 1) s := by
  have := Xq_step (S := S) (n := n) hr hrH h1 hsW
  have := par_pos (S := S) (n := n) (rkL S r s)
  linarith

theorem nearYt (hW : WF S n) {τ hc : ℚ} (hs : Sm S τ hc) (r s : ℕ) :
    |Yt S n τ r s - r| ≤ βq S n := by
  have hW2 : 2 ≤ W S := by have := W_ge hW; omega
  have e : Yt S n τ r s - r = ∑ q ∈ Par (W S) (H n),
      if q.2 = r ∧ q.1 ≤ s then aY (lamt S n τ) q * (1 / (Nb S n : ℚ)) ^ rkY S n q else 0 := by
    unfold Yt Yq par; ring
  rw [e]
  have hx : (1 : ℚ) / Nb S n ≤ 1 / 2 := by
    rw [div_le_div_iff₀ Nb_pos (by norm_num)]
    have := Nb_ge (S := S) (n := n)
    have : (1 : ℚ) ≤ (W S + 1) * (H n + 1) := by
      have : (0 : ℚ) ≤ (W S : ℚ) * H n + W S + H n := by positivity
      nlinarith
    nlinarith
  have hx0 : (0 : ℚ) ≤ 1 / Nb S n := by have := Nb_pos (S := S) (n := n); positivity
  have hC : ∀ q ∈ Par (W S) (H n), |aY (lamt S n τ) q| ≤ 19 := by
    intro q hq
    rw [mem_par] at hq
    unfold aY
    split_ifs with h
    · norm_num
    · obtain ⟨h1, h2⟩ := lamt_bd hW hs (r := q.2) (s := q.1) hq.2.1 hq.2.2 (by omega) hq.1
      rw [abs_neg, abs_of_pos (by linarith)]; exact h2
  refine (abs_sum_le (rkY_inj hW2) (fun q hq => rkY_pos hq) hx0 hx (C := 19)
    (by norm_num) hC _).trans ?_
  exact inv_Nb_le 19 (by norm_num) (by norm_num)

theorem del_bd {hc : ℚ} (h0 : 0 ≤ hc) (r s : ℕ) : 0 ≤ del S hc r s ∧ del S hc r s ≤ hc := by
  unfold del; split_ifs <;> constructor <;> linarith

theorem del_div (hW : WF S n) {τ hc : ℚ} (hs : Sm S τ hc) {r s : ℕ} (hr : 1 ≤ r) (hrH : r < H n)
    (h1 : 1 ≤ s) (hsW : s < W S) :
    0 ≤ del S hc r s / lamt S n τ r s ∧ del S hc r s / lamt S n τ r s ≤ 5 * hc := by
  obtain ⟨l1, -⟩ := lamt_bd hW hs hr hrH h1 hsW
  obtain ⟨d0, d1⟩ := del_bd (S := S) hs.h0 r s
  have hl : 0 < lamt S n τ r s := by linarith
  refine ⟨div_nonneg d0 hl.le, ?_⟩
  rw [div_le_iff₀ hl]; nlinarith

theorem βq_le' (hW : WF S n) : βq S n ≤ 1 / 2000 := βq_le hW

theorem anc_small (hW : WF S n) {τ hc : ℚ} (hs : Sm S τ hc) {a : ℕ} (ha : a < n) :
    hc < aL S n a / 5 ∧ 0 ≤ hc / aL S n a ∧ hc / aL S n a ≤ 1 / 500 ∧ aL S n a / 5 ≤ 1 / 1000 ∧
    hc < aR S n a / 5 ∧ 0 ≤ hc / aR S n a ∧ hc / aR S n a ≤ 1 / 500 ∧ aR S n a / 5 ≤ 1 / 1000 := by
  obtain ⟨l1, l2⟩ := aL_mem hW ha
  obtain ⟨r1, r2⟩ := aR_mem hW ha
  have hα := alpha_pos (S := S)
  have hα1 := alpha_le (S := S)
  have hk : hc ≤ alpha S / 1000 := hs.hκ
  have hL : 0 < aL S n a := by linarith
  have hR : 0 < aR S n a := by linarith
  refine ⟨by linarith, div_nonneg hs.h0 hL.le, ?_, by linarith, by linarith,
    div_nonneg hs.h0 hR.le, ?_, by linarith⟩
  · rw [div_le_iff₀ hL]; nlinarith
  · rw [div_le_iff₀ hR]; nlinarith

theorem tri_small {τ hc : ℚ} (hs : Sm S τ hc) {j : ℕ} (hj : j < nT S) :
    1 / 7 ≤ (1 / 5 - hc) / gOf S j ∧ (1 / 5 - hc) / gOf S j ≤ 1 / 5 := by
  have g1 := gOf_gt (S := S) j
  have g2 := gOf_lt hj
  have hk := κ_le' (S := S)
  have hc1 : hc ≤ 1 / 10 ^ 12 := hs.hκ.trans hk
  have hg : 0 < gOf S j := by linarith
  constructor
  · rw [le_div_iff₀ hg]; nlinarith [hs.h0]
  · rw [div_le_iff₀ hg]; nlinarith [hs.h0]

theorem floor_bd (hW : WF S n) (s : ℕ) : |(floor S s).1| ≤ Mf ∧ |(floor S s).2| ≤ 4 := by
  unfold floor
  dsimp only
  have hM : (0 : ℚ) ≤ Mf := by unfold Mf; norm_num
  rcases hb : (blocks S)[s / 12]? with _ | b
  · simp [hM]
  · cases b with
    | lin l =>
      obtain ⟨-, hl⟩ := blocks_lin hb
      dsimp only
      split_ifs
      · exact ⟨(hW.c1 l hl).trans (by unfold Mf; norm_num), hW.c2 l hl⟩
      · simp [abs_of_nonneg hM]
      · simp [hM]
    | fP _ _ _ =>
      dsimp only
      split_ifs <;> simp [abs_of_nonneg hM, hM]
    | fB _ _ _ =>
      dsimp only
      split_ifs <;> simp [abs_of_nonneg hM, hM]

theorem fl_small (hW : WF S n) {τ hc : ℚ} (hs : Sm S τ hc) (s : ℕ) : |fl S τ s| ≤ 1 / 1000 := by
  obtain ⟨b1, b2⟩ := floor_bd hW s
  have hk := κ_le' (S := S)
  have hτ1 : τ ≤ 1 / 10 ^ 12 := hs.τκ.trans hk
  have hτ0 := hs.τ0
  have hMf : (Mf : ℚ) = 100000 := rfl
  unfold fl
  have e2 : τ ^ 2 ≤ 1 / 10 ^ 24 := by
    calc τ ^ 2 ≤ (1 / 10 ^ 12) ^ 2 := pow_le_pow_left₀ hτ0 hτ1 2
      _ = 1 / 10 ^ 24 := by norm_num
  have e4 : τ ^ 4 ≤ 1 / 10 ^ 24 := by
    calc τ ^ 4 ≤ τ ^ 2 := pow_le_pow_of_le_one hτ0 (by linarith) (by norm_num)
      _ ≤ _ := e2
  have t2 : 0 ≤ τ ^ 2 := by positivity
  have t4 : 0 ≤ τ ^ 4 := by positivity
  have hM0 : (0 : ℚ) ≤ Mf := by rw [hMf]; norm_num
  calc |(floor S s).1 * τ ^ 2 + (floor S s).2 * τ ^ 4|
      ≤ |(floor S s).1| * τ ^ 2 + |(floor S s).2| * τ ^ 4 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg t2, abs_of_nonneg t4]
    _ ≤ Mf * (1 / 10 ^ 24) + 4 * (1 / 10 ^ 24) := by
        gcongr
    _ ≤ 1 / 1000 := by rw [hMf]; norm_num

theorem ancOf_spec {r a : ℕ} (h : ancOf n r = some a) : r = 3 * a + 3 ∧ a < n := by
  unfold ancOf at h
  split_ifs at h with hc
  simp only [Option.some.injEq] at h
  omega

theorem triOf_spec {s j : ℕ} (h : triOf S s = some j) : j < nT S ∧ triSeam S j = s := by
  unfold triOf at h
  split_ifs at h with h1 h2 <;> simp only [Option.some.injEq] at h <;>
    refine ⟨by omega, ?_⟩ <;> unfold triSeam triBlock <;> split_ifs <;> omega

theorem top_spec {s : ℕ} (h : top S s ≠ .plain) : s % 12 = 0 ∨ s % 12 = 6 := by
  by_contra hc
  push Not at hc
  apply h
  unfold top
  rw [if_neg hc.1]
  rcases (blocks S)[s / 12]? with _ | b
  · rfl
  · cases b <;> simp [hc.2]

theorem triOf_none_of_top {s : ℕ} (h : s % 12 ≠ 4 ∧ s % 12 ≠ 8) : triOf S s = none := by
  unfold triOf; split_ifs with h1 h2
  · exfalso; omega
  · exfalso; omega
  · rfl

/-! ## The cells are good -/

/-- The numbers used for the order conditions. -/
theorem ctx (hW : WF S n) {τ hc : ℚ} (hs : Sm S τ hc) :
    (∀ r s, Xq S n r s ≤ s + 1 / 2000 ∧ (s : ℚ) - 1 / 2000 ≤ Xq S n r s) ∧
    (∀ r s, Yt S n τ r s ≤ r + 1 / 2000 ∧ (r : ℚ) - 1 / 2000 ≤ Yt S n τ r s) ∧
    hc ≤ 1 / 10 ^ 12 ∧ 0 ≤ hc := by
  have hW2 : 2 ≤ W S := by have := W_ge hW; omega
  have hβ := βq_le hW
  refine ⟨fun r s => ?_, fun r s => ?_, hs.hκ.trans κ_le', hs.h0⟩
  · have := abs_le.1 (nearX_q (n := n) r s hW2); constructor <;> linarith
  · have := abs_le.1 (nearYt hW hs r s); constructor <;> linarith

theorem paired_of_anc {r a : ℕ} (h : ancOf n r = some a) : paired n r ∧ paired n (r - 1) := by
  obtain ⟨h1, h2⟩ := ancOf_spec h
  unfold paired; omega

variable {τ hc : ℚ} {out : Bool} {s r : ℕ}

/-! ### The sides -/

theorem cg_xL (hW : WF S n) (hs : Sm S τ hc) :
    (s : ℚ) - 1 / 2000 ≤ (cg S n τ hc out s r).xL ∧ (cg S n τ hc out s r).xL ≤ s + 1 / 2000 := by
  obtain ⟨hX, -, hc1, hc0⟩ := ctx hW hs
  show (s : ℚ) - 1 / 2000 ≤ (if paired n r ∧ s = 0 then hc else Xq S n r s) ∧
    (if paired n r ∧ s = 0 then hc else Xq S n r s) ≤ s + 1 / 2000
  split_ifs with h
  · rw [h.2]; push_cast; constructor <;> linarith
  · exact ⟨(hX r s).2, (hX r s).1⟩

theorem cg_xR (hW : WF S n) (hs : Sm S τ hc) :
    (s : ℚ) + 1 - 1 / 2000 ≤ (cg S n τ hc out s r).xR ∧
      (cg S n τ hc out s r).xR ≤ s + 1 + 1 / 2000 := by
  obtain ⟨hX, -, hc1, hc0⟩ := ctx hW hs
  show (s : ℚ) + 1 - 1 / 2000 ≤ (if paired n r ∧ s + 1 = W S then (W S : ℚ) - hc else Xq S n r (s + 1)) ∧
    (if paired n r ∧ s + 1 = W S then (W S : ℚ) - hc else Xq S n r (s + 1)) ≤ s + 1 + 1 / 2000
  split_ifs with h
  · have e : (W S : ℚ) = s + 1 := by rw [← h.2]; push_cast; ring
    rw [e]; constructor <;> linarith
  · have h1 := hX r (s + 1)
    push_cast at h1
    exact ⟨h1.2, h1.1⟩

theorem cg_yB (hW : WF S n) (hs : Sm S τ hc) :
    (r : ℚ) - 1 / 1000 ≤ (cg S n τ hc out s r).yB ∧ (cg S n τ hc out s r).yB ≤ r + 1 / 1000 := by
  obtain ⟨-, hY, hc1, hc0⟩ := ctx hW hs
  have hfl := abs_le.1 (fl_small hW hs s)
  show (r : ℚ) - 1 / 1000 ≤ (if r = 0 then -fl S τ s else Yt S n τ r s) ∧
    (if r = 0 then -fl S τ s else Yt S n τ r s) ≤ r + 1 / 1000
  split_ifs with h
  · rw [h]; push_cast; constructor <;> linarith
  · have := hY r s; constructor <;> linarith

theorem cg_yT (hW : WF S n) (hs : Sm S τ hc) :
    (r : ℚ) + 1 - 1 / 2000 ≤ (cg S n τ hc out s r).yT ∧
      (cg S n τ hc out s r).yT ≤ r + 1 + 1 / 2000 := by
  obtain ⟨-, hY, hc1, hc0⟩ := ctx hW hs
  show (r : ℚ) + 1 - 1 / 2000 ≤ (if r + 1 = H n then (H n : ℚ) - hc else Yt S n τ (r + 1) s) ∧
    (if r + 1 = H n then (H n : ℚ) - hc else Yt S n τ (r + 1) s) ≤ r + 1 + 1 / 2000
  split_ifs with h
  · have e : (H n : ℚ) = r + 1 := by rw [← h]; push_cast; ring
    rw [e]; constructor <;> linarith
  · have h1 := hY (r + 1) s
    push_cast at h1
    exact ⟨h1.2, h1.1⟩

/-! ### The cuts -/

theorem cg_sw :
    (cg S n τ hc out s r).sw = none ∨
    (1 ≤ r ∧ 1 ≤ s ∧ (cg S n τ hc out s r).sw =
      some (Xq S n (r - 1) s + del S hc r s / lamt S n τ r s, Yt S n τ r (s - 1) + del S hc r s)) ∨
    (∃ a, s = 0 ∧ ancOf n r = some a ∧
      (cg S n τ hc out s r).sw = some (aL S n a / 5, Yt S n τ r 0 + 1 / 5 - hc / aL S n a)) := by
  show (if 1 ≤ r ∧ 1 ≤ s then _ else if s = 0 then _ else none) = none ∨ _
  split_ifs with h1 h2
  · exact Or.inr (Or.inl ⟨h1.1, h1.2, by simp only [cg, if_pos h1]⟩)
  · rcases ha : ancOf n r with _ | a
    · left; simp
    · exact Or.inr (Or.inr ⟨a, h2, rfl, by simp only [cg, if_neg h1, if_pos h2, ha, Option.map_some]⟩)
  · exact Or.inl rfl

theorem cg_se :
    (cg S n τ hc out s r).se = none ∨
    (∃ a, s + 1 = W S ∧ ancOf n r = some a ∧ (cg S n τ hc out s r).se =
      some (W S - aR S n a / 5, Yt S n τ r (W S - 1) + 1 / 5 - hc / aR S n a)) := by
  show (if s + 1 = W S then _ else none) = none ∨ _
  split_ifs with h1
  · rcases ha : ancOf n r with _ | a
    · left; simp
    · exact Or.inr ⟨a, h1, rfl, by simp only [cg, if_pos h1, ha, Option.map_some]⟩
  · exact Or.inl rfl

theorem cg_ne :
    (cg S n τ hc out s r).ne = none ∨
    (r + 1 < H n ∧ s + 1 < W S ∧ (cg S n τ hc out s r).ne =
      some (Yt S n τ (r + 1) (s + 1) - del S hc (r + 1) (s + 1),
        Xq S n (r + 1) (s + 1) - del S hc (r + 1) (s + 1) / lamt S n τ (r + 1) (s + 1))) ∨
    (∃ a, s + 1 = W S ∧ ancOf n (r + 1) = some a ∧ (cg S n τ hc out s r).ne =
      some (Yt S n τ (r + 1) (W S - 1) - 1 / 5 + hc / aR S n a, W S - aR S n a / 5)) ∨
    (∃ j, r + 1 = H n ∧ triOf S (s + 1) = some j ∧ (cg S n τ hc out s r).ne =
      some ((H n : ℚ) - 1 / 5, Xq S n (H n - 1) (s + 1) - (1 / 5 - hc) / gOf S j)) := by
  show (if r + 1 < H n ∧ s + 1 < W S then _ else if s + 1 = W S then _ else
    if r + 1 = H n then _ else none) = none ∨ _
  split_ifs with h1 h2 h3
  · exact Or.inr (Or.inl ⟨h1.1, h1.2, by simp only [cg, if_pos h1]⟩)
  · rcases ha : ancOf n (r + 1) with _ | a
    · left; simp
    · exact Or.inr (Or.inr (Or.inl ⟨a, h2, rfl, by
        simp only [cg, if_neg h1, if_pos h2, ha, Option.map_some]⟩))
  · rcases ha : triOf S (s + 1) with _ | j
    · left; simp
    · exact Or.inr (Or.inr (Or.inr ⟨j, h3, rfl, by
        simp only [cg, if_neg h1, if_neg h2, if_pos h3, ha, Option.map_some]⟩))
  · exact Or.inl rfl

theorem cg_nw :
    (cg S n τ hc out s r).nw = none ∨
    (∃ a, s = 0 ∧ ancOf n (r + 1) = some a ∧ (cg S n τ hc out s r).nw =
      some (aL S n a / 5, Yt S n τ (r + 1) 0 - 1 / 5 + hc / aL S n a)) ∨
    (∃ j, s ≠ 0 ∧ r + 1 = H n ∧ triOf S s = some j ∧ (cg S n τ hc out s r).nw =
      some (Xq S n (H n - 1) s + (1 / 5 - hc) / gOf S j, (H n : ℚ) - 1 / 5)) := by
  show (if s = 0 then _ else if r + 1 = H n then _ else none) = none ∨ _
  split_ifs with h1 h2
  · rcases ha : ancOf n (r + 1) with _ | a
    · left; simp
    · exact Or.inr (Or.inl ⟨a, h1, rfl, by simp only [cg, if_pos h1, ha, Option.map_some]⟩)
  · rcases ha : triOf S s with _ | j
    · left; simp
    · exact Or.inr (Or.inr ⟨j, h1, h2, rfl, by
        simp only [cg, if_neg h1, if_pos h2, ha, Option.map_some]⟩)
  · exact Or.inl rfl

/-! ### The ends of the sides -/

theorem cg_b0 (hW : WF S n) (hs : Sm S τ hc) (hsW : s < W S) (hrH : r < H n) :
    (cg S n τ hc out s r).b0 ≤ s + 1 / 100 := by
  obtain ⟨hX, hY, hc1, hc0⟩ := ctx hW hs
  unfold CellG.b0
  rcases cg_sw (S := S) (n := n) (τ := τ) (hc := hc) (out := out) (s := s) (r := r) with
    h | ⟨h1, h2, h⟩ | ⟨a, h0, ha, h⟩ <;> rw [h]
  · simp only [Option.map_none, Option.getD_none]; have := (cg_xL hW hs (out := out) (s := s) (r := r)).2; linarith
  · obtain ⟨d0, d1⟩ := del_div hW hs h1 hrH h2 hsW
    simp only [Option.map_some, Option.getD_some]
    have := (hX (r - 1) s).1; linarith
  · obtain ⟨-, ha'⟩ := ancOf_spec ha
    obtain ⟨-, -, -, h4, -⟩ := anc_small hW hs ha'
    simp only [Option.map_some, Option.getD_some]
    have : (0 : ℚ) ≤ s := by positivity
    linarith

theorem cg_b1 (hW : WF S n) (hs : Sm S τ hc) :
    (s : ℚ) + 99 / 100 ≤ (cg S n τ hc out s r).b1 := by
  unfold CellG.b1
  rcases cg_se (S := S) (n := n) (τ := τ) (hc := hc) (out := out) (s := s) (r := r) with
    h | ⟨a, h1, ha, h⟩ <;> rw [h]
  · simp only [Option.map_none, Option.getD_none]; have := (cg_xR hW hs (out := out) (s := s) (r := r)).1; linarith
  · obtain ⟨-, ha'⟩ := ancOf_spec ha
    obtain ⟨-, -, -, -, -, -, -, h4⟩ := anc_small hW hs ha'
    simp only [Option.map_some, Option.getD_some]
    have e : (W S : ℚ) = s + 1 := by rw [← h1]; push_cast; ring
    rw [e]; linarith

theorem cg_r0 (hW : WF S n) (hs : Sm S τ hc) :
    (cg S n τ hc out s r).r0 ≤ r + 21 / 100 := by
  obtain ⟨hX, hY, hc1, hc0⟩ := ctx hW hs
  unfold CellG.r0
  rcases cg_se (S := S) (n := n) (τ := τ) (hc := hc) (out := out) (s := s) (r := r) with
    h | ⟨a, h1, ha, h⟩ <;> rw [h]
  · simp only [Option.map_none, Option.getD_none]; have := (cg_yB hW hs (out := out) (s := s) (r := r)).2; linarith
  · obtain ⟨-, ha'⟩ := ancOf_spec ha
    obtain ⟨-, -, -, -, -, h5, -, -⟩ := anc_small hW hs ha'
    simp only [Option.map_some, Option.getD_some]
    have := (hY r (W S - 1)).1; linarith

theorem cg_r1 (hW : WF S n) (hs : Sm S τ hc) :
    (r : ℚ) + 79 / 100 ≤ (cg S n τ hc out s r).r1 := by
  obtain ⟨hX, hY, hc1, hc0⟩ := ctx hW hs
  unfold CellG.r1
  rcases cg_ne (S := S) (n := n) (τ := τ) (hc := hc) (out := out) (s := s) (r := r) with
    h | ⟨h1, h2, h⟩ | ⟨a, h1, ha, h⟩ | ⟨j, h1, hj, h⟩ <;> rw [h]
  · simp only [Option.map_none, Option.getD_none]; have := (cg_yT hW hs (out := out) (s := s) (r := r)).1; linarith
  · obtain ⟨d0, d1⟩ := del_bd (S := S) hc0 (r + 1) (s + 1)
    simp only [Option.map_some, Option.getD_some]
    have := (hY (r + 1) (s + 1)).2; push_cast at this; linarith
  · obtain ⟨-, ha'⟩ := ancOf_spec ha
    obtain ⟨-, -, -, -, -, h5, -, -⟩ := anc_small hW hs ha'
    simp only [Option.map_some, Option.getD_some]
    have := (hY (r + 1) (W S - 1)).2; push_cast at this; linarith
  · simp only [Option.map_some, Option.getD_some]
    have e : (H n : ℚ) = r + 1 := by rw [← h1]; push_cast; ring
    rw [e]; linarith

theorem cg_t1 (hW : WF S n) (hs : Sm S τ hc) :
    (cg S n τ hc out s r).t1 ≤ s + 21 / 100 := by
  obtain ⟨hX, hY, hc1, hc0⟩ := ctx hW hs
  unfold CellG.t1
  rcases cg_nw (S := S) (n := n) (τ := τ) (hc := hc) (out := out) (s := s) (r := r) with
    h | ⟨a, h0, ha, h⟩ | ⟨j, h0, h1, hj, h⟩ <;> rw [h]
  · simp only [Option.map_none, Option.getD_none]; have := (cg_xL hW hs (out := out) (s := s) (r := r)).2; linarith
  · obtain ⟨-, ha'⟩ := ancOf_spec ha
    obtain ⟨-, -, -, h4, -⟩ := anc_small hW hs ha'
    simp only [Option.map_some, Option.getD_some]
    have : (0 : ℚ) ≤ s := by positivity
    linarith
  · obtain ⟨hj1, -⟩ := triOf_spec hj
    obtain ⟨-, g2⟩ := tri_small (S := S) hs hj1
    simp only [Option.map_some, Option.getD_some]
    have := (hX (H n - 1) s).1; linarith

theorem cg_t0 (hW : WF S n) (hs : Sm S τ hc) :
    (s : ℚ) + 79 / 100 ≤ (cg S n τ hc out s r).t0 := by
  obtain ⟨hX, hY, hc1, hc0⟩ := ctx hW hs
  unfold CellG.t0
  rcases cg_ne (S := S) (n := n) (τ := τ) (hc := hc) (out := out) (s := s) (r := r) with
    h | ⟨h1, h2, h⟩ | ⟨a, h1, ha, h⟩ | ⟨j, h1, hj, h⟩ <;> rw [h]
  · simp only [Option.map_none, Option.getD_none]; have := (cg_xR hW hs (out := out) (s := s) (r := r)).1; linarith
  · obtain ⟨d0, d1⟩ := del_div hW hs (by omega) h1 (by omega) h2 (τ := τ)
    simp only [Option.map_some, Option.getD_some]
    have := (hX (r + 1) (s + 1)).2; push_cast at this; linarith
  · obtain ⟨-, ha'⟩ := ancOf_spec ha
    obtain ⟨-, -, -, -, -, -, -, h4⟩ := anc_small hW hs ha'
    simp only [Option.map_some, Option.getD_some]
    have e : (W S : ℚ) = s + 1 := by rw [← h1]; push_cast; ring
    rw [e]; linarith
  · obtain ⟨hj1, -⟩ := triOf_spec hj
    obtain ⟨-, g2⟩ := tri_small (S := S) hs hj1
    simp only [Option.map_some, Option.getD_some]
    have := (hX (H n - 1) (s + 1)).2; push_cast at this; linarith

theorem cg_l1 (hW : WF S n) (hs : Sm S τ hc) :
    (cg S n τ hc out s r).l1 ≤ r + 21 / 100 := by
  obtain ⟨hX, hY, hc1, hc0⟩ := ctx hW hs
  unfold CellG.l1
  rcases cg_sw (S := S) (n := n) (τ := τ) (hc := hc) (out := out) (s := s) (r := r) with
    h | ⟨h1, h2, h⟩ | ⟨a, h0, ha, h⟩ <;> rw [h]
  · simp only [Option.map_none, Option.getD_none]; have := (cg_yB hW hs (out := out) (s := s) (r := r)).2; linarith
  · obtain ⟨d0, d1⟩ := del_bd (S := S) hc0 r s
    simp only [Option.map_some, Option.getD_some]
    have := (hY r (s - 1)).1; linarith
  · obtain ⟨-, ha'⟩ := ancOf_spec ha
    obtain ⟨-, h5, -, -⟩ := anc_small hW hs ha'
    simp only [Option.map_some, Option.getD_some]
    have := (hY r 0).1; linarith

theorem cg_l0 (hW : WF S n) (hs : Sm S τ hc) :
    (r : ℚ) + 79 / 100 ≤ (cg S n τ hc out s r).l0 := by
  obtain ⟨hX, hY, hc1, hc0⟩ := ctx hW hs
  unfold CellG.l0
  rcases cg_nw (S := S) (n := n) (τ := τ) (hc := hc) (out := out) (s := s) (r := r) with
    h | ⟨a, h0, ha, h⟩ | ⟨j, h0, h1, hj, h⟩ <;> rw [h]
  · simp only [Option.map_none, Option.getD_none]; have := (cg_yT hW hs (out := out) (s := s) (r := r)).1; linarith
  · obtain ⟨-, ha'⟩ := ancOf_spec ha
    obtain ⟨-, h5, -, -⟩ := anc_small hW hs ha'
    simp only [Option.map_some, Option.getD_some]
    have := (hY (r + 1) 0).2; push_cast at this; linarith
  · simp only [Option.map_some, Option.getD_some]
    have e : (H n : ℚ) = r + 1 := by rw [← h1]; push_cast; ring
    rw [e]; linarith

/-! ### The corners and the roof -/

theorem xL_of {h : ¬(paired n r ∧ s = 0)} : (cg S n τ hc out s r).xL = Xq S n r s := by
  show (if paired n r ∧ s = 0 then hc else Xq S n r s) = _; rw [if_neg h]

theorem xL_hc {h : paired n r ∧ s = 0} : (cg S n τ hc out s r).xL = hc := by
  show (if paired n r ∧ s = 0 then hc else Xq S n r s) = _; rw [if_pos h]

theorem xR_of {h : ¬(paired n r ∧ s + 1 = W S)} : (cg S n τ hc out s r).xR = Xq S n r (s + 1) := by
  show (if paired n r ∧ s + 1 = W S then (W S : ℚ) - hc else Xq S n r (s + 1)) = _; rw [if_neg h]

theorem xR_hc {h : paired n r ∧ s + 1 = W S} : (cg S n τ hc out s r).xR = W S - hc := by
  show (if paired n r ∧ s + 1 = W S then (W S : ℚ) - hc else Xq S n r (s + 1)) = _; rw [if_pos h]

theorem yB_of {h : r ≠ 0} : (cg S n τ hc out s r).yB = Yt S n τ r s := by
  show (if r = 0 then -fl S τ s else Yt S n τ r s) = _; rw [if_neg h]

theorem yT_of {h : r + 1 ≠ H n} : (cg S n τ hc out s r).yT = Yt S n τ (r + 1) s := by
  show (if r + 1 = H n then (H n : ℚ) - hc else Yt S n τ (r + 1) s) = _; rw [if_neg h]

theorem yT_hc {h : r + 1 = H n} : (cg S n τ hc out s r).yT = H n - hc := by
  show (if r + 1 = H n then (H n : ℚ) - hc else Yt S n τ (r + 1) s) = _; rw [if_pos h]

theorem anc_lt_H {r a : ℕ} (h : ancOf n r = some a) : r + 1 < H n := by
  obtain ⟨h1, h2⟩ := ancOf_spec h; unfold H; omega

theorem not_paired_top : ¬ paired n (H n - 1) := by unfold paired H; omega

theorem cg_good_sw (hW : WF S n) (hs : Sm S τ hc) (hsW : s < W S) (hrH : r < H n) :
    ∀ c, (cg S n τ hc out s r).sw = some c →
      (cg S n τ hc out s r).xL < c.1 ∧ (cg S n τ hc out s r).yB < c.2 := by
  intro c hc'
  obtain ⟨hX, hY, hc1, hc0⟩ := ctx hW hs
  rcases cg_sw (S := S) (n := n) (τ := τ) (hc := hc) (out := out) (s := s) (r := r) with
    h | ⟨h1, h2, h⟩ | ⟨a, h0, ha, h⟩ <;> rw [h] at hc' <;> simp only [Option.some.injEq,
      reduceCtorEq] at hc' <;> subst hc'
  · rw [xL_of (h := by omega), yB_of (h := by omega)]
    obtain ⟨d0, -⟩ := del_div hW hs h1 hrH h2 hsW
    obtain ⟨e0, -⟩ := del_bd (S := S) hc0 r s
    exact ⟨by have := Xq_lt (S := S) (n := n) h1 hrH h2 hsW; simp only; linarith,
      by have := Yt_lt hW hs h1 hrH h2 hsW; simp only; linarith⟩
  · obtain ⟨hr3, ha'⟩ := ancOf_spec ha
    obtain ⟨hp, -⟩ := paired_of_anc ha
    rw [xL_hc (h := ⟨hp, h0⟩), yB_of (h := by omega), h0]
    obtain ⟨h4, -, h5, -⟩ := anc_small hW hs ha'
    exact ⟨h4, by simp only; linarith⟩

theorem cg_good_se (hW : WF S n) (hs : Sm S τ hc) :
    ∀ c, (cg S n τ hc out s r).se = some c →
      c.1 < (cg S n τ hc out s r).xR ∧ (cg S n τ hc out s r).yB < c.2 := by
  intro c hc'
  rcases cg_se (S := S) (n := n) (τ := τ) (hc := hc) (out := out) (s := s) (r := r) with
    h | ⟨a, h1, ha, h⟩
  · rw [h] at hc'; cases hc'
  rw [h] at hc'
  simp only [Option.some.injEq] at hc'
  subst hc'
  obtain ⟨hr3, ha'⟩ := ancOf_spec ha
  obtain ⟨hp, -⟩ := paired_of_anc ha
  have hsW : s = W S - 1 := by omega
  rw [xR_hc (h := ⟨hp, h1⟩), yB_of (h := by omega), hsW]
  obtain ⟨-, -, -, -, h4, -, h5, -⟩ := anc_small hW hs ha'
  exact ⟨by simp only; linarith, by simp only; linarith⟩

theorem cg_good_ne (hW : WF S n) (hs : Sm S τ hc) :
    ∀ c, (cg S n τ hc out s r).ne = some c →
      c.1 < (cg S n τ hc out s r).yT ∧ c.2 < (cg S n τ hc out s r).xR := by
  intro c hc'
  obtain ⟨hX, hY, hc1, hc0⟩ := ctx hW hs
  rcases cg_ne (S := S) (n := n) (τ := τ) (hc := hc) (out := out) (s := s) (r := r) with
    h | ⟨h1, h2, h⟩ | ⟨a, h1, ha, h⟩ | ⟨j, h1, hj, h⟩ <;> rw [h] at hc' <;>
      simp only [Option.some.injEq, reduceCtorEq] at hc' <;> subst hc'
  · rw [yT_of (h := by omega), xR_of (h := by omega)]
    obtain ⟨d0, -⟩ := del_div hW hs (by omega) h1 (by omega) h2 (τ := τ)
    obtain ⟨e0, -⟩ := del_bd (S := S) hc0 (r + 1) (s + 1)
    have hy := Yt_lt hW hs (r := r + 1) (s := s + 1) (by omega) h1 (by omega) h2
    have hx := Xq_lt (S := S) (n := n) (r := r + 1) (s := s + 1) (by omega) h1 (by omega) h2
    simp only [Nat.add_sub_cancel] at hy hx
    exact ⟨by simp only; linarith, by simp only; linarith⟩
  · obtain ⟨hr3, ha'⟩ := ancOf_spec ha
    obtain ⟨hp', hp⟩ := paired_of_anc ha
    simp only [Nat.add_sub_cancel] at hp
    have hsW : s = W S - 1 := by omega
    rw [yT_of (h := by have := anc_lt_H ha; omega), xR_hc (h := ⟨hp, h1⟩), hsW]
    obtain ⟨-, -, -, -, h4, -, h5, -⟩ := anc_small hW hs ha'
    exact ⟨by simp only; linarith, by simp only; linarith⟩
  · obtain ⟨hj1, -⟩ := triOf_spec hj
    obtain ⟨g1, -⟩ := tri_small (S := S) hs hj1
    have hr : r = H n - 1 := by omega
    rw [yT_hc (h := h1), xR_of (h := by rw [hr]; exact fun h' => not_paired_top h'.1), ← hr]
    exact ⟨by simp only; linarith, by simp only; rw [hr]; linarith⟩

theorem cg_good_nw (hW : WF S n) (hs : Sm S τ hc) :
    ∀ c, (cg S n τ hc out s r).nw = some c →
      (cg S n τ hc out s r).xL < c.1 ∧ c.2 < (cg S n τ hc out s r).yT := by
  intro c hc'
  obtain ⟨hX, hY, hc1, hc0⟩ := ctx hW hs
  rcases cg_nw (S := S) (n := n) (τ := τ) (hc := hc) (out := out) (s := s) (r := r) with
    h | ⟨a, h0, ha, h⟩ | ⟨j, h0, h1, hj, h⟩ <;> rw [h] at hc' <;>
      simp only [Option.some.injEq, reduceCtorEq] at hc' <;> subst hc'
  · obtain ⟨hr3, ha'⟩ := ancOf_spec ha
    obtain ⟨-, hp⟩ := paired_of_anc ha
    simp only [Nat.add_sub_cancel] at hp
    rw [xL_hc (h := ⟨hp, h0⟩), yT_of (h := by have := anc_lt_H ha; omega), h0]
    obtain ⟨h4, -, h5, -⟩ := anc_small hW hs ha'
    exact ⟨h4, by simp only; linarith⟩
  · obtain ⟨hj1, -⟩ := triOf_spec hj
    obtain ⟨g1, -⟩ := tri_small (S := S) hs hj1
    have hr : r = H n - 1 := by omega
    rw [xL_of (h := fun h' => h0 h'.2), yT_hc (h := h1), hr]
    exact ⟨by simp only; linarith, by simp only; linarith⟩

theorem ancOf_H : ancOf n (H n) = none := by
  unfold ancOf H; rw [if_neg (by omega)]

theorem cg_good_roof (hW : WF S n) (hs : Sm S τ hc) (hsW : s < W S) (hout : out = true → 0 < hc) :
    ∀ t, (cg S n τ hc out s r).roof = some t →
      (cg S n τ hc out s r).ne = none ∧ (cg S n τ hc out s r).nw = none ∧
      (cg S n τ hc out s r).xL < t.1 ∧ t.1 < (cg S n τ hc out s r).xR ∧
      (cg S n τ hc out s r).yT < t.2 := by
  intro t ht
  have ht' : (if out = true ∧ r + 1 = H n ∧ top S s ≠ .plain then
      some ((s : ℚ) + 1 / 2, (H n : ℚ) + tipY S τ s) else none) = some t := ht
  split_ifs at ht' with hc'
  simp only [Option.some.injEq] at ht'
  subst ht'
  obtain ⟨ho, h1, htop⟩ := hc'
  have hc0 := hout ho
  have hmod := top_spec htop
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rcases cg_ne (S := S) (n := n) (τ := τ) (hc := hc) (out := out) (s := s) (r := r) with
      h | ⟨h2, -, -⟩ | ⟨a, -, ha, -⟩ | ⟨j, -, hj, -⟩
    · exact h
    · omega
    · rw [h1, ancOf_H] at ha; cases ha
    · rw [triOf_none_of_top (by omega)] at hj; cases hj
  · rcases cg_nw (S := S) (n := n) (τ := τ) (hc := hc) (out := out) (s := s) (r := r) with
      h | ⟨a, -, ha, -⟩ | ⟨j, -, -, hj, -⟩
    · exact h
    · rw [h1, ancOf_H] at ha; cases ha
    · rw [triOf_none_of_top (by omega)] at hj; cases hj
  · have := (cg_xL hW hs (out := out) (s := s) (r := r)).2; simp only; linarith
  · have := (cg_xR hW hs (out := out) (s := s) (r := r)).1; simp only; linarith
  · rw [yT_hc (h := h1)]
    have : 0 ≤ tipY S τ s := by
      unfold tipY
      have hs' : (s : ℚ) + 1 / 2 ≤ W S := by
        have : (s : ℚ) + 1 ≤ W S := by exact_mod_cast hsW
        linarith
      have := hs.τ0
      have : (0 : ℚ) ≤ s := by positivity
      apply mul_nonneg (mul_nonneg hs.τ0 (by linarith)) (by linarith)
    simp only; linarith

/-- **Every cell at small scale is a good box.** -/
theorem cg_good (hW : WF S n) (hs : Sm S τ hc) (hsW : s < W S) (hrH : r < H n)
    (hout : out = true → 0 < hc) : (cg S n τ hc out s r).Good where
  sw := cg_good_sw hW hs hsW hrH
  se := cg_good_se hW hs
  ne := cg_good_ne hW hs
  nw := cg_good_nw hW hs
  bot := by have := cg_b0 hW hs hsW hrH (out := out); have := cg_b1 hW hs (out := out) (s := s) (r := r); linarith
  right := by have := cg_r0 hW hs (out := out) (s := s) (r := r); have := cg_r1 hW hs (out := out) (s := s) (r := r); linarith
  top := by have := cg_t1 hW hs (out := out) (s := s) (r := r); have := cg_t0 hW hs (out := out) (s := s) (r := r); linarith
  left := by have := cg_l1 hW hs (out := out) (s := s) (r := r); have := cg_l0 hW hs (out := out) (s := s) (r := r); linarith
  roof := cg_good_roof hW hs hsW hout

end Hull.Cham.Lay
