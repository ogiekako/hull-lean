import Cham.Sound
import Cham.Exact

/-!
# The intended placement

At signals `u` with `|u| ≤ 8 τ²` the output pieces are placed by the translations of
`sec:complete`: the cell `(s, r)` by `(x_r, V_r(s))` (the row displacement and the path value),
the anchors along their cuts, the top pieces so that both their lower sides touch, and the base
and the walls at `0`. This file gives every placed piece a bounding box and the half-planes of the
cuts along which pieces touch.
-/

namespace Hull.Cham.Lay

open Sig Set Matrix

variable {S : Sys} {n : ℕ}

noncomputable section

/-! ## Separation by lines and boxes -/

theorem conv_half (α β c : ℝ) : Convex ℝ {q : P | α * q 0 + β * q 1 ≤ c} := by
  have : IsLinearMap ℝ (fun q : P => α * q 0 + β * q 1) :=
    ⟨fun x y => by simp only [Pi.add_apply]; ring,
      fun c x => by simp only [Pi.smul_apply, smul_eq_mul]; ring⟩
  exact convex_halfSpace_le this c

theorem vl_half (V : VL) {α β c : ℝ} (h : ∀ a ∈ V.L, α * (a.1.1 : ℝ) + β * (a.1.2 : ℝ) ≤ c) :
    ∀ q ∈ V.set, α * q 0 + β * q 1 ≤ c :=
  fun q hq => V.set_subset (conv_half α β c) (fun a ha => by
    show α * qp a.1 0 + β * qp a.1 1 ≤ c
    rw [qp0, qp1]; exact h a ha) hq

theorem disj_lin {A B : Set P} (α β c : ℝ) (hn : α ≠ 0 ∨ β ≠ 0)
    (hA : ∀ y ∈ A, α * y 0 + β * y 1 ≤ c) (hB : ∀ y ∈ B, c ≤ α * y 0 + β * y 1) :
    Disjoint (interior A) (interior B) := by
  refine disj_of_sep (n := ![α, β]) ?_ (c := c) (fun y hy => ?_) (fun y hy => ?_)
  · intro h
    rcases hn with hn | hn
    · exact hn (by simpa using congrFun h 0)
    · exact hn (by simpa using congrFun h 1)
  · rw [dot_two]; simpa using hA y hy
  · rw [dot_two]; simpa using hB y hy

/-- A box `[x₀, x₁] × [y₀, y₁]`. -/
def InB (b : ℝ × ℝ × ℝ × ℝ) (p : P) : Prop :=
  b.1 ≤ p 0 ∧ p 0 ≤ b.2.1 ∧ b.2.2.1 ≤ p 1 ∧ p 1 ≤ b.2.2.2

/-- Two boxes separated by a vertical or a horizontal line. -/
def Sep (b b' : ℝ × ℝ × ℝ × ℝ) : Prop :=
  b.2.1 ≤ b'.1 ∨ b'.2.1 ≤ b.1 ∨ b.2.2.2 ≤ b'.2.2.1 ∨ b'.2.2.2 ≤ b.2.2.1

theorem disj_box {A B : Set P} {b b' : ℝ × ℝ × ℝ × ℝ} (hA : ∀ p ∈ A, InB b p)
    (hB : ∀ p ∈ B, InB b' p) (h : Sep b b') : Disjoint (interior A) (interior B) := by
  rcases h with h | h | h | h
  · exact disj_lin 1 0 b.2.1 (Or.inl one_ne_zero) (fun y hy => by have := (hA y hy).2.1; linarith)
      (fun y hy => by have := (hB y hy).1; linarith)
  · exact (disj_lin 1 0 b'.2.1 (Or.inl one_ne_zero) (fun y hy => by have := (hB y hy).2.1; linarith)
      (fun y hy => by have := (hA y hy).1; linarith)).symm
  · exact disj_lin 0 1 b.2.2.2 (Or.inr one_ne_zero)
      (fun y hy => by have := (hA y hy).2.2.2; linarith)
      (fun y hy => by have := (hB y hy).2.2.1; linarith)
  · exact (disj_lin 0 1 b'.2.2.2 (Or.inr one_ne_zero)
      (fun y hy => by have := (hB y hy).2.2.2; linarith)
      (fun y hy => by have := (hA y hy).2.2.1; linarith)).symm

theorem inB_of {V : VL} {t : P} {b : ℝ × ℝ × ℝ × ℝ}
    (h1 : ∀ a ∈ V.L, b.1 - t 0 ≤ (a.1.1 : ℝ)) (h2 : ∀ a ∈ V.L, (a.1.1 : ℝ) ≤ b.2.1 - t 0)
    (h3 : ∀ a ∈ V.L, b.2.2.1 - t 1 ≤ (a.1.2 : ℝ)) (h4 : ∀ a ∈ V.L, (a.1.2 : ℝ) ≤ b.2.2.2 - t 1) :
    ∀ p ∈ Shift V.set t, InB b p := by
  intro p hp
  have hq : p - t ∈ V.set := hp
  have a1 := vl_half V (α := -1) (β := 0) (c := -(b.1 - t 0))
    (fun a ha => by have := h1 a ha; linarith) _ hq
  have a2 := vl_half V (α := 1) (β := 0) (c := b.2.1 - t 0)
    (fun a ha => by have := h2 a ha; linarith) _ hq
  have a3 := vl_half V (α := 0) (β := -1) (c := -(b.2.2.1 - t 1))
    (fun a ha => by have := h3 a ha; linarith) _ hq
  have a4 := vl_half V (α := 0) (β := 1) (c := b.2.2.2 - t 1)
    (fun a ha => by have := h4 a ha; linarith) _ hq
  simp only [Pi.sub_apply] at a1 a2 a3 a4
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ## Rows of a cell -/

theorem neg_of {A Z : ℝ} (hA : 0 < A) (h : 0 ≤ -A * Z) : Z ≤ 0 := by
  by_contra hZ; rw [not_le] at hZ; nlinarith [mul_pos hA hZ]

theorem pos_of {A Z : ℝ} (hA : 0 < A) (h : 0 ≤ A * Z) : 0 ≤ Z := by
  by_contra hZ; rw [not_le] at hZ; nlinarith [mul_pos hA (neg_pos.2 hZ)]

namespace CellG'

open CellG

variable {g : CellG} (h : g.Good) {q : P} (hq : q ∈ (g.vl h).set)
include hq

theorem row_le {x : P × ℝ} (hx : x ∈ g.natRows) : x.1 ⬝ᵥ q ≤ x.2 := by
  rw [← CellG.hSet_vl h] at hq; exact hq x hx

theorem box : (g.xL : ℝ) ≤ q 0 ∧ q 0 ≤ g.xR ∧ (g.yB : ℝ) ≤ q 1 := by
  have h1 := row_le h hq (x := (![0, -1], -(g.yB : ℝ))) (by unfold natRows; simp)
  have h2 := row_le h hq (x := (![1, 0], (g.xR : ℝ))) (by unfold natRows; simp)
  have h3 := row_le h hq (x := (![-1, 0], -(g.xL : ℝ))) (by unfold natRows; simp)
  simp only [dot_two, cons_val_zero, cons_val_one] at h1 h2 h3
  exact ⟨by linarith, by linarith, by linarith⟩

theorem top_none (hr : g.roof = none) : q 1 ≤ g.yT := by
  have h1 := row_le h hq (x := (![0, 1], (g.yT : ℝ))) (by unfold natRows; rw [hr]; simp)
  simp only [dot_two, cons_val_zero, cons_val_one] at h1
  linarith

theorem top_some {t : ℚ × ℚ} (hr : g.roof = some t) : q 1 ≤ t.2 := by
  obtain ⟨-, -, hx1, hx2, hy⟩ := h.roof t hr
  have h1 := row_le h hq (x := segRow (qp (g.xR, g.yT)) (qp t)) (by unfold natRows; rw [hr]; simp)
  have h2 := row_le h hq (x := segRow (qp t) (qp (g.xL, g.yT))) (by unfold natRows; rw [hr]; simp)
  rw [segRow_le_iff] at h1 h2
  simp only [qp0, qp1] at h1 h2
  obtain ⟨b1, b2, -⟩ := box h hq
  have hx1' : (g.xL : ℝ) < t.1 := by exact_mod_cast hx1
  have hx2' : (t.1 : ℝ) < g.xR := by exact_mod_cast hx2
  have hy' : (g.yT : ℝ) < t.2 := by exact_mod_cast hy
  by_contra hc
  rw [not_le] at hc
  rcases le_total (q 0) t.1 with hq0 | hq0
  · nlinarith
  · nlinarith

/-- The upper bound of a cell: its top or its roof. -/
theorem top_le : q 1 ≤ (g.roof.map Prod.snd).getD g.yT := by
  rcases hr : g.roof with _ | t
  · exact top_none h hq hr
  · exact top_some h hq hr

theorem sw_le {c : ℚ × ℚ} (hc : g.sw = some c) :
    0 ≤ ((c.1 : ℝ) - g.xL) * (q 1 - c.2) + ((c.2 : ℝ) - g.yB) * (q 0 - g.xL) := by
  have h1 := row_le h hq (x := segRow (qp (g.xL, c.2)) (qp (c.1, g.yB)))
    (by unfold natRows; rw [hc]; simp)
  rw [segRow_le_iff] at h1
  simp only [qp0, qp1] at h1
  linarith

theorem se_le {c : ℚ × ℚ} (hc : g.se = some c) :
    0 ≤ ((g.xR : ℝ) - c.1) * (q 1 - g.yB) - ((c.2 : ℝ) - g.yB) * (q 0 - c.1) := by
  have h1 := row_le h hq (x := segRow (qp (c.1, g.yB)) (qp (g.xR, c.2)))
    (by unfold natRows; rw [hc]; simp)
  rw [segRow_le_iff] at h1
  simp only [qp0, qp1] at h1
  linarith

theorem ne_le (hr : g.roof = none) {c : ℚ × ℚ} (hc : g.ne = some c) :
    0 ≤ ((c.2 : ℝ) - g.xR) * (q 1 - c.1) - ((g.yT : ℝ) - c.1) * (q 0 - g.xR) := by
  have h1 := row_le h hq (x := segRow (qp (g.xR, c.1)) (qp (c.2, g.yT)))
    (by unfold natRows; rw [hr, hc]; simp)
  rw [segRow_le_iff] at h1
  simp only [qp0, qp1] at h1
  linarith

theorem nw_le (hr : g.roof = none) {c : ℚ × ℚ} (hc : g.nw = some c) :
    0 ≤ ((g.xL : ℝ) - c.1) * (q 1 - g.yT) - ((c.2 : ℝ) - g.yT) * (q 0 - c.1) := by
  have h1 := row_le h hq (x := segRow (qp (c.1, g.yT)) (qp (g.xL, c.2)))
    (by unfold natRows; rw [hr, hc]; simp)
  rw [segRow_le_iff] at h1
  simp only [qp0, qp1] at h1
  linarith

/-- The cut at the upper right as a half-plane. -/
theorem ne_line (hr : g.roof = none) {c : ℚ × ℚ} (hc : g.ne = some c) {L A : ℝ} (hA : 0 < A)
    (e1 : (c.2 : ℝ) - g.xR = -A) (e2 : (g.yT : ℝ) - c.1 = L * A) :
    L * q 0 + q 1 ≤ c.1 + L * g.xR := by
  have h1 := ne_le h hq hr hc
  rw [e1, e2] at h1
  have := neg_of hA (show 0 ≤ -A * (q 1 - c.1 + L * (q 0 - g.xR)) by linarith)
  linarith

/-- The cut at the upper left as a half-plane. -/
theorem nw_line (hr : g.roof = none) {c : ℚ × ℚ} (hc : g.nw = some c) {M A : ℝ} (hA : 0 < A)
    (e1 : (g.xL : ℝ) - c.1 = -A) (e2 : (c.2 : ℝ) - g.yT = -(M * A)) :
    q 1 - M * q 0 ≤ g.yT - M * c.1 := by
  have h1 := nw_le h hq hr hc
  rw [e1, e2] at h1
  have := neg_of hA (show 0 ≤ -A * (q 1 - g.yT - M * (q 0 - c.1)) by linarith)
  linarith

/-- The cut at the lower left as a half-plane. -/
theorem sw_line {c : ℚ × ℚ} (hc : g.sw = some c) {L A : ℝ} (hA : 0 < A)
    (e1 : (c.1 : ℝ) - g.xL = A) (e2 : (c.2 : ℝ) - g.yB = L * A) :
    c.2 + L * g.xL ≤ L * q 0 + q 1 := by
  have h1 := sw_le h hq hc
  rw [e1, e2] at h1
  have := pos_of hA (show 0 ≤ A * (q 1 - c.2 + L * (q 0 - g.xL)) by linarith)
  linarith

/-- The cut at the lower right as a half-plane. -/
theorem se_line {c : ℚ × ℚ} (hc : g.se = some c) {M A : ℝ} (hA : 0 < A)
    (e1 : (g.xR : ℝ) - c.1 = A) (e2 : (c.2 : ℝ) - g.yB = M * A) :
    g.yB - M * c.1 ≤ q 1 - M * q 0 := by
  have h1 := se_le h hq hc
  rw [e1, e2] at h1
  have := pos_of hA (show 0 ≤ A * (q 1 - g.yB - M * (q 0 - c.1)) by linarith)
  linarith

end CellG'

/-! ## The placement -/

/-- The path values left and right of the seam of the top piece `j`. -/
def vL (S : Sys) (n : ℕ) (τ : ℚ) (u : ℕ → ℝ) (j : ℕ) : ℝ := Vp S n τ u (H n - 1) (triSeam S j - 1)

def vR (S : Sys) (n : ℕ) (τ : ℚ) (u : ℕ → ℝ) (j : ℕ) : ℝ := Vp S n τ u (H n - 1) (triSeam S j)

/-- **The intended translations.** -/
def tpl (S : Sys) (n : ℕ) (τ : ℚ) (u : ℕ → ℝ) : Pc (tmpl S n) → P
  | .base => 0
  | .wl => 0
  | .wr => 0
  | .cell k => ![xs n u (k 1), Vp S n τ u (k 1) (k 0)]
  | .ancL i => ![0, -(u i / aL S n i)]
  | .ancR i => ![0, u i / aR S n i]
  | .top j => ![(vL S n τ u j - vR S n τ u j) / (2 * gOf S j), (vL S n τ u j + vR S n τ u j) / 2]

/-- The bounding box of the cell `(s, r)`. -/
def bxc (S : Sys) (n : ℕ) (s r : ℕ) : ℝ × ℝ × ℝ × ℝ :=
  (if s = 0 then 0 else (s : ℝ) - 1 / 100,
    if s + 1 = W S then (W S : ℝ) else (s : ℝ) + 1 + 1 / 100,
    if r = 0 then 0 else (r : ℝ) - 1 / 100,
    if r + 1 = H n then (H n : ℝ) + 1 / 50 else (r : ℝ) + 1 + 1 / 100)

/-- The bounding boxes. -/
def bx (S : Sys) (n : ℕ) : Pc (tmpl S n) → ℝ × ℝ × ℝ × ℝ
  | .base => (-7, W S + 7, -(Tb S n : ℝ) - W S, 0)
  | .wl => (-7, 0, 0, H n)
  | .wr => (W S, W S + 7, 0, H n)
  | .cell k => bxc S n (k 0) (k 1)
  | .ancL i => (0, 1 / 1000, 3 * ((i : ℕ) : ℝ) + 3 - 1 / 5 - 1 / 100,
      3 * ((i : ℕ) : ℝ) + 3 + 1 / 5 + 1 / 100)
  | .ancR i => (W S - 1 / 1000, W S, 3 * ((i : ℕ) : ℝ) + 3 - 1 / 5 - 1 / 100,
      3 * ((i : ℕ) : ℝ) + 3 + 1 / 5 + 1 / 100)
  | .top j => ((triSeam S j : ℝ) - 1 / 5 - 1 / 100, (triSeam S j : ℝ) + 1 / 5 + 1 / 100,
      (H n : ℝ) - 1 / 5 - 1 / 100, (H n : ℝ) + 1 / 50)

variable (hW : WF S n) {τ : ℚ} (hs : Sm S τ τ) (hτ : 0 < τ) {u : ℕ → ℝ}
  (hu : ∀ p, |u p| ≤ 8 * (τ : ℝ) ^ 2)

include hW hs hu in
/-- The small quantities. -/
theorem small : (0 : ℝ) ≤ τ ∧ (τ : ℝ) ≤ 1 / 10 ^ 12 ∧ (∀ r, |xs n u r| ≤ 1 / 10 ^ 20) ∧
    ∀ r s, |Vp S n τ u r s| ≤ 1 / 10 ^ 18 := by
  obtain ⟨t0, t1⟩ := tau_small hs
  have h2 : (τ : ℝ) ^ 2 ≤ 1 / 10 ^ 24 := by
    have := mul_le_mul t1 t1 t0 (by norm_num); nlinarith
  refine ⟨t0, t1, fun r => (xs_abs hu r).trans (by nlinarith), fun r s => ?_⟩
  have := Vp_abs hW hs hu r s
  have hM : (Mf : ℝ) = 100000 := by unfold Mf; norm_num
  rw [hM] at this
  nlinarith


include hW hs hu in
theorem anc_u {i : ℕ} (hi : i < n) :
    |u i / aL S n i| ≤ 1 / 10 ^ 12 ∧ |u i / aR S n i| ≤ 1 / 10 ^ 12 := by
  obtain ⟨-, l2, l3, -, -, r2, r3, -⟩ := anc_small hW hs hi
  obtain ⟨t0, t1⟩ := tau_small hs
  have hL : (0 : ℝ) < aL S n i := by exact_mod_cast aL_pos hW hi
  have hR : (0 : ℝ) < aR S n i := by exact_mod_cast aR_pos hW hi
  have l3' : (τ : ℝ) / aL S n i ≤ 1 / 500 := by
    have := (Rat.cast_le (K := ℝ)).2 l3; push_cast at this; exact this
  have r3' : (τ : ℝ) / aR S n i ≤ 1 / 500 := by
    have := (Rat.cast_le (K := ℝ)).2 r3; push_cast at this; exact this
  have hui := hu i
  constructor
  · rw [abs_div, abs_of_pos hL, div_le_iff₀ hL]
    rw [div_le_iff₀ hL] at l3'
    nlinarith
  · rw [abs_div, abs_of_pos hR, div_le_iff₀ hR]
    rw [div_le_iff₀ hR] at r3'
    nlinarith

theorem bx_base : ∀ p ∈ Shift (outV hW hs hτ .base).set (tpl S n τ u .base),
    InB (bx S n .base) p := by
  have hWg : (13 : ℝ) ≤ W S := by exact_mod_cast W_ge hW
  have hT : (0 : ℝ) ≤ Tb S n := by exact_mod_cast (Tb_pos (S := S) (n := n)).le
  have hT' : (0 : ℚ) ≤ Tb S n := (Tb_pos (S := S) (n := n)).le
  have hWg' : (13 : ℚ) ≤ W S := by exact_mod_cast W_ge hW
  apply inB_of <;> intro a ha <;>
    simp only [outV, Pc'.base, List.mem_cons, List.not_mem_nil, or_false] at ha <;>
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp [bx, tpl] <;> linarith

theorem bx_wl : ∀ p ∈ Shift (outV hW hs hτ .wl).set (tpl S n τ u .wl), InB (bx S n .wl) p := by
  have hH : (1 : ℝ) ≤ H n := by exact_mod_cast (show 1 ≤ H n by unfold H; omega)
  have hH' : (1 : ℚ) ≤ H n := by exact_mod_cast (show 1 ≤ H n by unfold H; omega)
  have hHn : 1 ≤ H n := by unfold H; omega
  apply inB_of <;> intro a ha <;>
    simp only [outV, Pc'.wl, List.mem_cons, List.not_mem_nil, or_false] at ha <;>
    rcases ha with rfl | rfl | rfl | rfl <;> simp [bx, tpl, hHn]

theorem bx_wr : ∀ p ∈ Shift (outV hW hs hτ .wr).set (tpl S n τ u .wr), InB (bx S n .wr) p := by
  have hH : (1 : ℝ) ≤ H n := by exact_mod_cast (show 1 ≤ H n by unfold H; omega)
  have hH' : (1 : ℚ) ≤ H n := by exact_mod_cast (show 1 ≤ H n by unfold H; omega)
  have hHn : 1 ≤ H n := by unfold H; omega
  apply inB_of <;> intro a ha <;>
    simp only [outV, Pc'.wr, List.mem_cons, List.not_mem_nil, or_false] at ha <;>
    rcases ha with rfl | rfl | rfl | rfl <;> simp [bx, tpl, hHn]

include hu in
theorem bx_ancL (i : Fin (tmpl S n).nA) :
    ∀ p ∈ Shift (outV hW hs hτ (.ancL i)).set (tpl S n τ u (.ancL i)), InB (bx S n (.ancL i)) p := by
  have hi : (i : ℕ) < n := i.2
  obtain ⟨-, -, -, l4, -, -, -, -⟩ := anc_small hW hs hi
  have l4' : ((aL S n i : ℚ) : ℝ) / 5 ≤ 1 / 1000 := by
    have := (Rat.cast_le (K := ℝ)).2 l4; push_cast at this; exact this
  have hL : (0 : ℝ) < aL S n i := by exact_mod_cast aL_pos hW hi
  have hY := (ctx hW hs).2.1 (3 * i + 3) 0
  have hY' : |(Yt S n τ (3 * i + 3) 0 : ℝ) - (3 * (i : ℕ) + 3 : ℝ)| ≤ 1 / 2000 := by
    rw [abs_le]; constructor
    · have := (Rat.cast_le (K := ℝ)).2 hY.2; push_cast at this; linarith
    · have := (Rat.cast_le (K := ℝ)).2 hY.1; push_cast at this; linarith
  have hY2 := abs_le.1 hY'
  have hua := abs_le.1 (anc_u hW hs hu hi).1
  apply inB_of <;> intro a ha <;>
    simp only [outV, Pc'.ancL, List.mem_cons, List.not_mem_nil, or_false] at ha <;>
    rcases ha with rfl | rfl | rfl <;> simp [bx, tpl] <;> linarith

include hu in
theorem bx_ancR (i : Fin (tmpl S n).nA) :
    ∀ p ∈ Shift (outV hW hs hτ (.ancR i)).set (tpl S n τ u (.ancR i)), InB (bx S n (.ancR i)) p := by
  have hi : (i : ℕ) < n := i.2
  obtain ⟨-, -, -, -, -, -, -, r4⟩ := anc_small hW hs hi
  have r4' : ((aR S n i : ℚ) : ℝ) / 5 ≤ 1 / 1000 := by
    have := (Rat.cast_le (K := ℝ)).2 r4; push_cast at this; exact this
  have hR : (0 : ℝ) < aR S n i := by exact_mod_cast aR_pos hW hi
  have hY := (ctx hW hs).2.1 (3 * i + 3) (W S - 1)
  have hY' : |(Yt S n τ (3 * i + 3) (W S - 1) : ℝ) - (3 * (i : ℕ) + 3 : ℝ)| ≤ 1 / 2000 := by
    rw [abs_le]; constructor
    · have := (Rat.cast_le (K := ℝ)).2 hY.2; push_cast at this; linarith
    · have := (Rat.cast_le (K := ℝ)).2 hY.1; push_cast at this; linarith
  have hY2 := abs_le.1 hY'
  have hua := abs_le.1 (anc_u hW hs hu hi).2
  apply inB_of <;> intro a ha <;>
    simp only [outV, Pc'.ancR, List.mem_cons, List.not_mem_nil, or_false] at ha <;>
    rcases ha with rfl | rfl | rfl <;> simp [bx, tpl] <;> linarith

include hW hs hu in
theorem top_t (j : ℕ) :
    |(vL S n τ u j - vR S n τ u j) / (2 * gOf S j)| ≤ 1 / 10 ^ 17 ∧
      |(vL S n τ u j + vR S n τ u j) / 2| ≤ 1 / 10 ^ 17 := by
  obtain ⟨-, -, -, hV⟩ := small hW hs hu
  have h1 := abs_le.1 (hV (H n - 1) (triSeam S j - 1))
  have h2 := abs_le.1 (hV (H n - 1) (triSeam S j))
  have hg : (1 : ℝ) < gOf S j := by exact_mod_cast gOf_gt (S := S) j
  unfold vL vR
  constructor
  · rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * gOf S j), div_le_iff₀ (by linarith)]
    rw [abs_le]; constructor <;> nlinarith
  · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by norm_num)]
    rw [abs_le]; constructor <;> nlinarith

include hu in
theorem bx_top (hh : (τ : ℝ) * (W S : ℝ) ^ 2 ≤ 1 / 100) (j : Fin (tmpl S n).nT) :
    ∀ p ∈ Shift (outV hW hs hτ (.top j)).set (tpl S n τ u (.top j)), InB (bx S n (.top j)) p := by
  have hj : (j : ℕ) < nT S := j.2
  obtain ⟨t0, t1, -, -⟩ := small hW hs hu
  obtain ⟨e1, e2⟩ := tri_small hs hj
  have e1' : (1 / 7 : ℝ) ≤ (1 / 5 - (τ : ℝ)) / (gOf S j : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).2 e1; push_cast at this; exact this
  have e2' : (1 / 5 - (τ : ℝ)) / (gOf S j : ℝ) ≤ 1 / 5 := by
    have := (Rat.cast_le (K := ℝ)).2 e2; push_cast at this; exact this
  have hX := (ctx hW hs).1 (H n - 1) (triSeam S j)
  have hX1 : ((Xq S n (H n - 1) (triSeam S j) : ℚ) : ℝ) ≤ (triSeam S j : ℝ) + 1 / 2000 := by
    have := (Rat.cast_le (K := ℝ)).2 hX.1; push_cast at this ⊢; linarith
  have hX2 : (triSeam S j : ℝ) - 1 / 2000 ≤ ((Xq S n (H n - 1) (triSeam S j) : ℚ) : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).2 hX.2; push_cast at this ⊢; linarith
  have htx : ((tipT S τ j).1 : ℝ) = triSeam S j := by rw [tipT_fst]; push_cast; ring
  have hty := abs_le.1 (tipT_abs (S := S) hs.τ0 hj)
  obtain ⟨a1, a2⟩ := top_t hW hs hu j
  have a1' := abs_le.1 a1
  have a2' := abs_le.1 a2
  apply inB_of <;> intro a ha <;>
    simp only [outV, Pc'.top, Pc'.topList, List.mem_cons, List.not_mem_nil, or_false] at ha <;>
    rcases ha with rfl | rfl | rfl | rfl <;> simp [bx, tpl] <;> linarith


/-- The output cell `(s, r)` and its rows at a point `p` of its translate. -/
theorem cell_q (k : Cell (tmpl S n).D) {p : P}
    (hp : p ∈ Shift (outV hW hs hτ (.cell k)).set (tpl S n τ u (.cell k))) :
    ![p 0 - xs n u (k 1), p 1 - Vp S n τ u (k 1) (k 0)] ∈
      ((cg S n τ τ true (k 0) (k 1)).vl (cg_good hW hs (cellW k) (cellH k) (fun _ => hτ))).set := by
  have hq : p - tpl S n τ u (.cell k) ∈ (outV hW hs hτ (.cell k)).set := hp
  have e : ![p 0 - xs n u (k 1), p 1 - Vp S n τ u (k 1) (k 0)] = p - tpl S n τ u (.cell k) := by
    funext c; fin_cases c <;> simp [tpl]
  rw [e]; exact hq

include hu in
theorem bx_cell' (hh : (τ : ℝ) * (W S : ℝ) ^ 2 ≤ 1 / 100) {s r : ℕ} (hsW : s < W S)
    (hrH : r < H n) {p : P}
    (hq : ![p 0 - xs n u r, p 1 - Vp S n τ u r s] ∈
      ((cg S n τ τ true s r).vl (cg_good hW hs hsW hrH (fun _ => hτ))).set) :
    InB (bxc S n s r) p := by
  simp only [InB, bxc]
  have hg : (cg S n τ τ true s r).Good := cg_good hW hs hsW hrH (fun _ => hτ)
  obtain ⟨b1, b2, b3⟩ := CellG'.box hg hq
  have b4 := CellG'.top_le hg hq
  simp only [cons_val_zero, cons_val_one] at b1 b2 b3 b4
  obtain ⟨t0, t1, hxs, hV⟩ := small hW hs hu
  have hx := abs_le.1 (hxs r)
  have hv := abs_le.1 (hV r s)
  have hx8 := abs_le.1 (xs_abs (n := n) hu r)
  have h8 : 8 * (τ : ℝ) ^ 2 ≤ τ := by nlinarith
  obtain ⟨xl1, -⟩ := cg_xL (out := true) (s := s) (r := r) hW hs
  obtain ⟨-, xr2⟩ := cg_xR (out := true) (s := s) (r := r) hW hs
  obtain ⟨yb1, -⟩ := cg_yB (out := true) (s := s) (r := r) hW hs
  obtain ⟨-, yt2⟩ := cg_yT (out := true) (s := s) (r := r) hW hs
  have xl1' := (Rat.cast_le (K := ℝ)).2 xl1
  have xr2' := (Rat.cast_le (K := ℝ)).2 xr2
  have yb1' := (Rat.cast_le (K := ℝ)).2 yb1
  have yt2' := (Rat.cast_le (K := ℝ)).2 yt2
  push_cast at xl1' xr2' yb1' yt2'
  refine ⟨?_, ?_, ?_, ?_⟩
  · split_ifs with h0
    · by_cases hp' : paired n r
      · have e : (cg S n τ τ true s r).xL = τ := xL_hc (h := ⟨hp', h0⟩)
        rw [e] at b1
        linarith
      · have e : (cg S n τ τ true s r).xL = Xq S n r s := xL_of (h := fun h => hp' h.1)
        rw [e, h0, Xq_zero, xs_un hp'] at b1
        push_cast at b1; linarith
    · linarith
  · split_ifs with h0
    · by_cases hp' : paired n r
      · have e : (cg S n τ τ true s r).xR = W S - τ := xR_hc (h := ⟨hp', h0⟩)
        rw [e] at b2; push_cast at b2
        linarith
      · have e : (cg S n τ τ true s r).xR = Xq S n r (s + 1) := xR_of (h := fun h => hp' h.1)
        rw [e, h0, Xq_W, xs_un hp'] at b2
        push_cast at b2; linarith
    · linarith
  · split_ifs with h0
    · have e : (cg S n τ τ true s r).yB = -fl S τ s := by
        show (if r = 0 then -fl S τ s else Yt S n τ r s) = _; rw [if_pos h0]
      rw [e] at b3
      have e2 : Vp S n τ u r s = fl S τ s := by rw [h0]; rfl
      rw [e2] at b3; push_cast at b3; linarith
    · linarith
  · split_ifs with h0
    · have hroof : (cg S n τ τ true s r).roof =
          if true = true ∧ r + 1 = H n ∧ top S s ≠ .plain then
            some ((s : ℚ) + 1 / 2, (H n : ℚ) + tipY S τ s) else none := rfl
      have hty := abs_le.1 (tipY_abs (S := S) hs.τ0 hsW)
      have eT : (cg S n τ τ true s r).yT = H n - τ := yT_hc (h := h0)
      split_ifs at hroof with hc
      · rw [hroof] at b4
        simp only [Option.map_some, Option.getD_some] at b4
        push_cast at b4
        linarith
      · rw [hroof] at b4
        simp only [Option.map_none, Option.getD_none] at b4
        rw [eT] at b4; push_cast at b4
        linarith
    · rw [Plc.cg_roof_none (h := h0)] at b4
      simp only [Option.map_none, Option.getD_none] at b4
      linarith

include hu in
theorem bx_cell (hh : (τ : ℝ) * (W S : ℝ) ^ 2 ≤ 1 / 100) (k : Cell (tmpl S n).D) :
    ∀ p ∈ Shift (outV hW hs hτ (.cell k)).set (tpl S n τ u (.cell k)), InB (bx S n (.cell k)) p :=
  fun _ hp => bx_cell' hW hs hτ hu hh (cellW k) (cellH k) (cell_q hW hs hτ k hp)

include hu in
theorem mem_bx (hh : (τ : ℝ) * (W S : ℝ) ^ 2 ≤ 1 / 100) (k : Pc (tmpl S n)) :
    ∀ p ∈ Shift (outV hW hs hτ k).set (tpl S n τ u k), InB (bx S n k) p := by
  cases k with
  | base => exact bx_base hW hs hτ
  | wl => exact bx_wl hW hs hτ
  | wr => exact bx_wr hW hs hτ
  | cell k => exact bx_cell hW hs hτ hu hh k
  | ancL i => exact bx_ancL hW hs hτ hu i
  | ancR i => exact bx_ancR hW hs hτ hu i
  | top j => exact bx_top hW hs hτ hu hh j

/-! ## Contacts between cells -/

/-- The translate of the cell `(s, r)`. -/
def CS (u : ℕ → ℝ) (s r : ℕ) (h1 : s < W S) (h2 : r < H n) : Set P :=
  Shift (outV hW hs hτ (.cell (cc s r h1 h2))).set (tpl S n τ u (.cell (cc s r h1 h2)))

omit hu in
theorem cs_q {s r : ℕ} {h1 : s < W S} {h2 : r < H n} {p : P} (hp : p ∈ CS hW hs hτ u s r h1 h2) :
    ![p 0 - xs n u r, p 1 - Vp S n τ u r s] ∈
      ((cg S n τ τ true s r).vl (cg_good hW hs h1 h2 (fun _ => hτ))).set :=
  cell_q hW hs hτ (cc s r h1 h2) hp

omit hu in
/-- **Neighbours in a row** are separated by their common vertical side. -/
theorem dj_row {s r : ℕ} (h1 : s + 1 < W S) (h2 : r < H n) :
    Disjoint (interior (CS hW hs hτ u s r (by omega) h2)) (interior (CS hW hs hτ u (s + 1) r h1 h2)) := by
  refine disj_lin 1 0 ((Xq S n r (s + 1) : ℝ) + xs n u r) (Or.inl one_ne_zero) (fun p hp => ?_)
    (fun p hp => ?_)
  · have hq := cs_q hW hs hτ hp
    have hg : (cg S n τ τ true s r).Good := cg_good hW hs (by omega) h2 (fun _ => hτ)
    obtain ⟨-, b, -⟩ := CellG'.box hg hq
    rw [xR_of (h := fun h => by omega)] at b
    simp only [cons_val_zero] at b
    linarith
  · have hq := cs_q hW hs hτ hp
    have hg : (cg S n τ τ true (s + 1) r).Good := cg_good hW hs h1 h2 (fun _ => hτ)
    obtain ⟨b, -, -⟩ := CellG'.box hg hq
    rw [xL_of (h := fun h => by omega)] at b
    simp only [cons_val_zero] at b
    linarith

omit hu in
/-- **Neighbours in a column** are separated by their common horizontal side. -/
theorem dj_col {s r : ℕ} (h1 : s < W S) (h2 : r + 1 < H n) :
    Disjoint (interior (CS hW hs hτ u s r h1 (by omega))) (interior (CS hW hs hτ u s (r + 1) h1 h2)) := by
  refine disj_lin 0 1 ((Yt S n τ (r + 1) s : ℝ) + Vp S n τ u r s) (Or.inr one_ne_zero)
    (fun p hp => ?_) (fun p hp => ?_)
  · have hq := cs_q hW hs hτ hp
    have hg : (cg S n τ τ true s r).Good := cg_good hW hs h1 (by omega) (fun _ => hτ)
    have b := CellG'.top_none hg hq (Plc.cg_roof_none (by omega))
    rw [yT_of (h := by omega)] at b
    simp only [cons_val_one, cons_val_zero] at b
    linarith
  · have hq := cs_q hW hs hτ hp
    have hg : (cg S n τ τ true s (r + 1)).Good := cg_good hW hs h1 h2 (fun _ => hτ)
    obtain ⟨-, -, b⟩ := CellG'.box hg hq
    rw [yB_of (h := by omega)] at b
    simp only [cons_val_one, cons_val_zero] at b
    have := Vp_mono_succ (S := S) (n := n) (τ := τ) (u := u) r s
    linarith

include hu in
/-- **The anti-diagonal neighbours** are separated by the stagger. -/
theorem dj_anti {s r : ℕ} (h1 : s + 1 < W S) (h2 : r + 1 < H n)
    (hpar : 16 * (τ : ℝ) ^ 2 ≤ (par S n (rkL S (r + 1) (s + 1)) : ℝ)) :
    Disjoint (interior (CS hW hs hτ u s (r + 1) (by omega) h2))
      (interior (CS hW hs hτ u (s + 1) r h1 (by omega))) := by
  have hx1 := abs_le.1 (xs_abs (n := n) hu r)
  have hx2 := abs_le.1 (xs_abs (n := n) hu (r + 1))
  have hX := Xq_step (S := S) (n := n) (r := r + 1) (s := s + 1) (by omega) h2 (by omega) h1
  rw [Nat.add_sub_cancel] at hX
  have hX' : (Xq S n r (s + 1) : ℝ) - Xq S n (r + 1) (s + 1) = par S n (rkL S (r + 1) (s + 1)) := by
    exact_mod_cast hX
  refine disj_lin 1 0 ((Xq S n (r + 1) (s + 1) : ℝ) + xs n u (r + 1)) (Or.inl one_ne_zero)
    (fun p hp => ?_) (fun p hp => ?_)
  · have hq := cs_q hW hs hτ hp
    have hg : (cg S n τ τ true s (r + 1)).Good := cg_good hW hs (by omega) h2 (fun _ => hτ)
    obtain ⟨-, b, -⟩ := CellG'.box hg hq
    rw [xR_of (h := fun h => by omega)] at b
    simp only [cons_val_zero] at b
    linarith
  · have hq := cs_q hW hs hτ hp
    have hg : (cg S n τ τ true (s + 1) r).Good := cg_good hW hs h1 (by omega) (fun _ => hτ)
    obtain ⟨b, -, -⟩ := CellG'.box hg hq
    rw [xL_of (h := fun h => by omega)] at b
    simp only [cons_val_zero] at b
    linarith

include hu in
/-- **The diagonal neighbours** are separated by the line of the diagonal. -/
theorem dj_diag {s r : ℕ} (h1 : s + 1 < W S) (h2 : r + 1 < H n) :
    Disjoint (interior (CS hW hs hτ u s r (by omega) (by omega)))
      (interior (CS hW hs hτ u (s + 1) (r + 1) h1 h2)) := by
  obtain ⟨l1, l2⟩ := lamt_bd hW hs (r := r + 1) (s := s + 1) (by omega) h2 (by omega) h1
  obtain ⟨d0, d1⟩ := del_bd (S := S) hs.τ0 (r + 1) (s + 1)
  have hP := par_pos (S := S) (n := n) (rkL S (r + 1) (s + 1))
  have hX := Xq_step (S := S) (n := n) (r := r + 1) (s := s + 1) (by omega) h2 (by omega) h1
  rw [Nat.add_sub_cancel] at hX
  have hY := Yt_step (S := S) (n := n) τ (r := r + 1) (s := s + 1) (by omega) h2 (by omega) h1
  rw [Nat.add_sub_cancel] at hY
  set L := lamt S n τ (r + 1) (s + 1) with hL
  set d := del S τ (r + 1) (s + 1) with hd
  set Pq := par S n (rkL S (r + 1) (s + 1)) with hPq
  have hL' : (1 / 5 : ℝ) ≤ L := by
    have := (Rat.cast_le (K := ℝ)).2 l1; push_cast at this; exact this
  have hL2 : (L : ℝ) ≤ 19 := by exact_mod_cast l2
  have hL0 : (L : ℝ) ≠ 0 := by linarith
  have hd0 : (0 : ℝ) ≤ d := by exact_mod_cast d0
  have hP' : (0 : ℝ) < Pq := by exact_mod_cast hP
  have hX' : (Xq S n r (s + 1) : ℝ) - Xq S n (r + 1) (s + 1) = Pq := by exact_mod_cast hX
  have hY' : (Yt S n τ (r + 1) s : ℝ) - Yt S n τ (r + 1) (s + 1) = L * Pq := by exact_mod_cast hY
  set A : ℝ := (Pq : ℝ) + (d : ℝ) / L with hA
  have hA0 : 0 < A := by have : (0 : ℝ) ≤ d / L := div_nonneg hd0 (by linarith); linarith
  have hLA : (L : ℝ) * A = L * Pq + d := by rw [hA, mul_add, mul_div_cancel₀ _ hL0]
  -- the two cuts
  have cutA : ∀ q ∈ ((cg S n τ τ true s r).vl
      (cg_good hW hs (show s < W S by omega) (show r < H n by omega) (fun _ => hτ))).set,
      (L : ℝ) * q 0 + q 1 ≤ (Yt S n τ (r + 1) (s + 1) : ℝ) - d + L * Xq S n r (s + 1) := by
    intro q hq
    have hg : (cg S n τ τ true s r).Good := cg_good hW hs (by omega) (by omega) (fun _ => hτ)
    have := CellG'.ne_line hg hq (Plc.cg_roof_none (by omega)) (Plc.ne_diag h2 h1) (L := L) hA0
      (by rw [xR_of (h := fun h => by omega)]; push_cast; linarith)
      (by rw [yT_of (h := by omega), hLA]; push_cast; linarith)
    rw [xR_of (h := fun h => by omega)] at this
    push_cast at this
    linarith
  have cutB : ∀ q ∈ ((cg S n τ τ true (s + 1) (r + 1)).vl (cg_good hW hs h1 h2 (fun _ => hτ))).set,
      (Yt S n τ (r + 1) (s + 1) : ℝ) + d + L * Xq S n r (s + 1) ≤ (L : ℝ) * q 0 + q 1 := by
    intro q hq
    have hg : (cg S n τ τ true (s + 1) (r + 1)).Good := cg_good hW hs h1 h2 (fun _ => hτ)
    have := CellG'.sw_line hg hq (Plc.sw_diag) (L := L) hA0
      (by rw [xL_of (h := fun h => by omega)]; push_cast; linarith)
      (by rw [yB_of (h := by omega), hLA]; push_cast; linarith)
    rw [xL_of (h := fun h => by omega)] at this
    push_cast at this
    nlinarith
  -- the path values
  have key : Vp S n τ u r s + L * (xs n u r - xs n u (r + 1)) ≤
      Vp S n τ u (r + 1) (s + 1) + 2 * d := by
    rcases hst : step S (r + 1) (s + 1) with _ | st
    · have hdτ : d = τ := by rw [hd]; unfold del; rw [hst]; rfl
      rw [hdτ]
      have v1 := abs_le.1 (Vp_abs (u := u) hW hs hu r s)
      have v2 := abs_le.1 (Vp_abs (u := u) hW hs hu (r + 1) (s + 1))
      have x1 := abs_le.1 (xs_abs (n := n) hu r)
      have x2 := abs_le.1 (xs_abs (n := n) hu (r + 1))
      obtain ⟨t0, t1⟩ := tau_small hs
      have hM : (Mf : ℝ) = 100000 := by unfold Mf; norm_num
      rw [hM] at v1 v2
      have hprod : (L : ℝ) * (xs n u r - xs n u (r + 1)) ≤ 19 * (16 * (τ : ℝ) ^ 2) := by
        have : |(L : ℝ) * (xs n u r - xs n u (r + 1))| ≤ 19 * (16 * (τ : ℝ) ^ 2) := by
          rw [abs_mul]
          refine mul_le_mul ?_ ?_ (abs_nonneg _) (by norm_num)
          · rw [abs_of_pos (by linarith)]; exact hL2
          · rw [abs_le]; constructor <;> linarith
        exact (abs_le.1 this).2
      nlinarith
    · have hd0' : d = 0 := by rw [hd]; exact Plc.del_zero (by rw [hst]; rfl)
      have hLe : L = st.lam0 + st.lam1 * τ := by rw [hL]; unfold lamt lamT; rw [hst]
      have := Vp_step (n := n) (τ := τ) (u := u) hst (by omega)
      simp only [Nat.add_sub_cancel] at this
      rw [hd0', ← hLe] at *
      push_cast
      linarith
  refine disj_lin L 1 ((Yt S n τ (r + 1) (s + 1) : ℝ) - d + L * Xq S n r (s + 1) +
      L * xs n u r + Vp S n τ u r s) (Or.inr one_ne_zero) (fun p hp => ?_) (fun p hp => ?_)
  · have := cutA _ (cs_q hW hs hτ hp)
    simp only [cons_val_zero, cons_val_one] at this
    linarith
  · have := cutB _ (cs_q hW hs hτ hp)
    simp only [cons_val_zero, cons_val_one] at this
    linarith

/-! ## Contacts of the anchors -/

theorem W_pos' : 0 < W S := W_posN

omit hu in
/-- **The left anchor and the cell above it** touch along the upper side of the anchor. -/
theorem dj_ancL_up (i : Fin (tmpl S n).nA) :
    Disjoint (interior (Shift (outV hW hs hτ (.ancL i)).set (tpl S n τ u (.ancL i))))
      (interior (CS hW hs hτ u 0 (3 * i + 3) W_pos' (up_lt i))) := by
  have hi : (i : ℕ) < n := i.2
  obtain ⟨a5, -, -, -, -, -, -, -⟩ := anc_small hW hs hi
  have ha : (0 : ℝ) < aL S n i := by exact_mod_cast aL_pos hW hi
  have a5' : (τ : ℝ) < aL S n i / 5 := by
    have := (Rat.cast_lt (K := ℝ)).2 a5; push_cast at this; exact this
  set a : ℝ := (aL S n i : ℝ) with ha_def
  set Y : ℝ := (Yt S n τ (3 * i + 3) 0 : ℝ) with hY_def
  refine disj_lin 1 a (a * (Y + 1 / 5) - u i) (Or.inl one_ne_zero) (fun p hp => ?_) (fun p hp => ?_)
  · have hq : p - tpl S n τ u (.ancL i) ∈ (outV hW hs hτ (.ancL i)).set := hp
    have := vl_half _ (α := 1) (β := a) (c := a * (Y + 1 / 5)) (fun v hv => by
      simp only [outV, Pc'.ancL, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl <;> simp only <;> push_cast <;> nlinarith) _ hq
    simp only [tpl, Pi.sub_apply, cons_val_zero, cons_val_one] at this
    have e : a * (u i / a) = u i := by field_simp
    nlinarith
  · have hq := cs_q hW hs hτ hp
    have hg : (cg S n τ τ true 0 (3 * i + 3)).Good := cg_good hW hs W_pos' (up_lt i) (fun _ => hτ)
    have hxL : (cg S n τ τ true 0 (3 * (i : ℕ) + 3)).xL = τ := xL_hc (h := ⟨(paired_anc hi).1, rfl⟩)
    have hyB : (cg S n τ τ true 0 (3 * (i : ℕ) + 3)).yB = Yt S n τ (3 * i + 3) 0 := yB_of (h := by omega)
    have := CellG'.sw_line hg hq (sw_ancL hi) (L := 1 / a) (A := a / 5 - τ) (by linarith)
      (by rw [hxL]; push_cast; ring)
      (by rw [hyB]; push_cast; rw [← ha_def]; field_simp; ring)
    rw [hxL] at this
    simp only [cons_val_zero, cons_val_one] at this
    rw [xs_hi hi, Vp_post hW (by norm_num)] at this
    push_cast at this
    have e : a * (1 / a) = 1 := by field_simp
    have e2 : a * (1 / a * (p 0 - -u i) + (p 1 - 0)) = p 0 + u i + a * p 1 := by
      field_simp; ring
    have e3 : a * (Y + 1 / 5 - τ / a + 1 / a * τ) = a * (Y + 1 / 5) := by field_simp; ring
    have := mul_le_mul_of_nonneg_left this ha.le
    rw [e2, e3] at this
    linarith

omit hu in
/-- **The left anchor and the cell below it** touch along the lower side of the anchor. -/
theorem dj_ancL_lo (i : Fin (tmpl S n).nA) :
    Disjoint (interior (CS hW hs hτ u 0 (3 * i + 2) W_pos' (lo_lt i)))
      (interior (Shift (outV hW hs hτ (.ancL i)).set (tpl S n τ u (.ancL i)))) := by
  have hi : (i : ℕ) < n := i.2
  obtain ⟨a5, -, -, -, -, -, -, -⟩ := anc_small hW hs hi
  have ha : (0 : ℝ) < aL S n i := by exact_mod_cast aL_pos hW hi
  have a5' : (τ : ℝ) < aL S n i / 5 := by
    have := (Rat.cast_lt (K := ℝ)).2 a5; push_cast at this; exact this
  set a : ℝ := (aL S n i : ℝ) with ha_def
  set Y : ℝ := (Yt S n τ (3 * i + 3) 0 : ℝ) with hY_def
  refine disj_lin (-1) a (a * (Y - 1 / 5) - u i) (Or.inl (by norm_num)) (fun p hp => ?_)
    (fun p hp => ?_)
  · have hq := cs_q hW hs hτ hp
    have hg : (cg S n τ τ true 0 (3 * i + 2)).Good := cg_good hW hs W_pos' (lo_lt i) (fun _ => hτ)
    have hxL : (cg S n τ τ true 0 (3 * (i : ℕ) + 2)).xL = τ := xL_hc (h := ⟨(paired_anc hi).2, rfl⟩)
    have hyT : (cg S n τ τ true 0 (3 * (i : ℕ) + 2)).yT = Yt S n τ (3 * i + 3) 0 := by
      rw [yT_of (h := by have := up_lt i; omega)]
    have := CellG'.nw_line hg hq (Plc.cg_roof_none (by have := up_lt i; omega)) (nw_ancL hi)
      (M := 1 / a) (A := a / 5 - τ) (by linarith)
      (by rw [hxL]; push_cast; ring)
      (by rw [hyT]; push_cast; rw [← ha_def]; field_simp; ring)
    rw [hyT] at this
    simp only [cons_val_zero, cons_val_one] at this
    rw [xs_lo hi, Vp_post hW (by norm_num)] at this
    push_cast at this
    have e2 : a * (p 1 - 0 - 1 / a * (p 0 - u i)) = a * p 1 - p 0 + u i := by field_simp; ring
    have e3 : a * (Y - 1 / a * (a / 5)) = a * (Y - 1 / 5) := by field_simp
    have := mul_le_mul_of_nonneg_left this ha.le
    rw [e2, e3] at this
    linarith
  · have hq : p - tpl S n τ u (.ancL i) ∈ (outV hW hs hτ (.ancL i)).set := hp
    have := vl_half _ (α := 1) (β := -a) (c := -(a * (Y - 1 / 5))) (fun v hv => by
      simp only [outV, Pc'.ancL, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl <;> simp only <;> push_cast <;> nlinarith) _ hq
    simp only [tpl, Pi.sub_apply, cons_val_zero, cons_val_one] at this
    have e : a * (u i / a) = u i := by field_simp
    nlinarith

omit hu in
/-- **The right anchor and the cell above it.** -/
theorem dj_ancR_up (i : Fin (tmpl S n).nA) :
    Disjoint (interior (Shift (outV hW hs hτ (.ancR i)).set (tpl S n τ u (.ancR i))))
      (interior (CS hW hs hτ u (W S - 1) (3 * i + 3) Wm1_lt (up_lt i))) := by
  have hi : (i : ℕ) < n := i.2
  obtain ⟨-, -, -, -, a5, -, -, -⟩ := anc_small hW hs hi
  have ha : (0 : ℝ) < aR S n i := by exact_mod_cast aR_pos hW hi
  have a5' : (τ : ℝ) < aR S n i / 5 := by
    have := (Rat.cast_lt (K := ℝ)).2 a5; push_cast at this; exact this
  set a : ℝ := (aR S n i : ℝ) with ha_def
  set Y : ℝ := (Yt S n τ (3 * i + 3) (W S - 1) : ℝ) with hY_def
  refine disj_lin (-1) a (a * Y + a / 5 - W S + u i) (Or.inl (by norm_num)) (fun p hp => ?_)
    (fun p hp => ?_)
  · have hq : p - tpl S n τ u (.ancR i) ∈ (outV hW hs hτ (.ancR i)).set := hp
    have := vl_half _ (α := -1) (β := a) (c := a * Y + a / 5 - W S) (fun v hv => by
      simp only [outV, Pc'.ancR, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl <;> simp only <;> push_cast <;> nlinarith) _ hq
    simp only [tpl, Pi.sub_apply, cons_val_zero, cons_val_one] at this
    have e : a * (u i / a) = u i := by field_simp
    nlinarith
  · have hq := cs_q hW hs hτ hp
    have hg : (cg S n τ τ true (W S - 1) (3 * i + 3)).Good :=
      cg_good hW hs Wm1_lt (up_lt i) (fun _ => hτ)
    have hxR : (cg S n τ τ true (W S - 1) (3 * (i : ℕ) + 3)).xR = W S - τ :=
      xR_hc (h := ⟨(paired_anc hi).1, Wm1_add⟩)
    have hyB : (cg S n τ τ true (W S - 1) (3 * (i : ℕ) + 3)).yB = Yt S n τ (3 * i + 3) (W S - 1) :=
      yB_of (h := by omega)
    have := CellG'.se_line hg hq (se_ancR hi Wm1_add) (M := 1 / a) (A := a / 5 - τ) (by linarith)
      (by rw [hxR]; push_cast; ring)
      (by rw [hyB]; push_cast; rw [← ha_def]; field_simp; ring)
    rw [hyB] at this
    simp only [cons_val_zero, cons_val_one] at this
    rw [xs_hi hi, Vp_post hW Wm1_mod] at this
    push_cast at this
    have e2 : a * (p 1 - 0 - 1 / a * (p 0 - -u i)) = a * p 1 - p 0 - u i := by field_simp; ring
    have e3 : a * (Y - 1 / a * (W S - a / 5)) = a * Y - W S + a / 5 := by field_simp; ring
    have := mul_le_mul_of_nonneg_left this ha.le
    rw [e2, e3] at this
    linarith

omit hu in
/-- **The right anchor and the cell below it.** -/
theorem dj_ancR_lo (i : Fin (tmpl S n).nA) :
    Disjoint (interior (CS hW hs hτ u (W S - 1) (3 * i + 2) Wm1_lt (lo_lt i)))
      (interior (Shift (outV hW hs hτ (.ancR i)).set (tpl S n τ u (.ancR i)))) := by
  have hi : (i : ℕ) < n := i.2
  obtain ⟨-, -, -, -, a5, -, -, -⟩ := anc_small hW hs hi
  have ha : (0 : ℝ) < aR S n i := by exact_mod_cast aR_pos hW hi
  have a5' : (τ : ℝ) < aR S n i / 5 := by
    have := (Rat.cast_lt (K := ℝ)).2 a5; push_cast at this; exact this
  set a : ℝ := (aR S n i : ℝ) with ha_def
  set Y : ℝ := (Yt S n τ (3 * i + 3) (W S - 1) : ℝ) with hY_def
  refine disj_lin 1 a (a * Y - a / 5 + W S + u i) (Or.inl one_ne_zero) (fun p hp => ?_)
    (fun p hp => ?_)
  · have hq := cs_q hW hs hτ hp
    have hg : (cg S n τ τ true (W S - 1) (3 * i + 2)).Good :=
      cg_good hW hs Wm1_lt (lo_lt i) (fun _ => hτ)
    have hxR : (cg S n τ τ true (W S - 1) (3 * (i : ℕ) + 2)).xR = W S - τ :=
      xR_hc (h := ⟨(paired_anc hi).2, Wm1_add⟩)
    have hyT : (cg S n τ τ true (W S - 1) (3 * (i : ℕ) + 2)).yT =
        Yt S n τ (3 * i + 3) (W S - 1) := by
      rw [yT_of (h := by have := up_lt i; omega)]
    have := CellG'.ne_line hg hq (Plc.cg_roof_none (by have := up_lt i; omega)) (ne_ancR hi Wm1_add)
      (L := 1 / a) (A := a / 5 - τ) (by linarith)
      (by rw [hxR]; push_cast; ring)
      (by rw [hyT]; push_cast; rw [← ha_def]; field_simp; ring)
    rw [hxR] at this
    simp only [cons_val_zero, cons_val_one] at this
    rw [xs_lo hi, Vp_post hW Wm1_mod] at this
    push_cast at this
    have e2 : a * (1 / a * (p 0 - u i) + (p 1 - 0)) = p 0 - u i + a * p 1 := by field_simp; ring
    have e3 : a * (Y - 1 / 5 + τ / a + 1 / a * (W S - τ)) = a * Y - a / 5 + W S := by
      field_simp; ring
    have := mul_le_mul_of_nonneg_left this ha.le
    rw [e2, e3] at this
    linarith
  · have hq : p - tpl S n τ u (.ancR i) ∈ (outV hW hs hτ (.ancR i)).set := hp
    have := vl_half _ (α := -1) (β := -a) (c := -(a * Y - a / 5 + W S)) (fun v hv => by
      simp only [outV, Pc'.ancR, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl <;> simp only <;> push_cast <;> nlinarith) _ hq
    simp only [tpl, Pi.sub_apply, cons_val_zero, cons_val_one] at this
    have e : a * (u i / a) = u i := by field_simp
    nlinarith

/-! ## Contacts of the top triangles -/

omit hu in
include hs hτ in
theorem g_bd {j : ℕ} (hj : j < nT S) :
    0 < (gOf S j : ℝ) ∧ (gOf S j : ℝ) ≤ 7 / 5 ∧
      (gOf S j : ℝ) * ((1 / 5 - (τ : ℝ)) / (gOf S j : ℝ)) = 1 / 5 - τ := by
  have g0 : (0 : ℝ) < gOf S j := by exact_mod_cast gOf_pos (S := S) j
  obtain ⟨e1, -⟩ := tri_small hs hj
  have e1' : (1 / 7 : ℝ) ≤ (1 / 5 - (τ : ℝ)) / (gOf S j : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).2 e1; push_cast at this; exact this
  have hge : (gOf S j : ℝ) * ((1 / 5 - (τ : ℝ)) / (gOf S j : ℝ)) = 1 / 5 - τ := by
    field_simp
  have := mul_le_mul_of_nonneg_left e1' g0.le
  have t0 : (0 : ℝ) ≤ τ := by exact_mod_cast hτ.le
  exact ⟨g0, by linarith, hge⟩

omit hu in
include hW hs in
theorem seam_X {j : ℕ} :
    |((Xq S n (H n - 1) (triSeam S j) : ℚ) : ℝ) - (triSeam S j : ℝ)| ≤ 1 / 2000 := by
  have hX := (ctx hW hs).1 (H n - 1) (triSeam S j)
  rw [abs_le]; constructor
  · have := (Rat.cast_le (K := ℝ)).2 hX.2; push_cast at this ⊢; linarith
  · have := (Rat.cast_le (K := ℝ)).2 hX.1; push_cast at this ⊢; linarith

theorem Hm1_np : ¬ paired n (H n - 1) := by unfold paired H; omega

omit hu in
/-- **The top triangle and the cell to the left of its seam.** -/
theorem dj_topL (j : Fin (tmpl S n).nT) :
    Disjoint (interior (CS hW hs hτ u (triSeam S j - 1) (H n - 1) (tl_lt j) Hm1_lt))
      (interior (Shift (outV hW hs hτ (.top j)).set (tpl S n τ u (.top j)))) := by
  have hj : (j : ℕ) < nT S := j.2
  obtain ⟨g0, g7, hge⟩ := g_bd hs hτ hj
  have hsX := abs_le.1 (seam_X hW hs (n := n) (j := j))
  have t0 : (0 : ℝ) ≤ τ := by exact_mod_cast hτ.le
  have t1 : (τ : ℝ) ≤ 1 / 10 := by
    have := (Rat.cast_le (K := ℝ)).2 (hs.τκ.trans κ_le'); push_cast at this; linarith
  have tp : (0 : ℝ) ≤ (tipT S τ j).2 := by exact_mod_cast (tipT_snd hs.τ0 hj).1
  have htx : ((tipT S τ j).1 : ℝ) = triSeam S j := by rw [tipT_fst]; push_cast; ring
  set g : ℝ := (gOf S j : ℝ) with hg
  set X : ℝ := ((Xq S n (H n - 1) (triSeam S j) : ℚ) : ℝ) with hX
  have hg1 : g * (X - triSeam S j) ≤ g * (1 / 2000) := mul_le_mul_of_nonneg_left (by linarith) g0.le
  have hg2 : g * (triSeam S j - X) ≤ g * (1 / 2000) := mul_le_mul_of_nonneg_left (by linarith) g0.le
  refine disj_lin g 1 (g * X + H n - 1 / 5 + vL S n τ u j) (Or.inr one_ne_zero) (fun p hp => ?_)
    (fun p hp => ?_)
  · have hq := cs_q hW hs hτ hp
    have hc : (cg S n τ τ true (triSeam S j - 1) (H n - 1)).Good :=
      cg_good hW hs (tl_lt j) Hm1_lt (fun _ => hτ)
    have hxR : (cg S n τ τ true (triSeam S j - 1) (H n - 1)).xR = Xq S n (H n - 1) (triSeam S j) := by
      rw [xR_of (h := fun h => Hm1_np h.1), tl_add]
    have hyT : (cg S n τ τ true (triSeam S j - 1) (H n - 1)).yT = H n - τ := yT_hc (h := Hm1_add)
    have hroof : (cg S n τ τ true (triSeam S j - 1) (H n - 1)).roof = none :=
      cg_roof_plain (top_plain (by have := triSeam_mod (S := S) j; have := triSeam_pos (S := S) (j := j); omega))
    have := CellG'.ne_line hc hq hroof (ne_top hj (tl_add j)) (L := g)
      (A := (1 / 5 - (τ : ℝ)) / g) (div_pos (by linarith) g0)
      (by rw [hxR]; push_cast; ring)
      (by rw [hyT]; push_cast; rw [hge]; ring)
    rw [hxR] at this
    simp only [cons_val_zero, cons_val_one] at this
    rw [xs_un Hm1_np] at this
    push_cast at this
    unfold vL
    linarith
  · have hq : p - tpl S n τ u (.top j) ∈ (outV hW hs hτ (.top j)).set := hp
    have := vl_half _ (α := -g) (β := -1) (c := -(g * X + H n - 1 / 5)) (fun v hv => by
      simp only [outV, Pc'.top, Pc'.topList, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> simp only <;> push_cast
      · linarith
      · linarith
      · linarith
      · rw [htx]; linarith) _ hq
    simp only [tpl, Pi.sub_apply, cons_val_zero, cons_val_one] at this
    have e : g * ((vL S n τ u j - vR S n τ u j) / (2 * g)) + (vL S n τ u j + vR S n τ u j) / 2 =
        vL S n τ u j := by field_simp; ring
    linarith

omit hu in
/-- **The top triangle and the cell to the right of its seam.** -/
theorem dj_topR (j : Fin (tmpl S n).nT) :
    Disjoint (interior (CS hW hs hτ u (triSeam S j) (H n - 1) (tri_lt j.2) Hm1_lt))
      (interior (Shift (outV hW hs hτ (.top j)).set (tpl S n τ u (.top j)))) := by
  have hj : (j : ℕ) < nT S := j.2
  obtain ⟨g0, g7, hge⟩ := g_bd hs hτ hj
  have hsX := abs_le.1 (seam_X hW hs (n := n) (j := j))
  have t0 : (0 : ℝ) ≤ τ := by exact_mod_cast hτ.le
  have t1 : (τ : ℝ) ≤ 1 / 10 := by
    have := (Rat.cast_le (K := ℝ)).2 (hs.τκ.trans κ_le'); push_cast at this; linarith
  have tp : (0 : ℝ) ≤ (tipT S τ j).2 := by exact_mod_cast (tipT_snd hs.τ0 hj).1
  have htx : ((tipT S τ j).1 : ℝ) = triSeam S j := by rw [tipT_fst]; push_cast; ring
  set g : ℝ := (gOf S j : ℝ) with hg
  set X : ℝ := ((Xq S n (H n - 1) (triSeam S j) : ℚ) : ℝ) with hX
  have hg1 : g * (X - triSeam S j) ≤ g * (1 / 2000) := mul_le_mul_of_nonneg_left (by linarith) g0.le
  have hg2 : g * (triSeam S j - X) ≤ g * (1 / 2000) := mul_le_mul_of_nonneg_left (by linarith) g0.le
  refine disj_lin (-g) 1 (H n - 1 / 5 - g * X + vR S n τ u j) (Or.inr one_ne_zero)
    (fun p hp => ?_) (fun p hp => ?_)
  · have hq := cs_q hW hs hτ hp
    have hc : (cg S n τ τ true (triSeam S j) (H n - 1)).Good :=
      cg_good hW hs (tri_lt j.2) Hm1_lt (fun _ => hτ)
    have hxL : (cg S n τ τ true (triSeam S j) (H n - 1)).xL = Xq S n (H n - 1) (triSeam S j) :=
      xL_of (h := fun h => Hm1_np h.1)
    have hyT : (cg S n τ τ true (triSeam S j) (H n - 1)).yT = H n - τ := yT_hc (h := Hm1_add)
    have hroof : (cg S n τ τ true (triSeam S j) (H n - 1)).roof = none :=
      cg_roof_plain (top_plain (by have := triSeam_mod (S := S) j; omega))
    have := CellG'.nw_line hc hq hroof (nw_top hj) (M := g)
      (A := (1 / 5 - (τ : ℝ)) / g) (div_pos (by linarith) g0)
      (by rw [hxL]; push_cast; ring)
      (by rw [hyT]; push_cast; rw [hge]; ring)
    rw [hyT] at this
    simp only [cons_val_zero, cons_val_one] at this
    rw [xs_un Hm1_np] at this
    push_cast at this
    unfold vR
    linarith
  · have hq : p - tpl S n τ u (.top j) ∈ (outV hW hs hτ (.top j)).set := hp
    have := vl_half _ (α := g) (β := -1) (c := -(H n - 1 / 5 - g * X)) (fun v hv => by
      simp only [outV, Pc'.top, Pc'.topList, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> simp only <;> push_cast
      · linarith
      · linarith
      · linarith
      · rw [htx]; linarith) _ hq
    simp only [tpl, Pi.sub_apply, cons_val_zero, cons_val_one] at this
    have e : -g * ((vL S n τ u j - vR S n τ u j) / (2 * g)) + (vL S n τ u j + vR S n τ u j) / 2 =
        vR S n τ u j := by field_simp; ring
    linarith

/-! ## All pairs -/

theorem cc_eta (k : Cell (tmpl S n).D) : cc (k 0) (k 1) (cellW k) (cellH k) = k := by
  funext c; fin_cases c <;> rfl

theorem bxc_x (s r : ℕ) (hsW : s < W S) :
    0 ≤ (bxc S n s r).1 ∧ (s : ℝ) - 1 / 100 ≤ (bxc S n s r).1 ∧
      (bxc S n s r).2.1 ≤ W S ∧ (bxc S n s r).2.1 ≤ (s : ℝ) + 1 + 1 / 100 := by
  have c1 : (s : ℝ) + 1 ≤ W S := by exact_mod_cast hsW
  unfold bxc
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · split_ifs with h
    · exact le_refl _
    · have : (1 : ℝ) ≤ s := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
      linarith
  · split_ifs with h
    · subst h; norm_num
    · exact le_refl _
  · split_ifs with h
    · exact le_refl _
    · have : (s : ℝ) + 2 ≤ W S := by exact_mod_cast (show s + 2 ≤ W S by omega)
      linarith
  · split_ifs with h
    · have : (s : ℝ) + 1 = W S := by exact_mod_cast h
      linarith
    · exact le_refl _

theorem bxc_y (s r : ℕ) (hrH : r < H n) :
    0 ≤ (bxc S n s r).2.2.1 ∧ (r : ℝ) - 1 / 100 ≤ (bxc S n s r).2.2.1 ∧
      (bxc S n s r).2.2.2 ≤ (r : ℝ) + 1 + 1 / 50 ∧
      (r + 1 < H n → (bxc S n s r).2.2.2 ≤ (r : ℝ) + 1 + 1 / 100) := by
  unfold bxc
  dsimp only
  refine ⟨?_, ?_, ?_, fun h' => ?_⟩
  · split_ifs with h
    · exact le_refl _
    · have : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
      linarith
  · split_ifs with h
    · subst h; norm_num
    · exact le_refl _
  · split_ifs with h
    · have : (r : ℝ) + 1 = H n := by exact_mod_cast h
      linarith
    · linarith
  · rw [if_neg (by omega)]

theorem fi (i : Fin (tmpl S n).nA) : (0 : ℝ) ≤ ((i : ℕ) : ℝ) ∧ ((i : ℕ) : ℝ) + 1 ≤ n := by
  have hi : (i : ℕ) < n := i.2
  exact ⟨Nat.cast_nonneg _, by exact_mod_cast hi⟩

theorem fj (j : Fin (tmpl S n).nT) : (1 : ℝ) ≤ (triSeam S j : ℝ) ∧ (triSeam S j : ℝ) + 1 ≤ W S :=
  ⟨by exact_mod_cast triSeam_pos, by exact_mod_cast tri_lt j.2⟩

theorem triSeam_inj {j j' : ℕ} (h : triSeam S j = triSeam S j') : j = j' := by
  unfold triSeam triBlock at h; split_ifs at h <;> omega

include hu in
theorem cs_bx (hh : (τ : ℝ) * (W S : ℝ) ^ 2 ≤ 1 / 100) {s r : ℕ} (h1 : s < W S) (h2 : r < H n) :
    ∀ p ∈ CS hW hs hτ u s r h1 h2, InB (bxc S n s r) p :=
  fun _ hp => bx_cell' hW hs hτ hu hh h1 h2 (cs_q hW hs hτ hp)

include hu in
/-- **Two cells.** -/
theorem dj_cc' (hh : (τ : ℝ) * (W S : ℝ) ^ 2 ≤ 1 / 100)
    (hpar : ∀ r s, 1 ≤ r → r < H n → 1 ≤ s → s < W S →
      16 * (τ : ℝ) ^ 2 ≤ (par S n (rkL S r s) : ℝ))
    {s r s' r' : ℕ} (h1 : s < W S) (h2 : r < H n) (h1' : s' < W S) (h2' : r' < H n)
    (hne : s ≠ s' ∨ r ≠ r') :
    Disjoint (interior (CS hW hs hτ u s r h1 h2)) (interior (CS hW hs hτ u s' r' h1' h2')) := by
  by_cases far : s + 2 ≤ s' ∨ s' + 2 ≤ s ∨ r + 2 ≤ r' ∨ r' + 2 ≤ r
  · refine disj_box (cs_bx hW hs hτ hu hh h1 h2) (cs_bx hW hs hτ hu hh h1' h2') ?_
    obtain ⟨-, a1, -, a2⟩ := bxc_x (n := n) s r h1
    obtain ⟨-, b1, -, b2⟩ := bxc_x (n := n) s' r' h1'
    obtain ⟨-, a3, a4, -⟩ := bxc_y (S := S) s r h2
    obtain ⟨-, b3, b4, -⟩ := bxc_y (S := S) s' r' h2'
    rcases far with h | h | h | h
    · have : (s : ℝ) + 2 ≤ s' := by exact_mod_cast h
      exact Or.inl (by linarith)
    · have : (s' : ℝ) + 2 ≤ s := by exact_mod_cast h
      exact Or.inr (Or.inl (by linarith))
    · have : (r : ℝ) + 2 ≤ r' := by exact_mod_cast h
      exact Or.inr (Or.inr (Or.inl (by linarith)))
    · have : (r' : ℝ) + 2 ≤ r := by exact_mod_cast h
      exact Or.inr (Or.inr (Or.inr (by linarith)))
  · rcases (by omega : (s' = s + 1 ∧ r' = r) ∨ (s = s' + 1 ∧ r' = r) ∨ (s' = s ∧ r' = r + 1) ∨
        (s' = s ∧ r = r' + 1) ∨ (s' = s + 1 ∧ r' = r + 1) ∨ (s = s' + 1 ∧ r = r' + 1) ∨
        (s = s' + 1 ∧ r' = r + 1) ∨ (s' = s + 1 ∧ r = r' + 1)) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩
    · exact dj_row hW hs hτ (by omega) (by omega)
    · exact (dj_row hW hs hτ (by omega) (by omega)).symm
    · exact dj_col hW hs hτ (by omega) (by omega)
    · exact (dj_col hW hs hτ (by omega) (by omega)).symm
    · exact dj_diag hW hs hτ hu (by omega) (by omega)
    · exact (dj_diag hW hs hτ hu (by omega) (by omega)).symm
    · exact (dj_anti hW hs hτ hu (by omega) (by omega)
        (hpar _ _ (by omega) (by omega) (by omega) (by omega))).symm
    · exact dj_anti hW hs hτ hu (by omega) (by omega)
        (hpar _ _ (by omega) (by omega) (by omega) (by omega))

include hu in
/-- **A cell and a piece that is not a cell.** -/
theorem dj_cell_o (hh : (τ : ℝ) * (W S : ℝ) ^ 2 ≤ 1 / 100) {s r : ℕ} (h1 : s < W S)
    (h2 : r < H n) (o : Pc (tmpl S n)) (ho : ∀ k, o ≠ .cell k) :
    Disjoint (interior (CS hW hs hτ u s r h1 h2))
      (interior (Shift (outV hW hs hτ o).set (tpl S n τ u o))) := by
  have hb := cs_bx hW hs hτ hu hh h1 h2
  obtain ⟨l1, l2, u1, u2⟩ := bxc_x (n := n) s r h1
  obtain ⟨l3, l4, u3, u4⟩ := bxc_y (S := S) s r h2
  have hb' := mem_bx hW hs hτ hu hh o
  have hHn : H n = 3 * n + 4 := rfl
  have hHr : (H n : ℝ) = 3 * n + 4 := by unfold H; push_cast; ring
  cases o with
  | base => exact disj_box hb hb' (Or.inr (Or.inr (Or.inr l3)))
  | wl => exact disj_box hb hb' (Or.inr (Or.inl l1))
  | wr => exact disj_box hb hb' (Or.inl u1)
  | cell k => exact absurd rfl (ho k)
  | ancL i =>
    have hi : (i : ℕ) < n := i.2
    obtain ⟨i0, i1⟩ := fi i
    by_cases hs0 : s = 0
    · subst hs0
      by_cases hlo : r = 3 * i + 2
      · subst hlo; exact dj_ancL_lo hW hs hτ i
      by_cases hup : r = 3 * i + 3
      · subst hup; exact (dj_ancL_up hW hs hτ i).symm
      refine disj_box hb hb' ?_
      rcases (by omega : r + 1 ≤ 3 * i + 2 ∨ 3 * i + 4 ≤ r) with h | h
      · have h' : (r : ℝ) + 1 ≤ 3 * ((i : ℕ) : ℝ) + 2 := by exact_mod_cast h
        have := u4 (by omega)
        exact Or.inr (Or.inr (Or.inl (by dsimp only [bx]; linarith)))
      · have h' : 3 * ((i : ℕ) : ℝ) + 4 ≤ r := by exact_mod_cast h
        exact Or.inr (Or.inr (Or.inr (by dsimp only [bx]; linarith)))
    · refine disj_box hb hb' (Or.inr (Or.inl ?_))
      have : (1 : ℝ) ≤ s := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hs0
      dsimp only [bx]; linarith
  | ancR i =>
    have hi : (i : ℕ) < n := i.2
    obtain ⟨i0, i1⟩ := fi i
    by_cases hsW : s + 1 = W S
    · have e : s = W S - 1 := by omega
      subst e
      by_cases hlo : r = 3 * i + 2
      · subst hlo; exact dj_ancR_lo hW hs hτ i
      by_cases hup : r = 3 * i + 3
      · subst hup; exact (dj_ancR_up hW hs hτ i).symm
      refine disj_box hb hb' ?_
      rcases (by omega : r + 1 ≤ 3 * i + 2 ∨ 3 * i + 4 ≤ r) with h | h
      · have h' : (r : ℝ) + 1 ≤ 3 * ((i : ℕ) : ℝ) + 2 := by exact_mod_cast h
        have := u4 (by omega)
        exact Or.inr (Or.inr (Or.inl (by dsimp only [bx]; linarith)))
      · have h' : 3 * ((i : ℕ) : ℝ) + 4 ≤ r := by exact_mod_cast h
        exact Or.inr (Or.inr (Or.inr (by dsimp only [bx]; linarith)))
    · refine disj_box hb hb' (Or.inl ?_)
      have : (s : ℝ) + 2 ≤ W S := by exact_mod_cast (show s + 2 ≤ W S by omega)
      dsimp only [bx]; linarith
  | top j =>
    obtain ⟨j0, j1⟩ := fj j
    have hj1 : 1 ≤ triSeam S j := triSeam_pos
    have hj2 : triSeam S j < W S := tri_lt j.2
    by_cases hr : r + 1 = H n
    · have e : r = H n - 1 := by omega
      subst e
      by_cases hl : s = triSeam S j - 1
      · subst hl; exact dj_topL hW hs hτ j
      by_cases hR : s = triSeam S j
      · subst hR; exact dj_topR hW hs hτ j
      refine disj_box hb hb' ?_
      rcases (by omega : s + 2 ≤ triSeam S j ∨ triSeam S j + 1 ≤ s) with h | h
      · have h' : (s : ℝ) + 2 ≤ triSeam S j := by exact_mod_cast h
        exact Or.inl (by dsimp only [bx]; linarith)
      · have h' : (triSeam S j : ℝ) + 1 ≤ s := by exact_mod_cast h
        exact Or.inr (Or.inl (by dsimp only [bx]; linarith))
    · refine disj_box hb hb' (Or.inr (Or.inr (Or.inl ?_)))
      have := u4 (by omega)
      have : (r : ℝ) + 2 ≤ H n := by exact_mod_cast (show r + 2 ≤ H n by omega)
      dsimp only [bx]; linarith

include hu in
/-- **Two pieces that are not cells** are separated by their boxes. -/
theorem dj_oo (hh : (τ : ℝ) * (W S : ℝ) ^ 2 ≤ 1 / 100) (o o' : Pc (tmpl S n))
    (ho : ∀ k, o ≠ .cell k) (ho' : ∀ k, o' ≠ .cell k) (hne : o ≠ o') :
    Disjoint (interior (Shift (outV hW hs hτ o).set (tpl S n τ u o)))
      (interior (Shift (outV hW hs hτ o').set (tpl S n τ u o'))) := by
  refine disj_box (mem_bx hW hs hτ hu hh o) (mem_bx hW hs hτ hu hh o') ?_
  have hHr : (H n : ℝ) = 3 * n + 4 := by unfold H; push_cast; ring
  have hW1 : (1 : ℝ) ≤ W S := by exact_mod_cast W_posN (S := S)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  cases o with
  | cell k => exact absurd rfl (ho k)
  | base =>
    cases o' with
    | cell k => exact absurd rfl (ho' k)
    | base => exact absurd rfl hne
    | wl => exact Or.inr (Or.inr (Or.inl (by dsimp only [bx]; linarith)))
    | wr => exact Or.inr (Or.inr (Or.inl (by dsimp only [bx]; linarith)))
    | ancL i' =>
      obtain ⟨i0, -⟩ := fi i'
      exact Or.inr (Or.inr (Or.inl (by dsimp only [bx]; linarith)))
    | ancR i' =>
      obtain ⟨i0, -⟩ := fi i'
      exact Or.inr (Or.inr (Or.inl (by dsimp only [bx]; linarith)))
    | top j' => exact Or.inr (Or.inr (Or.inl (by dsimp only [bx]; linarith)))
  | wl =>
    cases o' with
    | cell k => exact absurd rfl (ho' k)
    | base => exact Or.inr (Or.inr (Or.inr (by dsimp only [bx]; linarith)))
    | wl => exact absurd rfl hne
    | wr => exact Or.inl (by dsimp only [bx]; linarith)
    | ancL i' => exact Or.inl (by dsimp only [bx]; linarith)
    | ancR i' => exact Or.inl (by dsimp only [bx]; linarith)
    | top j' =>
      obtain ⟨j0, -⟩ := fj j'
      exact Or.inl (by dsimp only [bx]; linarith)
  | wr =>
    cases o' with
    | cell k => exact absurd rfl (ho' k)
    | base => exact Or.inr (Or.inr (Or.inr (by dsimp only [bx]; linarith)))
    | wl => exact Or.inr (Or.inl (by dsimp only [bx]; linarith))
    | wr => exact absurd rfl hne
    | ancL i' => exact Or.inr (Or.inl (by dsimp only [bx]; linarith))
    | ancR i' => exact Or.inr (Or.inl (by dsimp only [bx]; linarith))
    | top j' =>
      obtain ⟨-, j1⟩ := fj j'
      exact Or.inr (Or.inl (by dsimp only [bx]; linarith))
  | ancL i =>
    obtain ⟨i0, i1⟩ := fi i
    cases o' with
    | cell k => exact absurd rfl (ho' k)
    | base => exact Or.inr (Or.inr (Or.inr (by dsimp only [bx]; linarith)))
    | wl => exact Or.inr (Or.inl (by dsimp only [bx]; linarith))
    | wr => exact Or.inl (by dsimp only [bx]; linarith)
    | ancL i' =>
      have hii : (i : ℕ) ≠ i' := fun e => hne (by rw [Fin.ext e])
      rcases Nat.lt_or_gt_of_ne hii with h | h
      · have h' : ((i : ℕ) : ℝ) + 1 ≤ ((i' : ℕ) : ℝ) := by exact_mod_cast h
        exact Or.inr (Or.inr (Or.inl (by dsimp only [bx]; linarith)))
      · have h' : ((i' : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast h
        exact Or.inr (Or.inr (Or.inr (by dsimp only [bx]; linarith)))
    | ancR i' => exact Or.inl (by dsimp only [bx]; linarith)
    | top j' =>
      obtain ⟨j0, -⟩ := fj j'
      exact Or.inl (by dsimp only [bx]; linarith)
  | ancR i =>
    obtain ⟨i0, i1⟩ := fi i
    cases o' with
    | cell k => exact absurd rfl (ho' k)
    | base => exact Or.inr (Or.inr (Or.inr (by dsimp only [bx]; linarith)))
    | wl => exact Or.inr (Or.inl (by dsimp only [bx]; linarith))
    | wr => exact Or.inl (by dsimp only [bx]; linarith)
    | ancL i' => exact Or.inr (Or.inl (by dsimp only [bx]; linarith))
    | ancR i' =>
      have hii : (i : ℕ) ≠ i' := fun e => hne (by rw [Fin.ext e])
      rcases Nat.lt_or_gt_of_ne hii with h | h
      · have h' : ((i : ℕ) : ℝ) + 1 ≤ ((i' : ℕ) : ℝ) := by exact_mod_cast h
        exact Or.inr (Or.inr (Or.inl (by dsimp only [bx]; linarith)))
      · have h' : ((i' : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast h
        exact Or.inr (Or.inr (Or.inr (by dsimp only [bx]; linarith)))
    | top j' =>
      obtain ⟨-, j1⟩ := fj j'
      exact Or.inr (Or.inl (by dsimp only [bx]; linarith))
  | top j =>
    obtain ⟨j0, j1⟩ := fj j
    cases o' with
    | cell k => exact absurd rfl (ho' k)
    | base => exact Or.inr (Or.inr (Or.inr (by dsimp only [bx]; linarith)))
    | wl => exact Or.inr (Or.inl (by dsimp only [bx]; linarith))
    | wr => exact Or.inl (by dsimp only [bx]; linarith)
    | ancL i' => exact Or.inr (Or.inl (by dsimp only [bx]; linarith))
    | ancR i' => exact Or.inl (by dsimp only [bx]; linarith)
    | top j' =>
      have hjj : triSeam S j ≠ triSeam S j' := fun e => hne (by rw [Fin.ext (triSeam_inj e)])
      rcases Nat.lt_or_gt_of_ne hjj with h | h
      · have h' : (triSeam S j : ℝ) + 1 ≤ triSeam S j' := by exact_mod_cast h
        exact Or.inl (by dsimp only [bx]; linarith)
      · have h' : (triSeam S j' : ℝ) + 1 ≤ triSeam S j := by exact_mod_cast h
        exact Or.inr (Or.inl (by dsimp only [bx]; linarith))

include hu in
/-- **The intended placement is a packing.** -/
theorem tpl_disj (hh : (τ : ℝ) * (W S : ℝ) ^ 2 ≤ 1 / 100)
    (hpar : ∀ r s, 1 ≤ r → r < H n → 1 ≤ s → s < W S →
      16 * (τ : ℝ) ^ 2 ≤ (par S n (rkL S r s) : ℝ)) :
    ∀ k k' : Pc (tmpl S n), k ≠ k' →
      Disjoint (interior (Shift (outV hW hs hτ k).set (tpl S n τ u k)))
        (interior (Shift (outV hW hs hτ k').set (tpl S n τ u k'))) := by
  have Hc : ∀ k1 : Cell (tmpl S n).D,
      Shift (outV hW hs hτ (.cell k1)).set (tpl S n τ u (.cell k1)) =
        CS hW hs hτ u (k1 0) (k1 1) (cellW k1) (cellH k1) := by
    intro k1; unfold CS; rw [cc_eta]
  intro k k' hne
  by_cases hk : ∃ k1, k = .cell k1
  · obtain ⟨k1, rfl⟩ := hk
    by_cases hk' : ∃ k2, k' = .cell k2
    · obtain ⟨k2, rfl⟩ := hk'
      rw [Hc, Hc]
      refine dj_cc' hW hs hτ hu hh hpar _ _ _ _ ?_
      by_contra hc
      simp only [ne_eq, not_or, not_not] at hc
      apply hne; congr 1; funext c; fin_cases c
      · exact Fin.ext hc.1
      · exact Fin.ext hc.2
    · rw [Hc]
      exact dj_cell_o hW hs hτ hu hh _ _ k' (fun k2 h => hk' ⟨k2, h⟩)
  · by_cases hk' : ∃ k2, k' = .cell k2
    · obtain ⟨k2, rfl⟩ := hk'
      rw [Hc]
      exact (dj_cell_o hW hs hτ hu hh _ _ k (fun k1 h => hk ⟨k1, h⟩)).symm
    · exact dj_oo hW hs hτ hu hh k k' (fun k1 h => hk ⟨k1, h⟩) (fun k2 h => hk' ⟨k2, h⟩) hne

end

end Hull.Cham.Lay
