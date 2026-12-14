import Cham.LockIn

/-!
# Balls inside the pieces of the zero tiling, and a ball around them
-/

namespace Hull.Cham

open Matrix Set Metric

/-- A ball whose center has slack `ρ ‖n‖₁` in every row is inside. -/
theorem ball_sub_hSet {L : RRep} {xc : P} {ρ : ℝ}
    (h : ∀ q ∈ L, q.1 ⬝ᵥ xc + ρ * (|q.1 0| + |q.1 1|) ≤ q.2) : closedBall xc ρ ⊆ HSet L := by
  intro y hy q hq
  have h1 := abs_dot_le q.1 (y - xc)
  rw [mem_closedBall, dist_eq_norm] at hy
  have h2 : (|q.1 0| + |q.1 1|) * ‖y - xc‖ ≤ (|q.1 0| + |q.1 1|) * ρ :=
    mul_le_mul_of_nonneg_left hy (by positivity)
  rw [dotProduct_sub] at h1
  have := (abs_le.1 h1).2
  have := h q hq
  linarith

theorem box_of_ball {c y : P} {ρ : ℝ} (h : y ∈ closedBall c ρ) :
    |y 0 - c 0| ≤ ρ ∧ |y 1 - c 1| ≤ ρ := by
  rw [mem_closedBall, dist_eq_norm] at h
  exact ⟨(by simpa using norm_le_pi_norm (y - c) 0 : |y 0 - c 0| ≤ ‖y - c‖).trans h,
    (by simpa using norm_le_pi_norm (y - c) 1 : |y 1 - c 1| ≤ ‖y - c‖).trans h⟩

theorem seg_slack_q {a b p : ℚ × ℚ} {ρ : ℚ}
    (h : ρ * (|b.2 - a.2| + |b.1 - a.1|) ≤ (b.1 - a.1) * (p.2 - a.2) - (b.2 - a.2) * (p.1 - a.1)) :
    (segRow (qp a) (qp b)).1 ⬝ᵥ qp p + (ρ : ℝ) * (|(segRow (qp a) (qp b)).1 0| +
      |(segRow (qp a) (qp b)).1 1|) ≤ (segRow (qp a) (qp b)).2 := by
  rw [segRow_slack]; simp only [qp0, qp1]; exact_mod_cast h

/-- **A ball in a cell** of width and height at least `9/10` whose cuts are at most `1/4` deep. -/
theorem CellG.ball {g : CellG} (hg : g.Good) (hr : g.roof = none) (hw : 9 / 10 ≤ g.xR - g.xL)
    (hh : 9 / 10 ≤ g.yT - g.yB)
    (hsw : ∀ c, g.sw = some c → c.1 - g.xL ≤ 1 / 4 ∧ c.2 - g.yB ≤ 1 / 4)
    (hse : ∀ c, g.se = some c → g.xR - c.1 ≤ 1 / 4 ∧ c.2 - g.yB ≤ 1 / 4)
    (hne : ∀ c, g.ne = some c → g.yT - c.1 ≤ 1 / 4 ∧ g.xR - c.2 ≤ 1 / 4)
    (hnw : ∀ c, g.nw = some c → c.1 - g.xL ≤ 1 / 4 ∧ g.yT - c.2 ≤ 1 / 4)
    {ρ : ℚ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 20) :
    closedBall (qp ((g.xL + g.xR) / 2, (g.yB + g.yT) / 2)) (ρ : ℝ) ⊆ (g.vl hg).set := by
  rw [← CellG.hSet_vl]
  apply ball_sub_hSet
  obtain ⟨gsw, gse, gne, gnw, -, -, -, -, -⟩ := hg
  rcases g with ⟨xL, xR, yB, yT, sw, se, ne, nw, roof⟩
  simp only at hr hw hh hsw hse hne hnw gsw gse gne gnw ⊢
  subst hr
  have hw' : (9 / 10 : ℝ) ≤ (xR : ℝ) - xL := by
    have := (Rat.cast_le (K := ℝ)).2 hw; push_cast at this; linarith
  have hh' : (9 / 10 : ℝ) ≤ (yT : ℝ) - yB := by
    have := (Rat.cast_le (K := ℝ)).2 hh; push_cast at this; linarith
  have hρ' : (ρ : ℝ) ≤ 1 / 20 := by
    have := (Rat.cast_le (K := ℝ)).2 hρ; push_cast at this; linarith
  have hρ0' : (0 : ℝ) ≤ ρ := by
    have := (Rat.cast_le (K := ℝ)).2 hρ0; push_cast at this; linarith
  intro q hq
  simp only [CellG.natRows, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with hq | rfl | hq | rfl | hq | rfl
  · rcases sw with _ | c
    · simp at hq
    · simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hq
      subst hq
      obtain ⟨c1, c2⟩ := hsw c rfl
      obtain ⟨d1, d2⟩ := gsw c rfl
      apply seg_slack_q
      dsimp only
      rw [abs_of_neg (by linarith), abs_of_pos (by linarith)]
      nlinarith
  · simp only [dot_two, qp0, qp1, cons_val_zero, cons_val_one]; push_cast
    simp only [abs_zero, abs_neg, abs_one]; linarith
  · rcases se with _ | c
    · simp at hq
    · simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hq
      subst hq
      obtain ⟨c1, c2⟩ := hse c rfl
      obtain ⟨d1, d2⟩ := gse c rfl
      apply seg_slack_q
      dsimp only
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
      nlinarith
  · simp only [dot_two, qp0, qp1, cons_val_zero, cons_val_one]; push_cast
    simp only [abs_zero, abs_one]; linarith
  · rcases hq with hq | rfl | hq
    · rcases ne with _ | c
      · simp at hq
      · simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hq
        subst hq
        obtain ⟨c1, c2⟩ := hne c rfl
        obtain ⟨d1, d2⟩ := gne c rfl
        apply seg_slack_q
        dsimp only
        rw [abs_of_pos (by linarith), abs_of_neg (by linarith)]
        nlinarith
    · simp only [dot_two, qp0, qp1, cons_val_zero, cons_val_one]; push_cast
      simp only [abs_zero, abs_one]; linarith
    · rcases nw with _ | c
      · simp at hq
      · simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hq
        subst hq
        obtain ⟨c1, c2⟩ := hnw c rfl
        obtain ⟨d1, d2⟩ := gnw c rfl
        apply seg_slack_q
        dsimp only
        rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
        nlinarith
  · simp only [dot_two, qp0, qp1, cons_val_zero, cons_val_one]; push_cast
    simp only [abs_zero, abs_neg, abs_one]; linarith

namespace Lay

open Sig

variable {S : Sys} {n : ℕ}

theorem tri_le (j : ℕ) : 0 < (1 / 5 - 0) / gOf S j ∧ (1 / 5 - 0) / gOf S j ≤ 1 / 5 := by
  have g1 := gOf_gt (S := S) j
  exact ⟨div_pos (by norm_num) (by linarith), by rw [div_le_iff₀ (by linarith)]; nlinarith⟩

/-- The cells of the zero tiling contain a ball of radius `1/20` at their centers. -/
theorem cg0_ball (hW : WF S n) {s r : ℕ} (hg) {ρ : ℚ} (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ 1 / 20) :
    closedBall (qp (((cg S n 0 0 false s r).xL + (cg S n 0 0 false s r).xR) / 2,
      ((cg S n 0 0 false s r).yB + (cg S n 0 0 false s r).yT) / 2)) (ρ : ℝ) ⊆
      ((cg S n 0 0 false s r).vl hg).set := by
  have hs := sm_zero (S := S)
  obtain ⟨hX, hY, -, -⟩ := ctx (n := n) hW hs
  obtain ⟨xl1, xl2⟩ := cg_xL (out := false) (s := s) (r := r) hW hs
  obtain ⟨xr1, xr2⟩ := cg_xR (out := false) (s := s) (r := r) hW hs
  obtain ⟨yb1, yb2⟩ := cg_yB (out := false) (s := s) (r := r) hW hs
  obtain ⟨yt1, yt2⟩ := cg_yT (out := false) (s := s) (r := r) hW hs
  refine CellG.ball hg cg0_roof (by linarith) (by linarith) ?_ ?_ ?_ ?_ hρ0 hρ
  · intro c hc
    simp only [cg] at hc
    split_ifs at hc with h1 h2
    · cases hc
      simp only [del_zero, zero_div, add_zero]
      have := hX (r - 1) s; have := hY r (s - 1)
      constructor <;> linarith
    · rcases ha : ancOf n r with _ | a <;> rw [ha] at hc <;> cases hc
      obtain ⟨-, ha'⟩ := ancOf_spec ha
      have := aL_mem hW ha'; have := alpha_le (S := S); have := alpha_pos (S := S)
      simp only [zero_div, sub_zero]
      have := hY r 0
      subst h2
      constructor <;> push_cast at xl1 <;> linarith
  · intro c hc
    simp only [cg] at hc
    split_ifs at hc with h1
    rcases ha : ancOf n r with _ | a <;> rw [ha] at hc <;> cases hc
    obtain ⟨-, ha'⟩ := ancOf_spec ha
    have := aR_mem hW ha'; have := alpha_le (S := S); have := alpha_pos (S := S)
    simp only [zero_div, sub_zero]
    have := hY r (W S - 1)
    have e : ((W S - 1 : ℕ) : ℚ) = s := by rw [← h1]; simp
    have e' : (W S : ℚ) = s + 1 := by rw [← h1]; push_cast; ring
    constructor <;> linarith
  · intro c hc
    simp only [cg] at hc
    split_ifs at hc with h1 h2 h3
    · cases hc
      simp only [del_zero, zero_div, sub_zero]
      have := hX (r + 1) (s + 1); have := hY (r + 1) (s + 1)
      push_cast at *
      constructor <;> linarith
    · rcases ha : ancOf n (r + 1) with _ | a <;> rw [ha] at hc <;> cases hc
      obtain ⟨-, ha'⟩ := ancOf_spec ha
      have := aR_mem hW ha'; have := alpha_le (S := S); have := alpha_pos (S := S)
      simp only [zero_div, add_zero]
      have := hY (r + 1) (W S - 1)
      have e' : (W S : ℚ) = s + 1 := by rw [← h2]; push_cast; ring
      push_cast at *
      constructor <;> linarith
    · rcases ha : triOf S (s + 1) with _ | j <;> rw [ha] at hc <;> cases hc
      obtain ⟨t1, t2⟩ := tri_le (S := S) j
      have := hX (H n - 1) (s + 1)
      have e : ((H n : ℚ)) = r + 1 := by rw [← h3]; push_cast; ring
      push_cast at *
      constructor <;> linarith
  · intro c hc
    simp only [cg] at hc
    split_ifs at hc with h1 h2
    · rcases ha : ancOf n (r + 1) with _ | a <;> rw [ha] at hc <;> cases hc
      obtain ⟨-, ha'⟩ := ancOf_spec ha
      have := aL_mem hW ha'; have := alpha_le (S := S); have := alpha_pos (S := S)
      simp only [zero_div, add_zero]
      have := hY (r + 1) 0
      subst h1
      push_cast at *
      constructor <;> linarith
    · rcases ha : triOf S s with _ | j <;> rw [ha] at hc <;> cases hc
      obtain ⟨t1, t2⟩ := tri_le (S := S) j
      have := hX (H n - 1) s
      have e : ((H n : ℚ)) = r + 1 := by rw [← h2]; push_cast; ring
      push_cast at *
      constructor <;> linarith

/-- The centers of the balls in the pieces of the zero tiling. -/
noncomputable def xcen : Pc (tmpl S n) → P
  | .base => qp ((W S : ℚ) / 2, -1)
  | .wl => qp (-1, 1)
  | .wr => qp ((W S : ℚ) + 1, 1)
  | .cell k => qp (((cg S n 0 0 false (k 0) (k 1)).xL + (cg S n 0 0 false (k 0) (k 1)).xR) / 2,
      ((cg S n 0 0 false (k 0) (k 1)).yB + (cg S n 0 0 false (k 0) (k 1)).yT) / 2)
  | .ancL i => qp (aL S n i / 10, Yq S n (lam0 S n) (3 * i + 3) 0)
  | .ancR i => qp ((W S : ℚ) - aR S n i / 10, Yq S n (lam0 S n) (3 * i + 3) (W S - 1))
  | .top j => qp (Xq S n (H n - 1) (triSeam S j), (H n : ℚ) - 1 / 10)

/-- The radius of the inner balls is `2 r` with `r = α / 100`. -/
def rq (S : Sys) : ℚ := alpha S / 100

theorem rq_pos : 0 < rq S := by unfold rq; have := alpha_pos (S := S); positivity

/-- **Every piece of the zero tiling contains the ball of radius `2r` at its center.** -/
theorem ball_tmpl (hW : WF S n) (k : Pc (tmpl S n)) :
    closedBall (xcen k) ((2 * rq S : ℚ) : ℝ) ⊆ (tmplV hW k).set := by
  have hα := alpha_pos (S := S)
  have hα1 := alpha_le (S := S)
  have hρ0 : (0 : ℚ) ≤ 2 * rq S := by unfold rq; positivity
  have hρ : 2 * rq S ≤ 1 / 20 := by unfold rq; linarith
  have hρ' : ((2 * rq S : ℚ) : ℝ) ≤ 1 / 20 := by
    have := (Rat.cast_le (K := ℝ)).2 hρ; push_cast at this ⊢; linarith
  have hρ0' : (0 : ℝ) ≤ ((2 * rq S : ℚ) : ℝ) := by exact_mod_cast hρ0
  set ρ : ℝ := ((2 * rq S : ℚ) : ℝ) with hρdef
  have hWr : (1 : ℝ) ≤ (W S : ℝ) := by exact_mod_cast (show 1 ≤ W S by unfold W; omega)
  have hHr : (4 : ℝ) ≤ (H n : ℝ) := by exact_mod_cast (show 4 ≤ H n by unfold H; omega)
  cases k with
  | base =>
    show closedBall _ ρ ⊆ (Pc'.base _ _ W_pos Tb_pos).set
    rw [← Pc'.hSet_base]
    intro y hy
    obtain ⟨h0, h1⟩ := box_of_ball hy
    simp only [xcen, qp0, qp1] at h0 h1
    rw [abs_le] at h0 h1
    have hT : (0 : ℝ) < ((Tb S n : ℚ) : ℝ) := by exact_mod_cast Tb_pos
    push_cast at h0 h1
    rw [mem_base]
    push_cast
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  | wl =>
    show closedBall _ ρ ⊆ (Pc'.wl _ (H_gt n)).set
    rw [← Pc'.hSet_wl]
    intro y hy
    obtain ⟨h0, h1⟩ := box_of_ball hy
    simp only [xcen, qp0, qp1] at h0 h1
    rw [abs_le] at h0 h1
    push_cast at h0 h1
    rw [mem_wallL]
    push_cast
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  | wr =>
    show closedBall _ ρ ⊆ (Pc'.wr _ _ (H_gt n)).set
    rw [← Pc'.hSet_wr]
    intro y hy
    obtain ⟨h0, h1⟩ := box_of_ball hy
    simp only [xcen, qp0, qp1] at h0 h1
    rw [abs_le] at h0 h1
    push_cast at h0 h1
    rw [mem_wallR]
    push_cast
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  | cell k =>
    exact cg0_ball hW (cg_good hW sm_zero (cellW k) (cellH k) (fun h => by cases h)) hρ0 hρ
  | ancL i =>
    show closedBall _ ρ ⊆ (Pc'.ancL _ _ (aL_pos hW i.2)).set
    rw [← Pc'.hSet_ancL]
    have hi : (i : ℕ) < n := i.2
    obtain ⟨a1, a2⟩ := aL_mem hW hi
    have a1' : ((alpha S : ℚ) : ℝ) / 2 ≤ ((aL S n i : ℚ) : ℝ) := by exact_mod_cast a1
    have a2' : ((aL S n i : ℚ) : ℝ) ≤ 3 * ((alpha S : ℚ) : ℝ) / 4 := by exact_mod_cast a2.le
    have hα' : (0 : ℝ) < ((alpha S : ℚ) : ℝ) := by exact_mod_cast hα
    have hα1' : ((alpha S : ℚ) : ℝ) ≤ 1 / 1000 := by
      have := (Rat.cast_le (K := ℝ)).2 hα1; push_cast at this ⊢; linarith
    have hρa : ρ = ((alpha S : ℚ) : ℝ) / 50 := by rw [hρdef]; unfold rq; push_cast; ring
    intro y hy
    obtain ⟨h0, h1⟩ := box_of_ball hy
    simp only [xcen, qp0, qp1] at h0 h1
    rw [abs_le] at h0 h1
    push_cast at h0 h1
    set a : ℝ := ((aL S n i : ℚ) : ℝ)
    set Y : ℝ := ((Yq S n (lam0 S n) (3 * i + 3) 0 : ℚ) : ℝ)
    have m1 : a * (Y - ρ) ≤ a * y 1 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have m2 : a * y 1 ≤ a * (Y + ρ) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have m3 : a * ρ ≤ ρ := by nlinarith
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp only [dot_two, cons_val_zero, cons_val_one] <;>
      nlinarith
  | ancR i =>
    show closedBall _ ρ ⊆ (Pc'.ancR _ _ _ (aR_pos hW i.2)).set
    rw [← Pc'.hSet_ancR]
    have hi : (i : ℕ) < n := i.2
    obtain ⟨a1, a2⟩ := aR_mem hW hi
    have a1' : 3 * ((alpha S : ℚ) : ℝ) / 4 ≤ ((aR S n i : ℚ) : ℝ) := by exact_mod_cast a1
    have a2' : ((aR S n i : ℚ) : ℝ) ≤ ((alpha S : ℚ) : ℝ) := by exact_mod_cast a2.le
    have hα' : (0 : ℝ) < ((alpha S : ℚ) : ℝ) := by exact_mod_cast hα
    have hα1' : ((alpha S : ℚ) : ℝ) ≤ 1 / 1000 := by
      have := (Rat.cast_le (K := ℝ)).2 hα1; push_cast at this ⊢; linarith
    have hρa : ρ = ((alpha S : ℚ) : ℝ) / 50 := by rw [hρdef]; unfold rq; push_cast; ring
    intro y hy
    obtain ⟨h0, h1⟩ := box_of_ball hy
    simp only [xcen, qp0, qp1] at h0 h1
    rw [abs_le] at h0 h1
    push_cast at h0 h1
    set a : ℝ := ((aR S n i : ℚ) : ℝ)
    set Y : ℝ := ((Yq S n (lam0 S n) (3 * i + 3) (W S - 1) : ℚ) : ℝ)
    have m1 : a * (Y - ρ) ≤ a * y 1 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have m2 : a * y 1 ≤ a * (Y + ρ) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have m3 : a * ρ ≤ ρ := by nlinarith
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp only [dot_two, cons_val_zero, cons_val_one] <;>
      (try push_cast) <;> nlinarith
  | top j =>
    have hj : (j : ℕ) < nT S := j.2
    have g1 := gOf_gt (S := S) j
    have g2 := gOf_lt hj
    show closedBall _ ρ ⊆ (Pc'.top _ _ _ _ _ (div_pos (by norm_num) (gOf_pos _)) (by norm_num)
      (fun _ h => by cases h)).set
    rw [← Pc'.hSet_top _ _ (gOf S j) _ (by field_simp; ring)]
    have g1' : (1 : ℝ) < ((gOf S j : ℚ) : ℝ) := by exact_mod_cast g1
    have g2' : ((gOf S j : ℚ) : ℝ) < 6 / 5 := by
      have := (Rat.cast_lt (K := ℝ)).2 g2; push_cast at this ⊢; linarith
    intro y hy
    obtain ⟨h0, h1⟩ := box_of_ball hy
    simp only [xcen, qp0, qp1] at h0 h1
    rw [abs_le] at h0 h1
    push_cast at h0 h1
    set g : ℝ := ((gOf S j : ℚ) : ℝ)
    set X : ℝ := ((Xq S n (H n - 1) (triSeam S j) : ℚ) : ℝ)
    have m1 : g * (X - ρ) ≤ g * y 0 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have m2 : g * y 0 ≤ g * (X + ρ) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hρs : ρ ≤ 1 / 1000 := by
      have : 2 * rq S ≤ 1 / 1000 := by unfold rq; linarith
      have := (Rat.cast_le (K := ℝ)).2 this; push_cast at this ⊢; rw [hρdef]; push_cast; linarith
    have m3 : g * ρ ≤ 2 * ρ := by nlinarith
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp only [dot_two, cons_val_zero, cons_val_one] <;>
      (try push_cast) <;> nlinarith

/-- **The pieces of the zero tiling lie in the ball of radius `R₁`.** -/
theorem tmpl_sub_ball (hW : WF S n) (k : Pc (tmpl S n)) :
    (tmplV hW k).set ⊆ closedBall 0 (R₁ S n : ℝ) := by
  refine (tmplV hW k).set_subset (convex_closedBall _ _) fun a ha => ?_
  obtain ⟨⟨-, h1⟩, ⟨-, h2⟩⟩ := vc_tmpl hW k a ha
  rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
  intro c
  fin_cases c
  · show ‖qp a.1 0‖ ≤ _
    rw [qp0, Real.norm_eq_abs]; exact_mod_cast h1
  · show ‖qp a.1 1‖ ≤ _
    rw [qp1, Real.norm_eq_abs]; exact_mod_cast h2

end Lay

end Hull.Cham
