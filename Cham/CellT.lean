import Cham.Cells

/-!
# The template cells as vertex lists

The cell `(s, r)` of the zero tiling `tmpl S n` cuts out the same set as the vertex list
`cg S n 0 0 false s r`: each row of one is a positive multiple of a row of the other.
-/

namespace Hull.Cham

open Matrix

theorem Sim.symm {q q' : P × ℝ} (h : Sim q q') : Sim q' q := by
  obtain ⟨μ, hμ, h1, h2⟩ := h
  refine ⟨μ⁻¹, inv_pos.2 hμ, ?_, ?_⟩
  · rw [h1, smul_smul, inv_mul_cancel₀ hμ.ne', one_smul]
  · rw [h2, ← mul_assoc, inv_mul_cancel₀ hμ.ne', one_mul]

theorem hSet_eq_of_sim {A B : RRep} (h1 : ∀ q ∈ A, ∃ q' ∈ B, Sim q q')
    (h2 : ∀ q ∈ B, ∃ q' ∈ A, Sim q q') : HSet A = HSet B := by
  ext y
  simp only [HSet, Set.mem_setOf_eq]
  constructor
  · intro hy q hq
    obtain ⟨q', hq', hs⟩ := h2 q hq
    exact (hs.iff y).2 (hy q' hq')
  · intro hy q hq
    obtain ⟨q', hq', hs⟩ := h1 q hq
    exact (hs.iff y).2 (hy q' hq')

/-- A segment row is a positive multiple of a given row. -/
theorem sim_seg (a b : ℚ × ℚ) (n0 n1 c μ : ℝ) (hμ : 0 < μ) (h0 : (b.2 : ℝ) - a.2 = μ * n0)
    (h1 : (a.1 : ℝ) - b.1 = μ * n1) (hc : n0 * a.1 + n1 * a.2 = c) :
    Sim (segRow (qp a) (qp b)) (![n0, n1], c) := by
  refine ⟨μ, hμ, ?_, ?_⟩
  · ext i; fin_cases i
    · simp [segRow, qp, h0]
    · simp [segRow, qp]; linarith
  · simp only [segRow, qp, dot_two]
    simp
    rw [← hc]; linear_combination (a.1 : ℝ) * h0 + (a.2 : ℝ) * h1

namespace CellG

variable {g : CellG}

theorem mem_natRows (hr : g.roof = none) {q : P × ℝ} (hq : q ∈ g.natRows) :
    q = (![0, -1], -(g.yB : ℝ)) ∨ q = (![1, 0], (g.xR : ℝ)) ∨ q = (![0, 1], (g.yT : ℝ)) ∨
    q = (![-1, 0], -(g.xL : ℝ)) ∨
    (∃ c, g.sw = some c ∧ q = segRow (qp (g.xL, c.2)) (qp (c.1, g.yB))) ∨
    (∃ c, g.se = some c ∧ q = segRow (qp (c.1, g.yB)) (qp (g.xR, c.2))) ∨
    (∃ c, g.ne = some c ∧ q = segRow (qp (g.xR, c.1)) (qp (c.2, g.yT))) ∨
    (∃ c, g.nw = some c ∧ q = segRow (qp (c.1, g.yT)) (qp (g.xL, c.2))) := by
  simp only [natRows, hr, List.mem_append, List.mem_cons, Option.mem_toList,
    Option.map_eq_some_iff] at hq
  aesop

theorem mem_left : (![-1, 0], -(g.xL : ℝ)) ∈ g.natRows := by simp [natRows]
theorem mem_right : (![1, 0], (g.xR : ℝ)) ∈ g.natRows := by simp [natRows]
theorem mem_bot : (![0, -1], -(g.yB : ℝ)) ∈ g.natRows := by simp [natRows]
theorem mem_top (hr : g.roof = none) : (![0, 1], (g.yT : ℝ)) ∈ g.natRows := by simp [natRows, hr]
theorem mem_sw {c : ℚ × ℚ} (h : g.sw = some c) :
    segRow (qp (g.xL, c.2)) (qp (c.1, g.yB)) ∈ g.natRows := by simp [natRows, h]
theorem mem_se {c : ℚ × ℚ} (h : g.se = some c) :
    segRow (qp (c.1, g.yB)) (qp (g.xR, c.2)) ∈ g.natRows := by simp [natRows, h]
theorem mem_ne (hr : g.roof = none) {c : ℚ × ℚ} (h : g.ne = some c) :
    segRow (qp (g.xR, c.1)) (qp (c.2, g.yT)) ∈ g.natRows := by simp [natRows, h, hr]
theorem mem_nw (hr : g.roof = none) {c : ℚ × ℚ} (h : g.nw = some c) :
    segRow (qp (c.1, g.yT)) (qp (g.xL, c.2)) ∈ g.natRows := by simp [natRows, h, hr]

end CellG

namespace Lay

open Sig

variable {S : Sys} {n : ℕ}

theorem lamt_zero : lamt S n 0 = lam0 S n := by
  funext r s; unfold lamt lamT lam0; rcases step S r s with _ | st <;> simp

theorem Yt_zero' (r s : ℕ) : Yt S n 0 r s = Yq S n (lam0 S n) r s := by
  unfold Yt; rw [lamt_zero]

theorem del_zero (r s : ℕ) : del S 0 r s = 0 := by unfold del; split_ifs <;> rfl

theorem ancOf_eq {a : ℕ} (ha : a < n) : ancOf n (3 * a + 3) = some a := by
  unfold ancOf; rw [if_pos (by omega)]; congr 1; omega

theorem triOf_eq {j : ℕ} (hj : j < nT S) : triOf S (triSeam S j) = some j := by
  unfold triOf triSeam triBlock
  split_ifs <;> (congr 1; omega)

theorem triSeam_ne_W {j : ℕ} : triSeam S j ≠ W S := by
  unfold triSeam W; split_ifs <;> omega

theorem triSeam_pos {j : ℕ} : 1 ≤ triSeam S j := by
  unfold triSeam; split_ifs <;> omega

variable {s r : ℕ}

theorem cg0_xL : (cg S n 0 0 false s r).xL = Xq S n r s := by
  show (if paired n r ∧ s = 0 then (0 : ℚ) else Xq S n r s) = _
  split_ifs with h
  · rw [h.2, Xq_zero]
  · rfl

theorem cg0_xR : (cg S n 0 0 false s r).xR = Xq S n r (s + 1) := by
  show (if paired n r ∧ s + 1 = W S then (W S : ℚ) - 0 else Xq S n r (s + 1)) = _
  split_ifs with h
  · rw [h.2, Xq_W]; ring
  · rfl

theorem cg0_yB : (cg S n 0 0 false s r).yB = Yq S n (lam0 S n) r s := by
  show (if r = 0 then -fl S 0 s else Yt S n 0 r s) = _
  split_ifs with h
  · rw [h, Yq_zero]; unfold fl; ring
  · exact Yt_zero' r s

theorem cg0_yT : (cg S n 0 0 false s r).yT = Yq S n (lam0 S n) (r + 1) s := by
  show (if r + 1 = H n then (H n : ℚ) - 0 else Yt S n 0 (r + 1) s) = _
  split_ifs with h
  · rw [h, Yq_H]; ring
  · exact Yt_zero' (r + 1) s

theorem cg0_roof : (cg S n 0 0 false s r).roof = none := by
  simp [cg]

/-! ### The cuts of the template as segment rows -/

theorem sim_BL (h1 : 1 ≤ r) (hr : r < H n) (h2 : 1 ≤ s) (hs : s < W S) :
    Sim (segRow (qp (Xq S n r s, Yq S n (lam0 S n) r (s - 1)))
      (qp (Xq S n (r - 1) s, Yq S n (lam0 S n) r s))) ((tmpl S n).BL s r) := by
  have e' : ((Yq S n (lam0 S n) r (s - 1) : ℚ) : ℝ) - Yq S n (lam0 S n) r s =
      lam0 S n r s * par S n (rkL S r s) := by exact_mod_cast Yq_step (lam0 S n) h1 hr h2 hs
  have f' : ((Xq S n (r - 1) s : ℚ) : ℝ) - Xq S n r s = par S n (rkL S r s) := by
    exact_mod_cast Xq_step h1 hr h2 hs
  refine sim_seg _ _ _ _ _ (par S n (rkL S r s)) (by exact_mod_cast par_pos _) ?_ ?_ ?_
  · dsimp only; simp only [tmpl]; linear_combination -e'
  · dsimp only; linear_combination -f'
  · simp only [tmpl]; ring

theorem sim_TR (h1 : r + 1 < H n) (h2 : s + 1 < W S) :
    Sim (segRow (qp (Xq S n r (s + 1), Yq S n (lam0 S n) (r + 1) (s + 1)))
      (qp (Xq S n (r + 1) (s + 1), Yq S n (lam0 S n) (r + 1) s))) ((tmpl S n).TR s r) := by
  have e := Yq_step (S := S) (n := n) (lam0 S n) (r := r + 1) (s := s + 1) (by omega) h1 (by omega) h2
  have f := Xq_step (S := S) (n := n) (r := r + 1) (s := s + 1) (by omega) h1 (by omega) h2
  simp only [Nat.add_sub_cancel] at e f
  have e' : ((Yq S n (lam0 S n) (r + 1) s : ℚ) : ℝ) - Yq S n (lam0 S n) (r + 1) (s + 1) =
      lam0 S n (r + 1) (s + 1) * par S n (rkL S (r + 1) (s + 1)) := by exact_mod_cast e
  have f' : ((Xq S n r (s + 1) : ℚ) : ℝ) - Xq S n (r + 1) (s + 1) =
      par S n (rkL S (r + 1) (s + 1)) := by exact_mod_cast f
  refine sim_seg _ _ _ _ _ (par S n (rkL S (r + 1) (s + 1))) (by exact_mod_cast par_pos _) ?_ ?_ ?_
  · dsimp only; simp only [tmpl]; linear_combination e'
  · dsimp only; linear_combination f'
  · simp only [tmpl]; linear_combination (lam0 S n (r + 1) (s + 1) : ℝ) * f' - e'

theorem sim_Llo (i : Fin n) (x0 y : ℚ) (hx : x0 = 0) (hy : y = Yq S n (lam0 S n) (3 * i + 3) 0) :
    Sim (segRow (qp (Lay.aL S n i / 5, y)) (qp (x0, y - 1 / 5))) ((tmpl S n).cutLlo i) := by
  subst hx hy
  refine sim_seg _ _ _ _ _ (1 / 5) (by norm_num) ?_ ?_ ?_ <;> simp only [tmpl] <;> push_cast <;> ring

theorem sim_Lup (i : Fin n) (x0 y : ℚ) (hx : x0 = 0) (hy : y = Yq S n (lam0 S n) (3 * i + 3) 0) :
    Sim (segRow (qp (x0, y + 1 / 5)) (qp (Lay.aL S n i / 5, y))) ((tmpl S n).cutLup i) := by
  subst hx hy
  refine sim_seg _ _ _ _ _ (1 / 5) (by norm_num) ?_ ?_ ?_ <;> simp only [tmpl] <;> push_cast <;> ring

theorem sim_Rlo (i : Fin n) (x1 y : ℚ) (hx : x1 = W S)
    (hy : y = Yq S n (lam0 S n) (3 * i + 3) (W S - 1)) :
    Sim (segRow (qp (x1, y - 1 / 5)) (qp (W S - Lay.aR S n i / 5, y))) ((tmpl S n).cutRlo i) := by
  subst hx hy
  refine sim_seg _ _ _ _ _ (1 / 5) (by norm_num) ?_ ?_ ?_ <;> simp only [tmpl] <;> push_cast <;> ring

theorem sim_Rup (i : Fin n) (x1 y : ℚ) (hx : x1 = W S)
    (hy : y = Yq S n (lam0 S n) (3 * i + 3) (W S - 1)) :
    Sim (segRow (qp (W S - Lay.aR S n i / 5, y)) (qp (x1, y + 1 / 5))) ((tmpl S n).cutRup i) := by
  subst hx hy
  refine sim_seg _ _ _ _ _ (1 / 5) (by norm_num) ?_ ?_ ?_ <;> simp only [tmpl] <;> push_cast <;> ring

theorem sim_Tl (j : Fin (nT S)) (x : ℚ) (hx : x = Xq S n (H n - 1) (triSeam S j)) :
    Sim (segRow (qp (x, H n - 1 / 5)) (qp (x - 1 / 5 / gOf S j, H n)))
      ((tmpl (n := n) S).cutTl j) := by
  subst hx
  have hg : (0 : ℝ) < gOf S j := by have := gOf_gt (S := S) j; exact_mod_cast (by linarith)
  refine sim_seg _ _ _ _ _ (1 / (5 * gOf S j)) (by positivity) ?_ ?_ ?_ <;> simp only [tmpl] <;>
    push_cast <;> field_simp <;> ring

theorem sim_Tr (j : Fin (nT S)) (x : ℚ) (hx : x = Xq S n (H n - 1) (triSeam S j)) :
    Sim (segRow (qp (x + 1 / 5 / gOf S j, H n)) (qp (x, H n - 1 / 5)))
      ((tmpl (n := n) S).cutTr j) := by
  subst hx
  have hg : (0 : ℝ) < gOf S j := by have := gOf_gt (S := S) j; exact_mod_cast (by linarith)
  refine sim_seg _ _ _ _ _ (1 / (5 * gOf S j)) (by positivity) ?_ ?_ ?_ <;> simp only [tmpl] <;>
    push_cast <;> field_simp <;> ring

theorem cg0_sw_BL (h1 : 1 ≤ r) (h2 : 1 ≤ s) :
    (cg S n 0 0 false s r).sw = some (Xq S n (r - 1) s, Yq S n (lam0 S n) r (s - 1)) := by
  simp [cg, h1, h2, del_zero, Yt_zero']

theorem cg0_ne_TR (h1 : r + 1 < H n) (h2 : s + 1 < W S) :
    (cg S n 0 0 false s r).ne = some (Yq S n (lam0 S n) (r + 1) (s + 1), Xq S n (r + 1) (s + 1)) := by
  simp [cg, h1, h2, del_zero, Yt_zero']

set_option maxHeartbeats 2000000 in
/-- **The template cell is the vertex-list cell at zero scale.** -/
theorem tmpl_cell (hW : WF S n) (hs : s < W S) (hr : r < H n) :
    HSet ((tmpl S n).cell s r) = HSet (cg S n 0 0 false s r).natRows := by
  have hxL := cg0_xL (S := S) (n := n) (s := s) (r := r)
  have hxR := cg0_xR (S := S) (n := n) (s := s) (r := r)
  have hyB := cg0_yB (S := S) (n := n) (s := s) (r := r)
  have hyT := cg0_yT (S := S) (n := n) (s := s) (r := r)
  have hroof := cg0_roof (S := S) (n := n) (s := s) (r := r)
  have hW2 : 2 ≤ W S := by have := W_ge hW; omega
  apply hSet_eq_of_sim
  · intro q hq
    simp only [Tmpl.cell, Tmpl.full, Tmpl.extra, List.mem_append, List.mem_cons, List.mem_flatMap,
      List.mem_finRange, true_and, List.mem_ite_nil_right, List.not_mem_nil, or_false] at hq
    rcases hq with ((rfl | rfl | rfl | rfl) | ⟨⟨h1, h2⟩, rfl⟩ | ⟨⟨h1, h2⟩, rfl⟩) |
      ⟨i, ⟨⟨h0, ha⟩, rfl⟩ | ⟨⟨h0, ha⟩, rfl⟩ | ⟨⟨h0, ha⟩, rfl⟩ | ⟨⟨h0, ha⟩, rfl⟩⟩ |
      ⟨j, ⟨⟨h0, hj⟩, rfl⟩ | ⟨⟨h0, hj⟩, rfl⟩⟩
    · exact ⟨_, CellG.mem_left, by rw [hxL]; exact Sim.refl _⟩
    · exact ⟨_, CellG.mem_right, by rw [hxR]; exact Sim.refl _⟩
    · exact ⟨_, CellG.mem_bot, by rw [hyB]; exact Sim.refl _⟩
    · exact ⟨_, CellG.mem_top hroof, by rw [hyT]; exact Sim.refl _⟩
    · refine ⟨_, CellG.mem_sw (cg0_sw_BL h1 h2), ?_⟩
      rw [hxL, hyB]; exact (sim_BL h1 hr h2 hs).symm
    · refine ⟨_, CellG.mem_ne hroof (cg0_ne_TR h1 h2), ?_⟩
      rw [hxR, hyT]; exact (sim_TR h1 h2).symm
    · -- the lower half of a left anchor: the upper left corner of the row below
      change 3 * (i : ℕ) + 3 = r + 1 at ha
      have hi : (i : ℕ) < n := i.2
      subst h0
      have hnw : (cg S n 0 0 false 0 r).nw =
          some (Lay.aL S n i / 5, Yq S n (lam0 S n) (r + 1) 0 - 1 / 5) := by
        simp [cg, ← ha, ancOf_eq hi, Yt_zero']
      refine ⟨_, CellG.mem_nw hroof hnw, ?_⟩
      rw [hxL, hyT]
      exact (sim_Llo (n := n) i _ _ (Xq_zero r) (by rw [ha])).symm
    · change 3 * (i : ℕ) + 3 = r at ha
      have hi : (i : ℕ) < n := i.2
      subst h0
      have hsw : (cg S n 0 0 false 0 r).sw =
          some (Lay.aL S n i / 5, Yq S n (lam0 S n) r 0 + 1 / 5) := by
        simp [cg, ← ha, ancOf_eq hi, Yt_zero']
      refine ⟨_, CellG.mem_sw hsw, ?_⟩
      rw [hxL, hyB]
      exact (sim_Lup (n := n) i _ _ (Xq_zero r) (by rw [ha])).symm
    · change 3 * (i : ℕ) + 3 = r + 1 at ha
      change s + 1 = W S at h0
      have hi : (i : ℕ) < n := i.2
      have hs' : s = W S - 1 := by omega
      have hne : (cg S n 0 0 false s r).ne =
          some (Yq S n (lam0 S n) (r + 1) (W S - 1) - 1 / 5, W S - Lay.aR S n i / 5) := by
        have : ¬(r + 1 < H n ∧ s + 1 < W S) := by omega
        simp [cg, h0, ← ha, ancOf_eq hi, Yt_zero']
      refine ⟨_, CellG.mem_ne hroof hne, ?_⟩
      rw [hxR, hyT, hs', Nat.sub_add_cancel (by omega : 1 ≤ W S)]
      exact (sim_Rlo (n := n) i _ _ (Xq_W r) (by rw [ha])).symm
    · change 3 * (i : ℕ) + 3 = r at ha
      change s + 1 = W S at h0
      have hi : (i : ℕ) < n := i.2
      have hs' : s = W S - 1 := by omega
      have hse : (cg S n 0 0 false s r).se =
          some (W S - Lay.aR S n i / 5, Yq S n (lam0 S n) r (W S - 1) + 1 / 5) := by
        simp [cg, h0, ← ha, ancOf_eq hi, Yt_zero']
      refine ⟨_, CellG.mem_se hse, ?_⟩
      rw [hxR, hyB, hs', Nat.sub_add_cancel (by omega : 1 ≤ W S)]
      exact (sim_Rup (n := n) i _ _ (Xq_W r) (by rw [ha])).symm
    · change triSeam S j = s + 1 at hj
      change r + 1 = H n at h0
      have hne : (cg S n 0 0 false s r).ne =
          some ((H n : ℚ) - 1 / 5, Xq S n (H n - 1) (s + 1) - 1 / 5 / gOf S j) := by
        have h2 : triSeam S j ≠ W S := triSeam_ne_W
        have hjn : (j : ℕ) < nT S := j.2
        simp [cg, h2, h0, ← hj, triOf_eq hjn]
      refine ⟨_, CellG.mem_ne hroof hne, ?_⟩
      rw [hxR, hyT]
      have hr' : r = H n - 1 := by omega
      have e : (Yq S n (lam0 S n) (r + 1) s : ℚ) = H n := by rw [h0, Yq_H]
      rw [e, hr']
      exact (sim_Tl (n := n) j _ (by rw [hj])).symm
    · change triSeam S j = s at hj
      change r + 1 = H n at h0
      have hnw : (cg S n 0 0 false s r).nw =
          some (Xq S n (H n - 1) s + 1 / 5 / gOf S j, (H n : ℚ) - 1 / 5) := by
        have h1 : triSeam S j ≠ 0 := by have := triSeam_pos (S := S) (j := j); omega
        have hjn : (j : ℕ) < nT S := j.2
        simp [cg, h1, h0, ← hj, triOf_eq hjn]
      refine ⟨_, CellG.mem_nw hroof hnw, ?_⟩
      rw [hxL, hyT]
      have hr' : r = H n - 1 := by omega
      have e : (Yq S n (lam0 S n) (r + 1) s : ℚ) = H n := by rw [h0, Yq_H]
      rw [e, hr']
      exact (sim_Tr (n := n) j _ (by rw [hj])).symm
  · intro q hq
    have memA : ∀ i : Fin n, ∀ q',
        q' ∈ ((if s = 0 ∧ (tmpl S n).ar i = r + 1 then [(tmpl S n).cutLlo i] else []) ++
          ((if s = 0 ∧ (tmpl S n).ar i = r then [(tmpl S n).cutLup i] else []) ++
          ((if s + 1 = (tmpl S n).W ∧ (tmpl S n).ar i = r + 1 then [(tmpl S n).cutRlo i] else []) ++
          (if s + 1 = (tmpl S n).W ∧ (tmpl S n).ar i = r then [(tmpl S n).cutRup i] else [])))) →
        q' ∈ (tmpl S n).cell s r := fun i q' h =>
      List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨i, List.mem_finRange _, h⟩))
    have memT : ∀ j : Fin (nT S), ∀ q',
        q' ∈ ((if r + 1 = (tmpl S n).H ∧ (tmpl S n).tc j = s + 1 then [(tmpl S n).cutTl j] else []) ++
          (if r + 1 = (tmpl S n).H ∧ (tmpl S n).tc j = s then [(tmpl S n).cutTr j] else [])) →
        q' ∈ (tmpl S n).cell s r := fun j q' h =>
      List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨j, List.mem_finRange _, h⟩))
    rcases CellG.mem_natRows hroof hq with rfl | rfl | rfl | rfl | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ |
      ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
    · exact ⟨(![0, -1], -(tmpl S n).Y r s), by simp [Tmpl.cell, Tmpl.full], by
        rw [hyB]; exact Sim.refl _⟩
    · exact ⟨(![1, 0], (tmpl S n).X r (s + 1)), by simp [Tmpl.cell, Tmpl.full], by
        rw [hxR]; exact Sim.refl _⟩
    · exact ⟨(![0, 1], (tmpl S n).Y (r + 1) s), by simp [Tmpl.cell, Tmpl.full], by
        rw [hyT]; exact Sim.refl _⟩
    · exact ⟨(![-1, 0], -(tmpl S n).X r s), by simp [Tmpl.cell, Tmpl.full], by
        rw [hxL]; exact Sim.refl _⟩
    · rcases cg_sw (S := S) (n := n) (τ := 0) (hc := 0) (out := false) (s := s) (r := r) with
        h | ⟨h1, h2, -⟩ | ⟨a, h0, ha, h⟩
      · rw [h] at hc; cases hc
      · rw [cg0_sw_BL h1 h2] at hc; cases hc
        exact ⟨(tmpl S n).BL s r, by simp [Tmpl.cell, Tmpl.full, h1, h2], by
          rw [hxL, hyB]; exact sim_BL h1 hr h2 hs⟩
      · rw [h] at hc; cases hc
        obtain ⟨hr3, ha'⟩ := ancOf_spec ha
        subst h0
        refine ⟨(tmpl S n).cutLup ⟨a, ha'⟩, memA ⟨a, ha'⟩ _ (by simp [tmpl, hr3]), ?_⟩
        rw [hxL, hyB]
        simp only [Yt_zero', zero_div, sub_zero]
        exact sim_Lup (n := n) ⟨a, ha'⟩ _ _ (Xq_zero r) (by rw [hr3])
    · rcases cg_se (S := S) (n := n) (τ := 0) (hc := 0) (out := false) (s := s) (r := r) with
        h | ⟨a, h1, ha, h⟩
      · rw [h] at hc; cases hc
      · rw [h] at hc; cases hc
        obtain ⟨hr3, ha'⟩ := ancOf_spec ha
        have hs' : s = W S - 1 := by omega
        refine ⟨(tmpl S n).cutRup ⟨a, ha'⟩, memA ⟨a, ha'⟩ _ (by simp [tmpl, hr3, h1]), ?_⟩
        rw [hxR, hyB]
        simp only [Yt_zero', zero_div, sub_zero]
        rw [hs']
        exact sim_Rup (n := n) ⟨a, ha'⟩ _ _ (by rw [Nat.sub_add_cancel (by omega), Xq_W])
          (by rw [hr3])
    · rcases cg_ne (S := S) (n := n) (τ := 0) (hc := 0) (out := false) (s := s) (r := r) with
        h | ⟨h1, h2, -⟩ | ⟨a, h1, ha, h⟩ | ⟨j, h1, hj, h⟩
      · rw [h] at hc; cases hc
      · rw [cg0_ne_TR h1 h2] at hc; cases hc
        exact ⟨(tmpl S n).TR s r, by simp [Tmpl.cell, Tmpl.full, tmpl, h1, h2], by
          rw [hxR, hyT]; exact sim_TR h1 h2⟩
      · rw [h] at hc; cases hc
        obtain ⟨hr3, ha'⟩ := ancOf_spec ha
        have hs' : s = W S - 1 := by omega
        refine ⟨(tmpl S n).cutRlo ⟨a, ha'⟩, memA ⟨a, ha'⟩ _ (by simp [tmpl, hr3, h1]), ?_⟩
        rw [hxR, hyT]
        simp only [Yt_zero', zero_div, add_zero]
        rw [hs']
        exact sim_Rlo (n := n) ⟨a, ha'⟩ _ _ (by rw [Nat.sub_add_cancel (by omega), Xq_W])
          (by rw [hr3])
      · rw [h] at hc; cases hc
        obtain ⟨hj1, hj2⟩ := triOf_spec hj
        refine ⟨(tmpl (n := n) S).cutTl ⟨j, hj1⟩, memT ⟨j, hj1⟩ _ (by simp [tmpl, hj2, h1]), ?_⟩
        rw [hxR, hyT]
        have hr' : r = H n - 1 := by omega
        have e : (Yq S n (lam0 S n) (r + 1) s : ℚ) = H n := by rw [h1, Yq_H]
        rw [e, hr']
        simp only [sub_zero]
        exact sim_Tl (n := n) ⟨j, hj1⟩ _ (by rw [hj2])
    · rcases cg_nw (S := S) (n := n) (τ := 0) (hc := 0) (out := false) (s := s) (r := r) with
        h | ⟨a, h0, ha, h⟩ | ⟨j, h0, h1, hj, h⟩
      · rw [h] at hc; cases hc
      · rw [h] at hc; cases hc
        obtain ⟨hr3, ha'⟩ := ancOf_spec ha
        subst h0
        refine ⟨(tmpl S n).cutLlo ⟨a, ha'⟩, memA ⟨a, ha'⟩ _ (by simp [tmpl, hr3]), ?_⟩
        rw [hxL, hyT]
        simp only [Yt_zero', zero_div, add_zero]
        exact sim_Llo (n := n) ⟨a, ha'⟩ _ _ (Xq_zero r) (by rw [hr3])
      · rw [h] at hc; cases hc
        obtain ⟨hj1, hj2⟩ := triOf_spec hj
        refine ⟨(tmpl (n := n) S).cutTr ⟨j, hj1⟩, memT ⟨j, hj1⟩ _ (by simp [tmpl, hj2, h1]), ?_⟩
        rw [hxL, hyT]
        have hr' : r = H n - 1 := by omega
        have e : (Yq S n (lam0 S n) (r + 1) s : ℚ) = H n := by rw [h1, Yq_H]
        rw [e, hr']
        simp only [sub_zero]
        exact sim_Tr (n := n) ⟨j, hj1⟩ _ (by rw [hj2])

end Lay

end Hull.Cham
