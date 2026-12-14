import Cham.ContactsA

/-!
# The contacts of the top pieces
-/

namespace Hull.Cham.Lay

open Sig Set Matrix

variable {S : Sys} {n : ℕ}

theorem triSeam_mod (j : ℕ) : triSeam S j % 12 = 4 ∨ triSeam S j % 12 = 8 := by
  unfold triSeam; split_ifs <;> omega

theorem top_plain {s : ℕ} (h : s % 12 ≠ 0 ∧ s % 12 ≠ 6) : top S s = .plain := by
  by_contra hc
  rcases top_spec hc with h' | h' <;> omega

theorem cg_roof_plain {τ hc : ℚ} {out : Bool} {s r : ℕ} (h : top S s = .plain) :
    (cg S n τ hc out s r).roof = none := by
  show (if out = true ∧ r + 1 = H n ∧ top S s ≠ .plain then _ else none) = none
  rw [if_neg (fun h' => h'.2.2 h)]

theorem ne_top {τ hc : ℚ} {out : Bool} {s j : ℕ} (hj : j < nT S) (hs : s + 1 = triSeam S j) :
    (cg S n τ hc out s (H n - 1)).ne =
      some ((H n : ℚ) - 1 / 5, Xq S n (H n - 1) (triSeam S j) - (1 / 5 - hc) / gOf S j) := by
  have h1 : H n - 1 + 1 = H n := by have := H_pos (n := n); omega
  simp only [cg, h1, lt_irrefl, false_and, ↓reduceIte, hs, triOf_eq hj, Option.map_some]
  rw [if_neg triSeam_ne_W]

theorem nw_top {τ hc : ℚ} {out : Bool} {j : ℕ} (hj : j < nT S) :
    (cg S n τ hc out (triSeam S j) (H n - 1)).nw =
      some (Xq S n (H n - 1) (triSeam S j) + (1 / 5 - hc) / gOf S j, (H n : ℚ) - 1 / 5) := by
  have h1 : H n - 1 + 1 = H n := by have := H_pos (n := n); omega
  have h2 : triSeam S j ≠ 0 := by have := triSeam_pos (S := S) (j := j); omega
  simp only [cg, h1, h2, ↓reduceIte, triOf_eq hj, Option.map_some]

theorem Hm1_lt : H n - 1 < H n := by have := H_pos (n := n); omega

theorem Hm1_add : H n - 1 + 1 = H n := by have := H_pos (n := n); omega

theorem tl_lt (j : Fin (tmpl S n).nT) : triSeam S j - 1 < W S := by
  have := tri_lt (S := S) j.2; omega

theorem tl_add (j : ℕ) : triSeam S j - 1 + 1 = triSeam S j := by
  have := triSeam_pos (S := S) (j := j); omega

variable {hW : WF S n} {τ : ℚ} {hs : Sm S τ τ} {hτ : 0 < τ} {δ : ℝ}

namespace Plc

/-- **The left support of a top piece**: `g X₋ + Y₋ ≤ g x_T + y_T`. -/
theorem top_l (pl : Plc hW hs hτ δ) (j : Fin (tmpl S n).nT) (hδ : 6 * δ < 1 / 200) :
    gOf S j * pl.t (.cell (cc (triSeam S j - 1) (H n - 1) (tl_lt j) Hm1_lt)) 0 +
        pl.t (.cell (cc (triSeam S j - 1) (H n - 1) (tl_lt j) Hm1_lt)) 1 ≤
      gOf S j * pl.t (.top j) 0 + pl.t (.top j) 1 := by
  have hj : (j : ℕ) < nT S := j.2
  have hd := pl.disj (.cell (cc (triSeam S j - 1) (H n - 1) (tl_lt j) Hm1_lt)) (.top j) (by simp)
  rw [cell_set] at hd
  have hg : (cg S n τ τ true (triSeam S j - 1) (H n - 1)).Good :=
    cg_good hW hs (tl_lt j) Hm1_lt (fun _ => hτ)
  have hne := ne_top (S := S) (n := n) (τ := τ) (hc := τ) (out := true) hj (tl_add j)
  have hxR : (cg S n τ τ true (triSeam S j - 1) (H n - 1)).xR = Xq S n (H n - 1) (triSeam S j) := by
    rw [xR_of (h := fun h => not_paired_top h.1), tl_add]
  have hyT : (cg S n τ τ true (triSeam S j - 1) (H n - 1)).yT = H n - τ := yT_hc (h := Hm1_add)
  have hroof : (cg S n τ τ true (triSeam S j - 1) (H n - 1)).roof = none :=
    cg_roof_plain (top_plain (by rcases triSeam_mod (S := S) j with h | h <;> omega))
  have hr1 : (cg S n τ τ true (triSeam S j - 1) (H n - 1)).r1 = H n - 1 / 5 := by
    rw [CellG.r1, hne]; rfl
  have ht0 : (cg S n τ τ true (triSeam S j - 1) (H n - 1)).t0 =
      Xq S n (H n - 1) (triSeam S j) - (1 / 5 - τ) / gOf S j := by
    rw [CellG.t0, hne]; rfl
  obtain ⟨xa1, xa2⟩ := cg_xL (out := true) (s := triSeam S j - 1) (r := H n - 1) hW hs
  have l0 := cg_l0 (out := true) (s := triSeam S j - 1) (r := H n - 1) hW hs
  have l1 := cg_l1 (out := true) (s := triSeam S j - 1) (r := H n - 1) hW hs
  have hc1 : ((triSeam S j - 1 : ℕ) : ℚ) = triSeam S j - 1 := by
    rw [Nat.cast_sub triSeam_pos]; simp
  have hc2 : ((H n - 1 : ℕ) : ℚ) = H n - 1 := by
    rw [Nat.cast_sub (H_pos (n := n))]; simp
  rw [hc1] at xa1 xa2
  rw [hc2] at l0 l1
  have hX := (ctx (n := n) hW hs).1 (H n - 1) (triSeam S j)
  have hτs := (ctx (n := n) hW hs).2.2.1
  obtain ⟨he1, he2⟩ := tri_small hs hj
  have g1 := gOf_gt (S := S) j
  have g2 := gOf_lt hj
  have hge : gOf S j * ((1 / 5 - τ) / gOf S j) = 1 / 5 - τ := by
    field_simp
  -- the points
  have h1A : qp (Xq S n (H n - 1) (triSeam S j), (H n : ℚ) - 1 / 5) ∈
      ((cg S n τ τ true (triSeam S j - 1) (H n - 1)).vl hg).set := by
    obtain ⟨k, hk⟩ := CellG.r1_mem hg
    have := ((cg S n τ τ true (triSeam S j - 1) (H n - 1)).vl hg).mem_set hk
    rwa [hxR, hr1] at this
  have h2A : qp (Xq S n (H n - 1) (triSeam S j) - (1 / 5 - τ) / gOf S j, (H n : ℚ) - τ) ∈
      ((cg S n τ τ true (triSeam S j - 1) (H n - 1)).vl hg).set := by
    have := ((cg S n τ τ true (triSeam S j - 1) (H n - 1)).vl hg).mem_set (CellG.t0_mem hroof)
    rwa [ht0, hyT] at this
  have h3A : qp ((cg S n τ τ true (triSeam S j - 1) (H n - 1)).xL, (H n : ℚ) - 1 / 2) ∈
      ((cg S n τ τ true (triSeam S j - 1) (H n - 1)).vl hg).set :=
    CellG.pt_left hg (by linarith) (by linarith)
  have h1B : qp (Xq S n (H n - 1) (triSeam S j), (H n : ℚ) - 1 / 5) ∈ (outV hW hs hτ (.top j)).set :=
    (outV hW hs hτ (.top j)).mem_set
      (a := ((Xq S n (H n - 1) (triSeam S j), (H n : ℚ) - 1 / 5), 2))
      (by simp [outV, Pc'.top, Pc'.topList])
  have h2B : qp (Xq S n (H n - 1) (triSeam S j) - (1 / 5 - τ) / gOf S j, (H n : ℚ) - τ) ∈
      (outV hW hs hτ (.top j)).set :=
    (outV hW hs hτ (.top j)).mem_set
      (a := ((Xq S n (H n - 1) (triSeam S j) - (1 / 5 - τ) / gOf S j, (H n : ℚ) - τ), 0))
      (by simp [outV, Pc'.top, Pc'.topList])
  have h3B : qp (Xq S n (H n - 1) (triSeam S j) + (1 / 5 - τ) / gOf S j, (H n : ℚ) - τ) ∈
      (outV hW hs hτ (.top j)).set :=
    (outV hW hs hτ (.top j)).mem_set
      (a := ((Xq S n (H n - 1) (triSeam S j) + (1 / 5 - τ) / gOf S j, (H n : ℚ) - τ), 4))
      (by simp [outV, Pc'.top, Pc'.topList])
  have hH := H_ge hW
  generalize Xq S n (H n - 1) (triSeam S j) = X at hX hxR ht0 h1A h2A h1B h2B h3B
  generalize (1 / 5 - τ) / gOf S j = e at he1 he2 hge ht0 h2A h2B h3B
  have hDa : 4 * (1 / 200) * 2 ≤ (X - e - X) * ((H n : ℚ) - 1 / 2 - (H n - 1 / 5)) -
      ((H n : ℚ) - τ - (H n - 1 / 5)) * ((cg S n τ τ true (triSeam S j - 1) (H n - 1)).xL - X) := by
    have h2 : (1 / 5 - 1 / 10 ^ 12) * (1 - 1 / 1000) ≤
        (1 / 5 - τ) * (X - (cg S n τ τ true (triSeam S j - 1) (H n - 1)).xL) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    nlinarith
  have hDb : 4 * (1 / 200) * 2 ≤ (X - (X - e)) * ((H n : ℚ) - τ - (H n - τ)) -
      ((H n : ℚ) - 1 / 5 - (H n - τ)) * (X + e - (X - e)) := by
    have : (1 / 7) * (1 / 5 - 1 / 10 ^ 12) ≤ e * (1 / 5 - τ) :=
      mul_le_mul he1 (by linarith) (by norm_num) (by linarith)
    nlinarith
  have key := qedge (M := 2) (r := 1 / 200) (p1 := (X, (H n : ℚ) - 1 / 5)) (p2 := (X - e, (H n : ℚ) - τ))
    (a := ((cg S n τ τ true (triSeam S j - 1) (H n - 1)).xL, (H n : ℚ) - 1 / 2))
    (b := (X + e, (H n : ℚ) - τ))
    ((cg S n τ τ true (triSeam S j - 1) (H n - 1)).vl hg).convex (outV hW hs hτ (.top j)).convex
    h1A h2A h3A h1B h2B h3B (by norm_num) (by norm_num)
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    hDa hDb (pl.small _) (pl.small _) (by push_cast; linarith) hd
  have e1 : (H n : ℚ) - τ - (H n - 1 / 5) = gOf S j * e := by rw [hge]; ring
  have e2 : X - e - X = -e := by ring
  simp only [e1, e2] at key
  push_cast at key
  have he : (0 : ℝ) < e := by
    have := (Rat.cast_lt (K := ℝ)).2 (show (0 : ℚ) < e by linarith); push_cast at this; exact this
  have : (e : ℝ) * (gOf S j * pl.t (.cell (cc (triSeam S j - 1) (H n - 1) (tl_lt j) Hm1_lt)) 0 +
        pl.t (.cell (cc (triSeam S j - 1) (H n - 1) (tl_lt j) Hm1_lt)) 1) ≤
      (e : ℝ) * (gOf S j * pl.t (.top j) 0 + pl.t (.top j) 1) := by linarith
  exact le_of_mul_le_mul_left this he

/-- **The right support of a top piece**: `g x_T - y_T ≤ g X₊ - Y₊`. -/
theorem top_r (pl : Plc hW hs hτ δ) (j : Fin (tmpl S n).nT) (hδ : 6 * δ < 1 / 200) :
    gOf S j * pl.t (.top j) 0 - pl.t (.top j) 1 ≤
      gOf S j * pl.t (.cell (cc (triSeam S j) (H n - 1) (tri_lt j.2) Hm1_lt)) 0 -
        pl.t (.cell (cc (triSeam S j) (H n - 1) (tri_lt j.2) Hm1_lt)) 1 := by
  have hj : (j : ℕ) < nT S := j.2
  have hd := pl.disj (.cell (cc (triSeam S j) (H n - 1) (tri_lt j.2) Hm1_lt)) (.top j) (by simp)
  rw [cell_set] at hd
  have hg : (cg S n τ τ true (triSeam S j) (H n - 1)).Good :=
    cg_good hW hs (tri_lt j.2) Hm1_lt (fun _ => hτ)
  have hnw := nw_top (S := S) (n := n) (τ := τ) (hc := τ) (out := true) hj
  have hxL : (cg S n τ τ true (triSeam S j) (H n - 1)).xL = Xq S n (H n - 1) (triSeam S j) :=
    xL_of (h := fun h => not_paired_top h.1)
  have hyT : (cg S n τ τ true (triSeam S j) (H n - 1)).yT = H n - τ := yT_hc (h := Hm1_add)
  have hroof : (cg S n τ τ true (triSeam S j) (H n - 1)).roof = none :=
    cg_roof_plain (top_plain (by rcases triSeam_mod (S := S) j with h | h <;> omega))
  have hl0 : (cg S n τ τ true (triSeam S j) (H n - 1)).l0 = H n - 1 / 5 := by
    rw [CellG.l0, hnw]; rfl
  have ht1 : (cg S n τ τ true (triSeam S j) (H n - 1)).t1 =
      Xq S n (H n - 1) (triSeam S j) + (1 / 5 - τ) / gOf S j := by
    rw [CellG.t1, hnw]; rfl
  obtain ⟨xb1, xb2⟩ := cg_xR (out := true) (s := triSeam S j) (r := H n - 1) hW hs
  have r0 := cg_r0 (out := true) (s := triSeam S j) (r := H n - 1) hW hs
  have r1 := cg_r1 (out := true) (s := triSeam S j) (r := H n - 1) hW hs
  have hc2 : ((H n - 1 : ℕ) : ℚ) = H n - 1 := by
    rw [Nat.cast_sub (H_pos (n := n))]; simp
  rw [hc2] at r0 r1
  have hX := (ctx (n := n) hW hs).1 (H n - 1) (triSeam S j)
  have hτs := (ctx (n := n) hW hs).2.2.1
  obtain ⟨he1, he2⟩ := tri_small hs hj
  have g1 := gOf_gt (S := S) j
  have g2 := gOf_lt hj
  have hge : gOf S j * ((1 / 5 - τ) / gOf S j) = 1 / 5 - τ := by
    field_simp
  have h1A : qp (Xq S n (H n - 1) (triSeam S j) + (1 / 5 - τ) / gOf S j, (H n : ℚ) - τ) ∈
      ((cg S n τ τ true (triSeam S j) (H n - 1)).vl hg).set := by
    obtain ⟨k, hk⟩ := CellG.t1_mem hroof
    have := ((cg S n τ τ true (triSeam S j) (H n - 1)).vl hg).mem_set hk
    rwa [ht1, hyT] at this
  have h2A : qp (Xq S n (H n - 1) (triSeam S j), (H n : ℚ) - 1 / 5) ∈
      ((cg S n τ τ true (triSeam S j) (H n - 1)).vl hg).set := by
    have := ((cg S n τ τ true (triSeam S j) (H n - 1)).vl hg).mem_set (CellG.l0_top_mem hg)
    rwa [hxL, hl0] at this
  have h3A : qp ((cg S n τ τ true (triSeam S j) (H n - 1)).xR, (H n : ℚ) - 1 / 2) ∈
      ((cg S n τ τ true (triSeam S j) (H n - 1)).vl hg).set :=
    CellG.pt_right hg (by linarith) (by linarith)
  have h2B : qp (Xq S n (H n - 1) (triSeam S j), (H n : ℚ) - 1 / 5) ∈ (outV hW hs hτ (.top j)).set :=
    (outV hW hs hτ (.top j)).mem_set
      (a := ((Xq S n (H n - 1) (triSeam S j), (H n : ℚ) - 1 / 5), 2))
      (by simp [outV, Pc'.top, Pc'.topList])
  have h3B : qp (Xq S n (H n - 1) (triSeam S j) - (1 / 5 - τ) / gOf S j, (H n : ℚ) - τ) ∈
      (outV hW hs hτ (.top j)).set :=
    (outV hW hs hτ (.top j)).mem_set
      (a := ((Xq S n (H n - 1) (triSeam S j) - (1 / 5 - τ) / gOf S j, (H n : ℚ) - τ), 0))
      (by simp [outV, Pc'.top, Pc'.topList])
  have h1B : qp (Xq S n (H n - 1) (triSeam S j) + (1 / 5 - τ) / gOf S j, (H n : ℚ) - τ) ∈
      (outV hW hs hτ (.top j)).set :=
    (outV hW hs hτ (.top j)).mem_set
      (a := ((Xq S n (H n - 1) (triSeam S j) + (1 / 5 - τ) / gOf S j, (H n : ℚ) - τ), 4))
      (by simp [outV, Pc'.top, Pc'.topList])
  have hH := H_ge hW
  generalize Xq S n (H n - 1) (triSeam S j) = X at hX hxL ht1 h1A h2A h1B h2B h3B
  generalize (1 / 5 - τ) / gOf S j = e at he1 he2 hge ht1 h1A h1B h3B
  have hDa : 4 * (1 / 200) * 2 ≤ (X - (X + e)) * ((H n : ℚ) - 1 / 2 - (H n - τ)) -
      ((H n : ℚ) - 1 / 5 - (H n - τ)) * ((cg S n τ τ true (triSeam S j) (H n - 1)).xR - (X + e)) := by
    have h2 : (1 / 5 - 1 / 10 ^ 12) * (1 - 1 / 1000 - 1 / 5) ≤
        (1 / 5 - τ) * ((cg S n τ τ true (triSeam S j) (H n - 1)).xR - (X + e)) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    have h3 : 0 ≤ e * (1 / 2 - τ) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hDb : 4 * (1 / 200) * 2 ≤ (X + e - X) * ((H n : ℚ) - τ - (H n - 1 / 5)) -
      ((H n : ℚ) - τ - (H n - 1 / 5)) * (X - e - X) := by
    have : (1 / 7) * (1 / 5 - 1 / 10 ^ 12) ≤ e * (1 / 5 - τ) :=
      mul_le_mul he1 (by linarith) (by norm_num) (by linarith)
    nlinarith
  have key := qedge (M := 2) (r := 1 / 200) (p1 := (X + e, (H n : ℚ) - τ)) (p2 := (X, (H n : ℚ) - 1 / 5))
    (a := ((cg S n τ τ true (triSeam S j) (H n - 1)).xR, (H n : ℚ) - 1 / 2))
    (b := (X - e, (H n : ℚ) - τ))
    ((cg S n τ τ true (triSeam S j) (H n - 1)).vl hg).convex (outV hW hs hτ (.top j)).convex
    h1A h2A h3A h1B h2B h3B (by norm_num) (by norm_num)
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    hDa hDb (pl.small _) (pl.small _) (by push_cast; linarith) hd
  have e1 : (H n : ℚ) - 1 / 5 - (H n - τ) = -(gOf S j * e) := by rw [hge]; ring
  have e2 : X - (X + e) = -e := by ring
  simp only [e1, e2] at key
  push_cast at key
  have he : (0 : ℝ) < e := by
    have := (Rat.cast_lt (K := ℝ)).2 (show (0 : ℚ) < e by linarith); push_cast at this; exact this
  have : (e : ℝ) * (gOf S j * pl.t (.top j) 0 - pl.t (.top j) 1) ≤
      (e : ℝ) * (gOf S j * pl.t (.cell (cc (triSeam S j) (H n - 1) (tri_lt j.2) Hm1_lt)) 0 -
        pl.t (.cell (cc (triSeam S j) (H n - 1) (tri_lt j.2) Hm1_lt)) 1) := by linarith
  exact le_of_mul_le_mul_left this he

end Plc

end Hull.Cham.Lay
