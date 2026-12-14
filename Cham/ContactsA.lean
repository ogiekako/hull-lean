import Cham.ContactsF

/-!
# The contacts of the anchors
-/

namespace Hull.Cham.Lay

open Sig Set Matrix

variable {S : Sys} {n : ℕ}

theorem paired_anc {i : ℕ} (hi : i < n) : paired n (3 * i + 3) ∧ paired n (3 * i + 2) := by
  unfold paired; omega

theorem sw_ancL {τ hc : ℚ} {out : Bool} {i : ℕ} (hi : i < n) :
    (cg S n τ hc out 0 (3 * i + 3)).sw =
      some (aL S n i / 5, Yt S n τ (3 * i + 3) 0 + 1 / 5 - hc / aL S n i) := by
  simp only [cg, show ¬(1 ≤ 3 * i + 3 ∧ 1 ≤ 0) by omega, ↓reduceIte, ancOf_eq hi, Option.map_some]

theorem nw_ancL {τ hc : ℚ} {out : Bool} {i : ℕ} (hi : i < n) :
    (cg S n τ hc out 0 (3 * i + 2)).nw =
      some (aL S n i / 5, Yt S n τ (3 * i + 3) 0 - 1 / 5 + hc / aL S n i) := by
  simp only [cg, ↓reduceIte, show 3 * i + 2 + 1 = 3 * i + 3 by omega, ancOf_eq hi, Option.map_some]

theorem se_ancR {τ hc : ℚ} {out : Bool} {i s : ℕ} (hi : i < n) (hs : s + 1 = W S) :
    (cg S n τ hc out s (3 * i + 3)).se =
      some (W S - aR S n i / 5, Yt S n τ (3 * i + 3) s + 1 / 5 - hc / aR S n i) := by
  simp only [cg, hs, ↓reduceIte, ancOf_eq hi, Option.map_some, show W S - 1 = s by omega]

theorem ne_ancR {τ hc : ℚ} {out : Bool} {i s : ℕ} (hi : i < n) (hs : s + 1 = W S) :
    (cg S n τ hc out s (3 * i + 2)).ne =
      some (Yt S n τ (3 * i + 3) s - 1 / 5 + hc / aR S n i, W S - aR S n i / 5) := by
  simp only [cg, hs, show ¬(3 * i + 2 + 1 < H n ∧ W S < W S) by omega, ↓reduceIte,
    show 3 * i + 2 + 1 = 3 * i + 3 by omega, ancOf_eq hi, Option.map_some, show W S - 1 = s by omega]

theorem up_lt (i : Fin (tmpl S n).nA) : 3 * (i : ℕ) + 3 < H n := by
  have h : (i : ℕ) < n := i.2
  unfold H; omega

theorem lo_lt (i : Fin (tmpl S n).nA) : 3 * (i : ℕ) + 2 < H n := by
  have h : (i : ℕ) < n := i.2
  unfold H; omega

theorem Wm1_lt : W S - 1 < W S := by have := W_posN (S := S); omega

theorem Wm1_add : W S - 1 + 1 = W S := by have := W_posN (S := S); omega

variable (hW : WF S n) {τ : ℚ} (hs : Sm S τ τ) (hτ : 0 < τ) {δ : ℝ}

theorem ancL_set (i : Fin (tmpl S n).nA) : (outV hW hs hτ (.ancL i)).set =
    (Pc'.ancL (Yt S n τ (3 * i + 3) 0) (aL S n i) (aL_pos hW i.2)).set := rfl

theorem ancR_set (i : Fin (tmpl S n).nA) : (outV hW hs hτ (.ancR i)).set =
    (Pc'.ancR (W S) (Yt S n τ (3 * i + 3) (W S - 1)) (aR S n i) (aR_pos hW i.2)).set := rfl

namespace Plc

variable {hW hs hτ}

/-- **A left anchor touches the left wall**: `l ≤ u`. -/
theorem ancL_wall (pl : Plc hW hs hτ δ) (i : Fin (tmpl S n).nA) (hδ : 2400 * δ < aL S n i) :
    pl.t .wl 0 ≤ pl.t (.ancL i) 0 := by
  have hd := pl.disj .wl (.ancL i) (by simp)
  rw [wl_set, ancL_set] at hd
  have hi : (i : ℕ) < n := i.2
  have hH := H_ge hW
  have hY := (ctx (n := n) hW hs).2.1 (3 * i + 3) 0
  push_cast at hY
  have hiH : (3 * (i : ℚ) + 3) + 2 ≤ H n := by
    have : 3 * (i : ℕ) + 3 + 2 ≤ H n := by unfold H; omega
    exact_mod_cast this
  have hi0 : (0 : ℚ) ≤ i := by positivity
  set Y := Yt S n τ (3 * i + 3) 0
  set a := aL S n i
  have ha0 : 0 < a := aL_pos hW hi
  have ha1 : a / 5 ≤ 1 / 1000 := (anc_small hW hs hi).2.2.2.1
  have hDb : 4 * (a / 400) * 8 ≤ (Y + 1 / 5 - (Y - 1 / 5)) * (a / 5 - 0) := by nlinarith
  exact vert_contact (x := 0) (y1 := Y - 1 / 5) (y2 := Y + 1 / 5) (a := (-7, Y)) (b := (a / 5, Y))
    (M := 8) (r := a / 400) (Pc'.wl (H n) (H_gt n)).convex (Pc'.ancL Y a (aL_pos hW i.2)).convex
    (wl_side _ _ (by linarith) (by linarith)) (wl_side _ _ (by linarith) (by linarith))
    (wl_mem _ _ le_rfl (by norm_num) (by linarith) (by linarith))
    ((Pc'.ancL Y a _).mem_set (a := ((0, Y - 1 / 5), 2)) (by simp [Pc'.ancL]))
    ((Pc'.ancL Y a _).mem_set (a := ((0, Y + 1 / 5), 7)) (by simp [Pc'.ancL]))
    ((Pc'.ancL Y a _).mem_set (a := ((a / 5, Y), 4)) (by simp [Pc'.ancL]))
    (by norm_num) (by positivity) (by linarith)
    ⟨abs_le.2 ⟨by norm_num, by norm_num⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    (abs_le.2 ⟨by linarith, by linarith⟩)
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    (abs_le.2 ⟨by linarith, by linarith⟩) (by simp only; nlinarith) hDb
    (pl.small _) (pl.small _) (by push_cast; linarith) hd

/-- **The upper side of a left anchor**: `u + a v ≤ X(0, 3i+3) + a Y(0, 3i+3)`. -/
theorem ancL_up (pl : Plc hW hs hτ δ) (i : Fin (tmpl S n).nA) (hδ : 2400 * δ < aL S n i) :
    pl.t (.ancL i) 0 + (aL S n i : ℝ) * pl.t (.ancL i) 1 ≤
      pl.t (.cell (cc 0 (3 * i + 3) W_posN (up_lt i))) 0 +
        (aL S n i : ℝ) * pl.t (.cell (cc 0 (3 * i + 3) W_posN (up_lt i))) 1 := by
  have hi : (i : ℕ) < n := i.2
  have hrH : 3 * (i : ℕ) + 3 < H n := up_lt i
  have hd := pl.disj (.cell (cc 0 (3 * i + 3) W_posN hrH)) (.ancL i) (by simp)
  rw [cell_set, ancL_set] at hd
  have hg : (cg S n τ τ true 0 (3 * i + 3)).Good := cg_good hW hs W_posN hrH (fun _ => hτ)
  have hY := (ctx (n := n) hW hs).2.1 (3 * i + 3) 0
  push_cast at hY
  obtain ⟨hτa, hk0, hk1, ha5, -⟩ := anc_small hW hs hi
  have ha0 : 0 < aL S n i := aL_pos hW hi
  have hsw := sw_ancL (S := S) (n := n) (τ := τ) (hc := τ) (out := true) hi
  have hxL : (cg S n τ τ true 0 (3 * i + 3)).xL = τ := xL_hc (h := ⟨(paired_anc hi).1, rfl⟩)
  have hyB : (cg S n τ τ true 0 (3 * i + 3)).yB = Yt S n τ (3 * i + 3) 0 := yB_of (h := by omega)
  have hb0 : (cg S n τ τ true 0 (3 * i + 3)).b0 = aL S n i / 5 := by rw [CellG.b0, hsw]; rfl
  have hl1 : (cg S n τ τ true 0 (3 * i + 3)).l1 = Yt S n τ (3 * i + 3) 0 + 1 / 5 - τ / aL S n i := by
    rw [CellG.l1, hsw]; rfl
  obtain ⟨xb1, xb2⟩ := cg_xR (out := true) (s := 0) (r := 3 * i + 3) hW hs
  have r0 := cg_r0 (out := true) (s := 0) (r := 3 * i + 3) hW hs
  have r1 := cg_r1 (out := true) (s := 0) (r := 3 * i + 3) hW hs
  push_cast at xb1 xb2 r0 r1
  generalize Yt S n τ (3 * i + 3) 0 = Y at hY hsw hyB hl1 hd ⊢
  -- the points
  have h1A : qp (τ, Y + 1 / 5 - τ / aL S n i) ∈ ((cg S n τ τ true 0 (3 * i + 3)).vl hg).set := by
    have := ((cg S n τ τ true 0 (3 * i + 3)).vl hg).mem_set (CellG.l0_mem (cg S n τ τ true 0 (3 * i + 3)))
    rwa [hxL, hl1] at this
  have h2A : qp (aL S n i / 5, Y) ∈ ((cg S n τ τ true 0 (3 * i + 3)).vl hg).set := by
    have := ((cg S n τ τ true 0 (3 * i + 3)).vl hg).mem_set (CellG.b0_mem (cg S n τ τ true 0 (3 * i + 3)))
    rwa [hb0, hyB] at this
  have h3A : qp ((cg S n τ τ true 0 (3 * i + 3)).xR, (3 * (i : ℚ) + 3) + 1 / 2) ∈
      ((cg S n τ τ true 0 (3 * i + 3)).vl hg).set :=
    CellG.pt_right hg (by linarith) (by linarith)
  have h2B : qp (aL S n i / 5, Y) ∈ (Pc'.ancL Y (aL S n i) ha0).set :=
    (Pc'.ancL Y (aL S n i) ha0).mem_set (a := ((aL S n i / 5, Y), 4)) (by simp [Pc'.ancL])
  have h3B : qp (0, Y - 1 / 5) ∈ (Pc'.ancL Y (aL S n i) ha0).set :=
    (Pc'.ancL Y (aL S n i) ha0).mem_set (a := ((0, Y - 1 / 5), 2)) (by simp [Pc'.ancL])
  have h1B : qp (τ, Y + 1 / 5 - τ / aL S n i) ∈ (Pc'.ancL Y (aL S n i) ha0).set := by
    have := (Pc'.ancL Y (aL S n i) ha0).mem_lerp (a := ((aL S n i / 5, Y), 4)) (b := ((0, Y + 1 / 5), 7))
      (by simp [Pc'.ancL]) (by simp [Pc'.ancL]) (θ := 1 - 5 * τ / aL S n i)
      (by rw [sub_nonneg, div_le_one ha0]; linarith)
      (by rw [sub_le_self_iff]; positivity)
    convert this using 2
    simp only
    refine Prod.ext ?_ ?_ <;> simp only <;> field_simp <;> ring
  have hi0 : (0 : ℚ) ≤ i := by positivity
  have hka : τ = τ / aL S n i * aL S n i := by field_simp
  generalize τ / aL S n i = k at hk0 hk1 hka h1A h1B ⊢
  have hkk : 0 < 1 / 5 - k := by linarith
  have hDa : 4 * (aL S n i / 400) * 2 ≤ (aL S n i / 5 - τ) * ((3 * (i : ℚ) + 3) + 1 / 2 -
      (Y + 1 / 5 - k)) - (Y - (Y + 1 / 5 - k)) * ((cg S n τ τ true 0 (3 * i + 3)).xR - τ) := by
    have e1 : aL S n i / 5 - τ = aL S n i * (1 / 5 - k) := by rw [hka]; ring
    rw [e1]
    have h1 : 0 ≤ aL S n i * (1 / 5 - k) * ((3 * (i : ℚ) + 3) + 1 / 2 - (Y + 1 / 5 - k)) :=
      mul_nonneg (mul_nonneg ha0.le hkk.le) (by linarith)
    have h2 : (1 / 5 - 1 / 500) * (1 / 2) ≤ (1 / 5 - k) * ((cg S n τ τ true 0 (3 * i + 3)).xR - τ) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) hkk.le
    nlinarith
  have hDb : 4 * (aL S n i / 400) * 2 ≤ (τ - aL S n i / 5) * (Y - 1 / 5 - Y) -
      (Y + 1 / 5 - k - Y) * (0 - aL S n i / 5) := by
    rw [hka]
    have : 0 ≤ aL S n i * ((1 / 5 - k) - 1 / 20) := mul_nonneg ha0.le (by linarith)
    nlinarith
  have hδ' : 6 * δ < ((aL S n i / 400 : ℚ) : ℝ) := by push_cast; linarith
  have key := qedge (M := 2) (r := aL S n i / 400) (p1 := (τ, Y + 1 / 5 - k)) (p2 := (aL S n i / 5, Y))
    (a := ((cg S n τ τ true 0 (3 * i + 3)).xR, (3 * (i : ℚ) + 3) + 1 / 2)) (b := (0, Y - 1 / 5))
    ((cg S n τ τ true 0 (3 * i + 3)).vl hg).convex (Pc'.ancL Y (aL S n i) ha0).convex
    h1A h2A h3A h1B h2B h3B (by norm_num) (by positivity)
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    hDa hDb (pl.small _) (pl.small _) hδ' hd
  have e1 : Y - (Y + 1 / 5 - k) = -(1 / 5 - k) := by ring
  have e2 : aL S n i / 5 - τ = aL S n i * (1 / 5 - k) := by rw [hka]; ring
  simp only [e1, e2] at key
  push_cast at key
  have hk' : (0 : ℝ) < 1 / 5 - k := by
    have := (Rat.cast_lt (K := ℝ)).2 hkk; push_cast at this; linarith
  have : ((1 : ℝ) / 5 - k) * (pl.t (.ancL i) 0 + (aL S n i : ℝ) * pl.t (.ancL i) 1) ≤
      (1 / 5 - k) * (pl.t (.cell (cc 0 (3 * i + 3) W_posN hrH)) 0 +
        (aL S n i : ℝ) * pl.t (.cell (cc 0 (3 * i + 3) W_posN hrH)) 1) := by linarith
  exact le_of_mul_le_mul_left this hk'

/-- **The lower side of a left anchor**: `u - a v ≤ X(0, 3i+2) - a Y(0, 3i+2)`. -/
theorem ancL_lo (pl : Plc hW hs hτ δ) (i : Fin (tmpl S n).nA) (hδ : 2400 * δ < aL S n i) :
    pl.t (.ancL i) 0 - (aL S n i : ℝ) * pl.t (.ancL i) 1 ≤
      pl.t (.cell (cc 0 (3 * i + 2) W_posN (lo_lt i))) 0 -
        (aL S n i : ℝ) *
          pl.t (.cell (cc 0 (3 * i + 2) W_posN (lo_lt i))) 1 := by
  have hi : (i : ℕ) < n := i.2
  have hrH : 3 * (i : ℕ) + 2 < H n := lo_lt i
  have hd := pl.disj (.cell (cc 0 (3 * i + 2) W_posN hrH)) (.ancL i) (by simp)
  rw [cell_set, ancL_set] at hd
  have hg : (cg S n τ τ true 0 (3 * i + 2)).Good := cg_good hW hs W_posN hrH (fun _ => hτ)
  have hY := (ctx (n := n) hW hs).2.1 (3 * i + 3) 0
  push_cast at hY
  obtain ⟨hτa, hk0, hk1, ha5, -⟩ := anc_small hW hs hi
  have ha0 : 0 < aL S n i := aL_pos hW hi
  have hnw := nw_ancL (S := S) (n := n) (τ := τ) (hc := τ) (out := true) hi
  have hxL : (cg S n τ τ true 0 (3 * i + 2)).xL = τ := xL_hc (h := ⟨(paired_anc hi).2, rfl⟩)
  have hyT : (cg S n τ τ true 0 (3 * i + 2)).yT = Yt S n τ (3 * i + 3) 0 := by
    rw [yT_of (h := by have := anc_lt_H (ancOf_eq hi); omega)]
  have hroof : (cg S n τ τ true 0 (3 * i + 2)).roof = none :=
    cg_roof_none (by have := anc_lt_H (ancOf_eq hi); omega)
  have ht1 : (cg S n τ τ true 0 (3 * i + 2)).t1 = aL S n i / 5 := by rw [CellG.t1, hnw]; rfl
  have hl0 : (cg S n τ τ true 0 (3 * i + 2)).l0 = Yt S n τ (3 * i + 3) 0 - 1 / 5 + τ / aL S n i := by
    rw [CellG.l0, hnw]; rfl
  obtain ⟨xb1, xb2⟩ := cg_xR (out := true) (s := 0) (r := 3 * i + 2) hW hs
  have r0 := cg_r0 (out := true) (s := 0) (r := 3 * i + 2) hW hs
  have r1 := cg_r1 (out := true) (s := 0) (r := 3 * i + 2) hW hs
  push_cast at xb1 xb2 r0 r1
  generalize Yt S n τ (3 * i + 3) 0 = Y at hY hnw hyT hl0 hd ⊢
  have h1A : qp (aL S n i / 5, Y) ∈ ((cg S n τ τ true 0 (3 * i + 2)).vl hg).set := by
    obtain ⟨c, hc⟩ := CellG.t1_mem hroof
    have := ((cg S n τ τ true 0 (3 * i + 2)).vl hg).mem_set hc
    rwa [ht1, hyT] at this
  have h2A : qp (τ, Y - 1 / 5 + τ / aL S n i) ∈ ((cg S n τ τ true 0 (3 * i + 2)).vl hg).set := by
    have := ((cg S n τ τ true 0 (3 * i + 2)).vl hg).mem_set (CellG.l0_top_mem hg)
    rwa [hxL, hl0] at this
  have h3A : qp ((cg S n τ τ true 0 (3 * i + 2)).xR, (3 * (i : ℚ) + 2) + 1 / 2) ∈
      ((cg S n τ τ true 0 (3 * i + 2)).vl hg).set :=
    CellG.pt_right hg (by linarith) (by linarith)
  have h1B : qp (aL S n i / 5, Y) ∈ (Pc'.ancL Y (aL S n i) ha0).set :=
    (Pc'.ancL Y (aL S n i) ha0).mem_set (a := ((aL S n i / 5, Y), 4)) (by simp [Pc'.ancL])
  have h3B : qp (0, Y + 1 / 5) ∈ (Pc'.ancL Y (aL S n i) ha0).set :=
    (Pc'.ancL Y (aL S n i) ha0).mem_set (a := ((0, Y + 1 / 5), 7)) (by simp [Pc'.ancL])
  have h2B : qp (τ, Y - 1 / 5 + τ / aL S n i) ∈ (Pc'.ancL Y (aL S n i) ha0).set := by
    have := (Pc'.ancL Y (aL S n i) ha0).mem_lerp (a := ((0, Y - 1 / 5), 2))
      (b := ((aL S n i / 5, Y), 4))
      (by simp [Pc'.ancL]) (by simp [Pc'.ancL]) (θ := 5 * τ / aL S n i) (by positivity)
      (by rw [div_le_one ha0]; linarith)
    convert this using 2
    simp only
    refine Prod.ext ?_ ?_ <;> simp only <;> field_simp <;> ring
  have hi0 : (0 : ℚ) ≤ i := by positivity
  have hka : τ = τ / aL S n i * aL S n i := by field_simp
  generalize τ / aL S n i = k at hk0 hk1 hka h2A h2B ⊢
  have hkk : 0 < 1 / 5 - k := by linarith
  have hDa : 4 * (aL S n i / 400) * 2 ≤ (τ - aL S n i / 5) * ((3 * (i : ℚ) + 2) + 1 / 2 - Y) -
      (Y - 1 / 5 + k - Y) * ((cg S n τ τ true 0 (3 * i + 2)).xR - aL S n i / 5) := by
    have e1 : τ - aL S n i / 5 = -(aL S n i * (1 / 5 - k)) := by rw [hka]; ring
    rw [e1]
    have h1 : 0 ≤ aL S n i * (1 / 5 - k) * (Y - ((3 * (i : ℚ) + 2) + 1 / 2)) :=
      mul_nonneg (mul_nonneg ha0.le hkk.le) (by linarith)
    have h2 : (1 / 5 - 1 / 500) * (1 / 2) ≤
        (1 / 5 - k) * ((cg S n τ τ true 0 (3 * i + 2)).xR - aL S n i / 5) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) hkk.le
    nlinarith
  have hDb : 4 * (aL S n i / 400) * 2 ≤ (aL S n i / 5 - τ) * (Y + 1 / 5 - (Y - 1 / 5 + k)) -
      (Y - (Y - 1 / 5 + k)) * (0 - τ) := by
    rw [hka]
    have h1 : 0 ≤ aL S n i * ((1 / 5 - k) * (2 / 5 - k) - 1 / 50) :=
      mul_nonneg ha0.le (by nlinarith)
    have h2 : 0 ≤ (1 / 5 - k) * (k * aL S n i) := mul_nonneg hkk.le (mul_nonneg hk0 ha0.le)
    nlinarith
  have hδ' : 6 * δ < ((aL S n i / 400 : ℚ) : ℝ) := by push_cast; linarith
  have key := qedge (M := 2) (r := aL S n i / 400) (p1 := (aL S n i / 5, Y))
    (p2 := (τ, Y - 1 / 5 + k))
    (a := ((cg S n τ τ true 0 (3 * i + 2)).xR, (3 * (i : ℚ) + 2) + 1 / 2)) (b := (0, Y + 1 / 5))
    ((cg S n τ τ true 0 (3 * i + 2)).vl hg).convex (Pc'.ancL Y (aL S n i) ha0).convex
    h1A h2A h3A h1B h2B h3B (by norm_num) (by positivity)
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    hDa hDb (pl.small _) (pl.small _) hδ' hd
  have e1 : Y - 1 / 5 + k - Y = -(1 / 5 - k) := by ring
  have e2 : τ - aL S n i / 5 = -(aL S n i * (1 / 5 - k)) := by rw [hka]; ring
  simp only [e1, e2] at key
  push_cast at key
  have hk' : (0 : ℝ) < 1 / 5 - k := by
    have := (Rat.cast_lt (K := ℝ)).2 hkk; push_cast at this; linarith
  have : ((1 : ℝ) / 5 - k) * (pl.t (.ancL i) 0 - (aL S n i : ℝ) * pl.t (.ancL i) 1) ≤
      (1 / 5 - k) * (pl.t (.cell (cc 0 (3 * i + 2) W_posN hrH)) 0 -
        (aL S n i : ℝ) * pl.t (.cell (cc 0 (3 * i + 2) W_posN hrH)) 1) := by linarith
  exact le_of_mul_le_mul_left this hk'

/-- **A right anchor touches the right wall**: `u ≤ r'`. -/
theorem ancR_wall (pl : Plc hW hs hτ δ) (i : Fin (tmpl S n).nA) (hδ : 2400 * δ < aR S n i) :
    pl.t (.ancR i) 0 ≤ pl.t .wr 0 := by
  have hd := pl.disj (.ancR i) .wr (by simp)
  rw [wr_set, ancR_set] at hd
  have hi : (i : ℕ) < n := i.2
  have hH := H_ge hW
  have hY := (ctx (n := n) hW hs).2.1 (3 * i + 3) (W S - 1)
  push_cast at hY
  have hiH : (3 * (i : ℚ) + 3) + 2 ≤ H n := by
    have : 3 * (i : ℕ) + 3 + 2 ≤ H n := by unfold H; omega
    exact_mod_cast this
  have hi0 : (0 : ℚ) ≤ i := by positivity
  have ha0 : 0 < aR S n i := aR_pos hW hi
  have ha1 : aR S n i / 5 ≤ 1 / 1000 := (anc_small hW hs hi).2.2.2.2.2.2.2
  generalize Yt S n τ (3 * i + 3) (W S - 1) = Y at hY hd ⊢
  have hDa : 4 * (aR S n i / 400) * 8 ≤ (Y + 1 / 5 - (Y - 1 / 5)) * ((W S : ℚ) - (W S - aR S n i / 5)) := by
    nlinarith
  exact vert_contact (x := (W S : ℚ)) (y1 := Y - 1 / 5) (y2 := Y + 1 / 5) (a := ((W S : ℚ) - aR S n i / 5, Y))
    (b := ((W S : ℚ) + 7, Y)) (M := 8) (r := aR S n i / 400)
    (Pc'.ancR (W S) Y (aR S n i) (aR_pos hW i.2)).convex (Pc'.wr (W S) (H n) (H_gt n)).convex
    ((Pc'.ancR _ Y _ _).mem_set (a := (((W S : ℚ), Y - 1 / 5), 3)) (by simp [Pc'.ancR]))
    ((Pc'.ancR _ Y _ _).mem_set (a := (((W S : ℚ), Y + 1 / 5), 6)) (by simp [Pc'.ancR]))
    ((Pc'.ancR _ Y _ _).mem_set (a := (((W S : ℚ) - aR S n i / 5, Y), 0)) (by simp [Pc'.ancR]))
    (wr_side _ _ _ (by linarith) (by linarith)) (wr_side _ _ _ (by linarith) (by linarith))
    (wr_mem _ _ _ (by linarith) le_rfl (by linarith) (by linarith))
    (by norm_num) (by positivity) (by linarith)
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    (abs_le.2 ⟨by linarith, by linarith⟩)
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    (abs_le.2 ⟨by linarith, by linarith⟩) hDa (by simp only; nlinarith)
    (pl.small _) (pl.small _) (by push_cast; linarith) hd

/-- **The upper side of a right anchor**: `X(W-1, 3i+3) - a Y(W-1, 3i+3) ≤ u - a v`. -/
theorem ancR_up (pl : Plc hW hs hτ δ) (i : Fin (tmpl S n).nA) (hδ : 2400 * δ < aR S n i) :
    pl.t (.cell (cc (W S - 1) (3 * i + 3) Wm1_lt (up_lt i))) 0 -
        (aR S n i : ℝ) * pl.t (.cell (cc (W S - 1) (3 * i + 3) Wm1_lt (up_lt i))) 1 ≤
      pl.t (.ancR i) 0 - (aR S n i : ℝ) * pl.t (.ancR i) 1 := by
  have hi : (i : ℕ) < n := i.2
  have hrH : 3 * (i : ℕ) + 3 < H n := up_lt i
  have hd := pl.disj (.cell (cc (W S - 1) (3 * i + 3) Wm1_lt hrH)) (.ancR i) (by simp)
  rw [cell_set, ancR_set] at hd
  have hg : (cg S n τ τ true (W S - 1) (3 * i + 3)).Good := cg_good hW hs Wm1_lt hrH (fun _ => hτ)
  have hY := (ctx (n := n) hW hs).2.1 (3 * i + 3) (W S - 1)
  push_cast at hY
  obtain ⟨-, -, -, -, hτa, hk0, hk1, ha5⟩ := anc_small hW hs hi
  have ha0 : 0 < aR S n i := aR_pos hW hi
  have hse := se_ancR (S := S) (n := n) (τ := τ) (hc := τ) (out := true) hi Wm1_add
  have hxR : (cg S n τ τ true (W S - 1) (3 * i + 3)).xR = W S - τ :=
    xR_hc (h := ⟨(paired_anc hi).1, Wm1_add⟩)
  have hyB : (cg S n τ τ true (W S - 1) (3 * i + 3)).yB = Yt S n τ (3 * i + 3) (W S - 1) :=
    yB_of (h := by omega)
  have hb1 : (cg S n τ τ true (W S - 1) (3 * i + 3)).b1 = W S - aR S n i / 5 := by
    rw [CellG.b1, hse]; rfl
  have hr0 : (cg S n τ τ true (W S - 1) (3 * i + 3)).r0 =
      Yt S n τ (3 * i + 3) (W S - 1) + 1 / 5 - τ / aR S n i := by rw [CellG.r0, hse]; rfl
  obtain ⟨xa1, xa2⟩ := cg_xL (out := true) (s := W S - 1) (r := 3 * i + 3) hW hs
  have l0 := cg_l0 (out := true) (s := W S - 1) (r := 3 * i + 3) hW hs
  have l1 := cg_l1 (out := true) (s := W S - 1) (r := 3 * i + 3) hW hs
  have hWc : ((W S - 1 : ℕ) : ℚ) = W S - 1 := by
    rw [Nat.cast_sub W_posN]; simp
  rw [hWc] at xa1 xa2
  push_cast at l0 l1
  generalize Yt S n τ (3 * i + 3) (W S - 1) = Y at hY hse hyB hr0 hd ⊢
  have h1A : qp ((W S : ℚ) - aR S n i / 5, Y) ∈ ((cg S n τ τ true (W S - 1) (3 * i + 3)).vl hg).set := by
    have := ((cg S n τ τ true (W S - 1) (3 * i + 3)).vl hg).mem_set
      (CellG.b1_mem (cg S n τ τ true (W S - 1) (3 * i + 3)))
    rwa [hb1, hyB] at this
  have h2A : qp ((W S : ℚ) - τ, Y + 1 / 5 - τ / aR S n i) ∈
      ((cg S n τ τ true (W S - 1) (3 * i + 3)).vl hg).set := by
    have := ((cg S n τ τ true (W S - 1) (3 * i + 3)).vl hg).mem_set
      (CellG.r0_mem (cg S n τ τ true (W S - 1) (3 * i + 3)))
    rwa [hxR, hr0] at this
  have h3A : qp ((cg S n τ τ true (W S - 1) (3 * i + 3)).xL, (3 * (i : ℚ) + 3) + 1 / 2) ∈
      ((cg S n τ τ true (W S - 1) (3 * i + 3)).vl hg).set :=
    CellG.pt_left hg (by linarith) (by linarith)
  have h1B : qp ((W S : ℚ) - aR S n i / 5, Y) ∈ (Pc'.ancR (W S) Y (aR S n i) ha0).set :=
    (Pc'.ancR (W S) Y (aR S n i) ha0).mem_set (a := (((W S : ℚ) - aR S n i / 5, Y), 0))
      (by simp [Pc'.ancR])
  have h3B : qp ((W S : ℚ), Y - 1 / 5) ∈ (Pc'.ancR (W S) Y (aR S n i) ha0).set :=
    (Pc'.ancR (W S) Y (aR S n i) ha0).mem_set (a := (((W S : ℚ), Y - 1 / 5), 3)) (by simp [Pc'.ancR])
  have h2B : qp ((W S : ℚ) - τ, Y + 1 / 5 - τ / aR S n i) ∈ (Pc'.ancR (W S) Y (aR S n i) ha0).set := by
    have := (Pc'.ancR (W S) Y (aR S n i) ha0).mem_lerp (a := (((W S : ℚ) - aR S n i / 5, Y), 0))
      (b := (((W S : ℚ), Y + 1 / 5), 6))
      (by simp [Pc'.ancR]) (by simp [Pc'.ancR]) (θ := 1 - 5 * τ / aR S n i)
      (by rw [sub_nonneg, div_le_one ha0]; linarith)
      (by rw [sub_le_self_iff]; positivity)
    convert this using 2
    simp only
    refine Prod.ext ?_ ?_ <;> simp only <;> field_simp <;> ring
  have hi0 : (0 : ℚ) ≤ i := by positivity
  have hka : τ = τ / aR S n i * aR S n i := by field_simp
  generalize τ / aR S n i = k at hk0 hk1 hka h2A h2B ⊢
  have hkk : 0 < 1 / 5 - k := by linarith
  have hDa : 4 * (aR S n i / 400) * 2 ≤ ((W S : ℚ) - τ - (W S - aR S n i / 5)) *
      ((3 * (i : ℚ) + 3) + 1 / 2 - Y) - (Y + 1 / 5 - k - Y) *
      ((cg S n τ τ true (W S - 1) (3 * i + 3)).xL - (W S - aR S n i / 5)) := by
    have e1 : (W S : ℚ) - τ - (W S - aR S n i / 5) = aR S n i * (1 / 5 - k) := by rw [hka]; ring
    rw [e1]
    have h1 : 0 ≤ aR S n i * (1 / 5 - k) * ((3 * (i : ℚ) + 3) + 1 / 2 - Y) :=
      mul_nonneg (mul_nonneg ha0.le hkk.le) (by linarith)
    have h2 : (1 / 5 - 1 / 500) * (1 / 2) ≤
        (1 / 5 - k) * ((W S : ℚ) - aR S n i / 5 - (cg S n τ τ true (W S - 1) (3 * i + 3)).xL) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) hkk.le
    nlinarith
  have hDb : 4 * (aR S n i / 400) * 2 ≤ ((W S : ℚ) - aR S n i / 5 - (W S - τ)) *
      (Y - 1 / 5 - (Y + 1 / 5 - k)) - (Y - (Y + 1 / 5 - k)) * ((W S : ℚ) - (W S - τ)) := by
    rw [hka]
    have h1 : 0 ≤ aR S n i * ((1 / 5 - k) * (2 / 5 - k) - 1 / 50) :=
      mul_nonneg ha0.le (by nlinarith)
    have h2 : 0 ≤ (1 / 5 - k) * (k * aR S n i) := mul_nonneg hkk.le (mul_nonneg hk0 ha0.le)
    nlinarith
  have hδ' : 6 * δ < ((aR S n i / 400 : ℚ) : ℝ) := by push_cast; linarith
  have key := qedge (M := 2) (r := aR S n i / 400) (p1 := ((W S : ℚ) - aR S n i / 5, Y))
    (p2 := ((W S : ℚ) - τ, Y + 1 / 5 - k))
    (a := ((cg S n τ τ true (W S - 1) (3 * i + 3)).xL, (3 * (i : ℚ) + 3) + 1 / 2))
    (b := ((W S : ℚ), Y - 1 / 5))
    ((cg S n τ τ true (W S - 1) (3 * i + 3)).vl hg).convex (Pc'.ancR (W S) Y (aR S n i) ha0).convex
    h1A h2A h3A h1B h2B h3B (by norm_num) (by positivity)
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    hDa hDb (pl.small _) (pl.small _) hδ' hd
  have e1 : Y + 1 / 5 - k - Y = 1 / 5 - k := by ring
  have e2 : (W S : ℚ) - τ - (W S - aR S n i / 5) = aR S n i * (1 / 5 - k) := by rw [hka]; ring
  simp only [e1, e2] at key
  push_cast at key
  have hk' : (0 : ℝ) < 1 / 5 - k := by
    have := (Rat.cast_lt (K := ℝ)).2 hkk; push_cast at this; linarith
  have : ((1 : ℝ) / 5 - k) * (pl.t (.cell (cc (W S - 1) (3 * i + 3) Wm1_lt hrH)) 0 -
      (aR S n i : ℝ) * pl.t (.cell (cc (W S - 1) (3 * i + 3) Wm1_lt hrH)) 1) ≤
      (1 / 5 - k) * (pl.t (.ancR i) 0 - (aR S n i : ℝ) * pl.t (.ancR i) 1) := by linarith
  exact le_of_mul_le_mul_left this hk'

/-- **The lower side of a right anchor**: `X(W-1, 3i+2) + a Y(W-1, 3i+2) ≤ u + a v`. -/
theorem ancR_lo (pl : Plc hW hs hτ δ) (i : Fin (tmpl S n).nA) (hδ : 2400 * δ < aR S n i) :
    pl.t (.cell (cc (W S - 1) (3 * i + 2) Wm1_lt (lo_lt i))) 0 +
        (aR S n i : ℝ) * pl.t (.cell (cc (W S - 1) (3 * i + 2) Wm1_lt (lo_lt i))) 1 ≤
      pl.t (.ancR i) 0 + (aR S n i : ℝ) * pl.t (.ancR i) 1 := by
  have hi : (i : ℕ) < n := i.2
  have hrH : 3 * (i : ℕ) + 2 < H n := lo_lt i
  have hd := pl.disj (.cell (cc (W S - 1) (3 * i + 2) Wm1_lt hrH)) (.ancR i) (by simp)
  rw [cell_set, ancR_set] at hd
  have hg : (cg S n τ τ true (W S - 1) (3 * i + 2)).Good := cg_good hW hs Wm1_lt hrH (fun _ => hτ)
  have hY := (ctx (n := n) hW hs).2.1 (3 * i + 3) (W S - 1)
  push_cast at hY
  obtain ⟨-, -, -, -, hτa, hk0, hk1, ha5⟩ := anc_small hW hs hi
  have ha0 : 0 < aR S n i := aR_pos hW hi
  have hne := ne_ancR (S := S) (n := n) (τ := τ) (hc := τ) (out := true) hi Wm1_add
  have hxR : (cg S n τ τ true (W S - 1) (3 * i + 2)).xR = W S - τ :=
    xR_hc (h := ⟨(paired_anc hi).2, Wm1_add⟩)
  have hyT : (cg S n τ τ true (W S - 1) (3 * i + 2)).yT = Yt S n τ (3 * i + 3) (W S - 1) := by
    rw [yT_of (h := by have := up_lt i; omega)]
  have hroof : (cg S n τ τ true (W S - 1) (3 * i + 2)).roof = none :=
    cg_roof_none (by have := up_lt i; omega)
  have hr1 : (cg S n τ τ true (W S - 1) (3 * i + 2)).r1 =
      Yt S n τ (3 * i + 3) (W S - 1) - 1 / 5 + τ / aR S n i := by rw [CellG.r1, hne]; rfl
  have ht0 : (cg S n τ τ true (W S - 1) (3 * i + 2)).t0 = W S - aR S n i / 5 := by
    rw [CellG.t0, hne]; rfl
  obtain ⟨xa1, xa2⟩ := cg_xL (out := true) (s := W S - 1) (r := 3 * i + 2) hW hs
  have l0 := cg_l0 (out := true) (s := W S - 1) (r := 3 * i + 2) hW hs
  have l1 := cg_l1 (out := true) (s := W S - 1) (r := 3 * i + 2) hW hs
  have hWc : ((W S - 1 : ℕ) : ℚ) = W S - 1 := by
    rw [Nat.cast_sub W_posN]; simp
  rw [hWc] at xa1 xa2
  push_cast at l0 l1
  generalize Yt S n τ (3 * i + 3) (W S - 1) = Y at hY hne hyT hr1 hd ⊢
  have h1A : qp ((W S : ℚ) - τ, Y - 1 / 5 + τ / aR S n i) ∈
      ((cg S n τ τ true (W S - 1) (3 * i + 2)).vl hg).set := by
    obtain ⟨c, hc⟩ := CellG.r1_mem hg
    have := ((cg S n τ τ true (W S - 1) (3 * i + 2)).vl hg).mem_set hc
    rwa [hxR, hr1] at this
  have h2A : qp ((W S : ℚ) - aR S n i / 5, Y) ∈ ((cg S n τ τ true (W S - 1) (3 * i + 2)).vl hg).set := by
    have := ((cg S n τ τ true (W S - 1) (3 * i + 2)).vl hg).mem_set (CellG.t0_mem hroof)
    rwa [ht0, hyT] at this
  have h3A : qp ((cg S n τ τ true (W S - 1) (3 * i + 2)).xL, (3 * (i : ℚ) + 2) + 1 / 2) ∈
      ((cg S n τ τ true (W S - 1) (3 * i + 2)).vl hg).set :=
    CellG.pt_left hg (by linarith) (by linarith)
  have h2B : qp ((W S : ℚ) - aR S n i / 5, Y) ∈ (Pc'.ancR (W S) Y (aR S n i) ha0).set :=
    (Pc'.ancR (W S) Y (aR S n i) ha0).mem_set (a := (((W S : ℚ) - aR S n i / 5, Y), 0))
      (by simp [Pc'.ancR])
  have h3B : qp ((W S : ℚ), Y + 1 / 5) ∈ (Pc'.ancR (W S) Y (aR S n i) ha0).set :=
    (Pc'.ancR (W S) Y (aR S n i) ha0).mem_set (a := (((W S : ℚ), Y + 1 / 5), 6)) (by simp [Pc'.ancR])
  have h1B : qp ((W S : ℚ) - τ, Y - 1 / 5 + τ / aR S n i) ∈ (Pc'.ancR (W S) Y (aR S n i) ha0).set := by
    have := (Pc'.ancR (W S) Y (aR S n i) ha0).mem_lerp (a := (((W S : ℚ), Y - 1 / 5), 3))
      (b := (((W S : ℚ) - aR S n i / 5, Y), 0))
      (by simp [Pc'.ancR]) (by simp [Pc'.ancR]) (θ := 5 * τ / aR S n i) (by positivity)
      (by rw [div_le_one ha0]; linarith)
    convert this using 2
    simp only
    refine Prod.ext ?_ ?_ <;> simp only <;> field_simp <;> ring
  have hi0 : (0 : ℚ) ≤ i := by positivity
  have hka : τ = τ / aR S n i * aR S n i := by field_simp
  generalize τ / aR S n i = k at hk0 hk1 hka h1A h1B ⊢
  have hkk : 0 < 1 / 5 - k := by linarith
  have hDa : 4 * (aR S n i / 400) * 2 ≤ ((W S : ℚ) - aR S n i / 5 - (W S - τ)) *
      ((3 * (i : ℚ) + 2) + 1 / 2 - (Y - 1 / 5 + k)) - (Y - (Y - 1 / 5 + k)) *
      ((cg S n τ τ true (W S - 1) (3 * i + 2)).xL - (W S - τ)) := by
    have e1 : (W S : ℚ) - aR S n i / 5 - (W S - τ) = -(aR S n i * (1 / 5 - k)) := by rw [hka]; ring
    rw [e1]
    have h1 : 0 ≤ aR S n i * (1 / 5 - k) * ((Y - 1 / 5 + k) - ((3 * (i : ℚ) + 2) + 1 / 2)) :=
      mul_nonneg (mul_nonneg ha0.le hkk.le) (by linarith)
    have h2 : (1 / 5 - 1 / 500) * (1 / 2) ≤
        (1 / 5 - k) * ((W S : ℚ) - τ - (cg S n τ τ true (W S - 1) (3 * i + 2)).xL) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) hkk.le
    nlinarith
  have hDb : 4 * (aR S n i / 400) * 2 ≤ ((W S : ℚ) - τ - (W S - aR S n i / 5)) *
      (Y + 1 / 5 - Y) - (Y - 1 / 5 + k - Y) * ((W S : ℚ) - (W S - aR S n i / 5)) := by
    rw [hka]
    have : 0 ≤ aR S n i * ((1 / 5 - k) - 1 / 20) := mul_nonneg ha0.le (by linarith)
    nlinarith
  have hδ' : 6 * δ < ((aR S n i / 400 : ℚ) : ℝ) := by push_cast; linarith
  have key := qedge (M := 2) (r := aR S n i / 400) (p1 := ((W S : ℚ) - τ, Y - 1 / 5 + k))
    (p2 := ((W S : ℚ) - aR S n i / 5, Y))
    (a := ((cg S n τ τ true (W S - 1) (3 * i + 2)).xL, (3 * (i : ℚ) + 2) + 1 / 2))
    (b := ((W S : ℚ), Y + 1 / 5))
    ((cg S n τ τ true (W S - 1) (3 * i + 2)).vl hg).convex (Pc'.ancR (W S) Y (aR S n i) ha0).convex
    h1A h2A h3A h1B h2B h3B (by norm_num) (by positivity)
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    hDa hDb (pl.small _) (pl.small _) hδ' hd
  have e1 : Y - (Y - 1 / 5 + k) = 1 / 5 - k := by ring
  have e2 : (W S : ℚ) - aR S n i / 5 - (W S - τ) = -(aR S n i * (1 / 5 - k)) := by rw [hka]; ring
  simp only [e1, e2] at key
  push_cast at key
  have hk' : (0 : ℝ) < 1 / 5 - k := by
    have := (Rat.cast_lt (K := ℝ)).2 hkk; push_cast at this; linarith
  have : ((1 : ℝ) / 5 - k) * (pl.t (.cell (cc (W S - 1) (3 * i + 2) Wm1_lt hrH)) 0 +
      (aR S n i : ℝ) * pl.t (.cell (cc (W S - 1) (3 * i + 2) Wm1_lt hrH)) 1) ≤
      (1 / 5 - k) * (pl.t (.ancR i) 0 + (aR S n i : ℝ) * pl.t (.ancR i) 1) := by linarith
  exact le_of_mul_le_mul_left this hk'

end Plc

end Hull.Cham.Lay
