import Cham.Contacts

/-!
# The contacts of the frame

The cells on the base, the walls on the base, the walls against the unpaired rows.
-/

namespace Hull.Cham.Lay

open Sig Set Matrix

variable {S : Sys} {n : ℕ}

theorem fl_tiny (hW : WF S n) {τ hc : ℚ} (hs : Sm S τ hc) (s : ℕ) : |fl S τ s| ≤ 1 / 10 ^ 10 := by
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
  calc |(floor S s).1 * τ ^ 2 + (floor S s).2 * τ ^ 4|
      ≤ |(floor S s).1| * τ ^ 2 + |(floor S s).2| * τ ^ 4 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg t2, abs_of_nonneg t4]
    _ ≤ Mf * (1 / 10 ^ 24) + 4 * (1 / 10 ^ 24) := by
        have : (0 : ℚ) ≤ Mf := by rw [hMf]; norm_num
        gcongr
    _ ≤ 1 / 10 ^ 10 := by rw [hMf]; norm_num

theorem Tb_ge : (1 : ℚ) ≤ Tb S n := by
  unfold Tb
  have : (1 : ℚ) ≤ ((W S : ℚ) + 1) * ((H n : ℚ) + 1) := by
    have : (0 : ℚ) ≤ (W S : ℚ) * H n + W S + H n := by positivity
    nlinarith
  have h2 : (1 : ℚ) ≤ (((W S : ℚ) + 1) * ((H n : ℚ) + 1)) ^ 2 := one_le_pow₀ this
  nlinarith

theorem H_pos : 0 < H n := by unfold H; omega

theorem W_posN : 0 < W S := by unfold W; omega

theorem H_ge (hW : WF S n) : (7 : ℚ) ≤ H n := by
  have := hW.n1
  have : 7 ≤ H n := by unfold H; omega
  exact_mod_cast this

/-! ## The frame pieces -/

theorem base_mem (Wq T : ℚ) (hW : 0 < Wq) (hT : 0 < T) {x y : ℚ} (hx0 : -7 ≤ x) (hx1 : x ≤ Wq + 7)
    (hy0 : -T ≤ y) (hy1 : y ≤ 0) : qp (x, y) ∈ (Pc'.base Wq T hW hT).set := by
  have h1 : qp (x, 0) ∈ (Pc'.base Wq T hW hT).set :=
    qseg_horiz (Pc'.base Wq T hW hT).convex
      ((Pc'.base Wq T hW hT).mem_set (a := ((-7, 0), 7)) (by simp [Pc'.base]))
      ((Pc'.base Wq T hW hT).mem_set (a := ((Wq + 7, 0), 5)) (by simp [Pc'.base])) hx0 hx1
  have h2 : qp (x, -T) ∈ (Pc'.base Wq T hW hT).set :=
    qseg_horiz (Pc'.base Wq T hW hT).convex
      ((Pc'.base Wq T hW hT).mem_set (a := ((-7, -T), 0)) (by simp [Pc'.base]))
      ((Pc'.base Wq T hW hT).mem_set (a := ((Wq + 7, -T), 3)) (by simp [Pc'.base])) hx0 hx1
  exact qseg_vert (Pc'.base Wq T hW hT).convex h2 h1 hy0 hy1

theorem wl_mem (Hq : ℚ) (hH : 1 < Hq) {x y : ℚ} (hx0 : -7 ≤ x) (hx1 : x ≤ 0)
    (hy0 : 0 ≤ y) (hy1 : y ≤ Hq - 1) : qp (x, y) ∈ (Pc'.wl Hq hH).set := by
  have h1 : qp (x, 0) ∈ (Pc'.wl Hq hH).set :=
    qseg_horiz (Pc'.wl Hq hH).convex
      ((Pc'.wl Hq hH).mem_set (a := ((-7, 0), 1)) (by simp [Pc'.wl]))
      ((Pc'.wl Hq hH).mem_set (a := ((0, 0), 3)) (by simp [Pc'.wl])) hx0 hx1
  have hA : qp (-7, Hq - 1) ∈ (Pc'.wl Hq hH).set :=
    (Pc'.wl Hq hH).mem_set (a := ((-7, Hq - 1), 7)) (by simp [Pc'.wl])
  have hB : qp (0, Hq - 1) ∈ (Pc'.wl Hq hH).set :=
    qseg_vert (Pc'.wl Hq hH).convex ((Pc'.wl Hq hH).mem_set (a := ((0, 0), 3)) (by simp [Pc'.wl]))
      ((Pc'.wl Hq hH).mem_set (a := ((0, Hq), 6)) (by simp [Pc'.wl])) (by linarith) (by linarith)
  have h2 : qp (x, Hq - 1) ∈ (Pc'.wl Hq hH).set :=
    qseg_horiz (Pc'.wl Hq hH).convex hA hB hx0 hx1
  exact qseg_vert (Pc'.wl Hq hH).convex h1 h2 hy0 hy1

theorem wl_side (Hq : ℚ) (hH : 1 < Hq) {y : ℚ} (hy0 : 0 ≤ y) (hy1 : y ≤ Hq) :
    qp (0, y) ∈ (Pc'.wl Hq hH).set :=
  qseg_vert (Pc'.wl Hq hH).convex ((Pc'.wl Hq hH).mem_set (a := ((0, 0), 3)) (by simp [Pc'.wl]))
    ((Pc'.wl Hq hH).mem_set (a := ((0, Hq), 6)) (by simp [Pc'.wl])) hy0 hy1

theorem wr_mem (Wq Hq : ℚ) (hH : 1 < Hq) {x y : ℚ} (hx0 : Wq ≤ x) (hx1 : x ≤ Wq + 7)
    (hy0 : 0 ≤ y) (hy1 : y ≤ Hq - 1) : qp (x, y) ∈ (Pc'.wr Wq Hq hH).set := by
  have h1 : qp (x, 0) ∈ (Pc'.wr Wq Hq hH).set :=
    qseg_horiz (Pc'.wr Wq Hq hH).convex
      ((Pc'.wr Wq Hq hH).mem_set (a := ((Wq, 0), 1)) (by simp [Pc'.wr]))
      ((Pc'.wr Wq Hq hH).mem_set (a := ((Wq + 7, 0), 3)) (by simp [Pc'.wr])) hx0 hx1
  have hB : qp (Wq + 7, Hq - 1) ∈ (Pc'.wr Wq Hq hH).set :=
    (Pc'.wr Wq Hq hH).mem_set (a := ((Wq + 7, Hq - 1), 4)) (by simp [Pc'.wr])
  have hA : qp (Wq, Hq - 1) ∈ (Pc'.wr Wq Hq hH).set :=
    qseg_vert (Pc'.wr Wq Hq hH).convex ((Pc'.wr Wq Hq hH).mem_set (a := ((Wq, 0), 1)) (by simp [Pc'.wr]))
      ((Pc'.wr Wq Hq hH).mem_set (a := ((Wq, Hq), 7)) (by simp [Pc'.wr])) (by linarith) (by linarith)
  have h2 : qp (x, Hq - 1) ∈ (Pc'.wr Wq Hq hH).set :=
    qseg_horiz (Pc'.wr Wq Hq hH).convex hA hB hx0 hx1
  exact qseg_vert (Pc'.wr Wq Hq hH).convex h1 h2 hy0 hy1

theorem wr_side (Wq Hq : ℚ) (hH : 1 < Hq) {y : ℚ} (hy0 : 0 ≤ y) (hy1 : y ≤ Hq) :
    qp (Wq, y) ∈ (Pc'.wr Wq Hq hH).set :=
  qseg_vert (Pc'.wr Wq Hq hH).convex ((Pc'.wr Wq Hq hH).mem_set (a := ((Wq, 0), 1)) (by simp [Pc'.wr]))
    ((Pc'.wr Wq Hq hH).mem_set (a := ((Wq, Hq), 7)) (by simp [Pc'.wr])) hy0 hy1

/-! ## Contacts with the frame -/

variable (hW : WF S n) {τ : ℚ} (hs : Sm S τ τ) (hτ : 0 < τ) {δ : ℝ}

theorem base_set : (outV hW hs hτ .base).set = (Pc'.base (W S) (Tb S n) W_pos Tb_pos).set := rfl
theorem wl_set : (outV hW hs hτ .wl).set = (Pc'.wl (H n) (H_gt n)).set := rfl
theorem wr_set : (outV hW hs hτ .wr).set = (Pc'.wr (W S) (H n) (H_gt n)).set := rfl

namespace Plc

variable {hW hs hτ}

/-- **The floor of a column**: `Y(s, 0) ≥ fl(s)`. -/
theorem base_floor (pl : Plc hW hs hτ δ) {s : ℕ} (hsW : s < W S) (hδ : 6 * δ < 1 / 2000) :
    (fl S τ s : ℝ) ≤ pl.t (.cell (cc s 0 hsW H_pos)) 1 := by
  have hd := pl.disj .base (.cell (cc s 0 hsW H_pos)) (by simp)
  rw [cell_set, base_set] at hd
  have hg : (cg S n τ τ true s 0).Good := cg_good hW hs hsW H_pos (fun _ => hτ)
  have hyB : (cg S n τ τ true s 0).yB = -fl S τ s := by
    simp only [cg, ↓reduceIte]
  have hroof : (cg S n τ τ true s 0).roof = none := cg_roof_none (by unfold H; omega)
  have hyT : (cg S n τ τ true s 0).yT = Yt S n τ 1 s := yT_of (h := by unfold H; omega)
  have hfl := fl_tiny hW hs s
  obtain ⟨hf1, hf2⟩ := abs_le.1 hfl
  have b0 := cg_b0 (out := true) hW hs hsW (H_pos (n := n))
  have b1 := cg_b1 (out := true) (s := s) (r := 0) hW hs
  have t0 := cg_t0 (out := true) (s := s) (r := 0) hW hs
  have t1 := cg_t1 (out := true) (s := s) (r := 0) hW hs
  have hY := (ctx (n := n) hW hs).2.1 1 s
  push_cast at hY
  have hWs : (s : ℚ) + 1 ≤ W S := by exact_mod_cast hsW
  have hT := Tb_ge (S := S) (n := n)
  have hs0 : (0 : ℚ) ≤ s := by positivity
  have h1A : qp ((s : ℚ) + 1 / 4, 0) ∈ (Pc'.base (W S) (Tb S n) W_pos Tb_pos).set :=
    base_mem _ _ _ _ (by linarith) (by linarith) (by linarith) le_rfl
  have h2A : qp ((s : ℚ) + 3 / 4, 0) ∈ (Pc'.base (W S) (Tb S n) W_pos Tb_pos).set :=
    base_mem _ _ _ _ (by linarith) (by linarith) (by linarith) le_rfl
  have h3A : qp ((s : ℚ) + 1 / 2, -1) ∈ (Pc'.base (W S) (Tb S n) W_pos Tb_pos).set :=
    base_mem _ _ _ _ (by linarith) (by linarith) (by linarith) (by norm_num)
  have h1B : qp ((s : ℚ) + 1 / 4, -fl S τ s) ∈ ((cg S n τ τ true s 0).vl hg).set := by
    rw [← hyB]; exact CellG.pt_bot hg (by linarith) (by linarith)
  have h2B : qp ((s : ℚ) + 3 / 4, -fl S τ s) ∈ ((cg S n τ τ true s 0).vl hg).set := by
    rw [← hyB]; exact CellG.pt_bot hg (by linarith) (by linarith)
  have h3B : qp ((s : ℚ) + 1 / 2, Yt S n τ 1 s) ∈ ((cg S n τ τ true s 0).vl hg).set := by
    rw [← hyT]; exact CellG.pt_top hg hroof (by linarith) (by linarith)
  have hAB : |(0 : ℚ) - -fl S τ s| ≤ 1 / 1000 := by
    rw [zero_sub, neg_neg]; linarith [hfl]
  have hδ' : 6 * δ + 4 * |((0 : ℚ) : ℝ) - ((-fl S τ s : ℚ) : ℝ)| < 1 / 1000 := by
    have : |((0 : ℚ) : ℝ) - ((-fl S τ s : ℚ) : ℝ)| ≤ 1 / 10 ^ 10 := by
      push_cast; rw [zero_sub, neg_neg]
      have := (Rat.cast_le (K := ℝ)).2 hfl; push_cast at this; exact this
    linarith
  have key := floor_contact (Pc'.base (W S) (Tb S n) W_pos Tb_pos).convex
    ((cg S n τ τ true s 0).vl hg).convex h1A h2A h3A h1B h2B h3B
    (by linarith) (by linarith) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    (by norm_num) (by norm_num) (by linarith) (by linarith) hAB
    (pl.small _) (pl.small _) hδ' hd
  rw [pl.base] at key
  push_cast at key
  simpa using key

/-- **The left wall rests on the base**: `0 ≤ e_L`. -/
theorem wl_base (pl : Plc hW hs hτ δ) (hδ : 6 * δ < 1 / 40) : 0 ≤ pl.t .wl 1 := by
  have hd := pl.disj .wl .base (by simp)
  rw [wl_set, base_set] at hd
  have hH := H_ge hW
  have hT := Tb_ge (S := S) (n := n)
  have hWp := W_pos (S := S)
  have key := horiz_contact (y := 0) (x1 := -6) (x2 := -1) (a := (-7, 1)) (b := (-6, -1))
    (M := 8) (r := 1 / 40) (Pc'.wl (H n) (H_gt n)).convex
    (Pc'.base (W S) (Tb S n) W_pos Tb_pos).convex
    (wl_mem _ _ (by norm_num) (by norm_num) le_rfl (by linarith))
    (wl_mem _ _ (by norm_num) (by norm_num) le_rfl (by linarith))
    (wl_mem _ _ le_rfl (by norm_num) (by norm_num) (by linarith))
    (base_mem _ _ _ _ (by norm_num) (by linarith) (by linarith) le_rfl)
    (base_mem _ _ _ _ (by norm_num) (by linarith) (by linarith) le_rfl)
    (base_mem _ _ _ _ (by norm_num) (by linarith) (by linarith) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (pl.small _) (pl.small _) (by push_cast; linarith) hd
  rw [pl.base] at key; simpa using key

/-- **The right wall rests on the base**: `0 ≤ e_R`. -/
theorem wr_base (pl : Plc hW hs hτ δ) (hδ : 6 * δ < 1 / 40) : 0 ≤ pl.t .wr 1 := by
  have hd := pl.disj .wr .base (by simp)
  rw [wr_set, base_set] at hd
  have hH := H_ge hW
  have hT := Tb_ge (S := S) (n := n)
  have hWp := W_pos (S := S)
  have key := horiz_contact (y := 0) (x1 := (W S : ℚ) + 1) (x2 := (W S : ℚ) + 6)
    (a := ((W S : ℚ) + 7, 1)) (b := ((W S : ℚ) + 1, -1))
    (M := 8) (r := 1 / 40) (Pc'.wr (W S) (H n) (H_gt n)).convex
    (Pc'.base (W S) (Tb S n) W_pos Tb_pos).convex
    (wr_mem _ _ _ (by linarith) (by linarith) le_rfl (by linarith))
    (wr_mem _ _ _ (by linarith) (by linarith) le_rfl (by linarith))
    (wr_mem _ _ _ (by linarith) le_rfl (by norm_num) (by linarith))
    (base_mem _ _ _ _ (by linarith) (by linarith) (by linarith) le_rfl)
    (base_mem _ _ _ _ (by linarith) (by linarith) (by linarith) le_rfl)
    (base_mem _ _ _ _ (by linarith) (by linarith) (by linarith) (by norm_num))
    (by norm_num) (by norm_num) (by linarith)
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by norm_num, by norm_num⟩⟩
    (abs_le.2 ⟨by linarith, by linarith⟩)
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by norm_num, by norm_num⟩⟩
    (abs_le.2 ⟨by linarith, by linarith⟩)
    (by simp only; linarith) (by simp only; linarith)
    (pl.small _) (pl.small _) (by push_cast; linarith) hd
  rw [pl.base] at key; simpa using key

/-- **An unpaired row touches the left wall**: `l ≤ X(0, r)`. -/
theorem wl_row (pl : Plc hW hs hτ δ) {r : ℕ} (hr : r < H n) (hp : ¬ paired n r)
    (hδ : 6 * δ < 1 / 100) : pl.t .wl 0 ≤ pl.t (.cell (cc 0 r W_posN hr)) 0 := by
  have hd := pl.disj .wl (.cell (cc 0 r W_posN hr)) (by simp)
  rw [wl_set, cell_set] at hd
  have hg : (cg S n τ τ true 0 r).Good := cg_good hW hs W_posN hr (fun _ => hτ)
  have hxL : (cg S n τ τ true 0 r).xL = 0 := by
    rw [xL_of (h := fun h => hp h.1), Xq_zero]
  have hH := H_ge hW
  have hrH : (r : ℚ) + 1 ≤ H n := by exact_mod_cast hr
  have hr0 : (0 : ℚ) ≤ r := by positivity
  obtain ⟨xb1, xb2⟩ := cg_xR (out := true) (s := 0) (r := r) hW hs
  push_cast at xb1 xb2
  have r0 := cg_r0 (out := true) (s := 0) (r := r) hW hs
  have r1 := cg_r1 (out := true) (s := 0) (r := r) hW hs
  have l0 := cg_l0 (out := true) (s := 0) (r := r) hW hs
  have l1 := cg_l1 (out := true) (s := 0) (r := r) hW hs
  have h1B : qp (0, (r : ℚ) + 1 / 4) ∈ ((cg S n τ τ true 0 r).vl hg).set := by
    rw [← hxL]; exact CellG.pt_left hg (by linarith) (by linarith)
  have h2B : qp (0, (r : ℚ) + 3 / 4) ∈ ((cg S n τ τ true 0 r).vl hg).set := by
    rw [← hxL]; exact CellG.pt_left hg (by linarith) (by linarith)
  have h3B : qp ((cg S n τ τ true 0 r).xR, (r : ℚ) + 1 / 2) ∈ ((cg S n τ τ true 0 r).vl hg).set :=
    CellG.pt_right hg (by linarith) (by linarith)
  have hb1 : |(cg S n τ τ true 0 r).xR - 0| ≤ 8 ∧ |(r : ℚ) + 1 / 2 - (r + 1 / 4)| ≤ 8 :=
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have hb2 : |(r : ℚ) + 1 / 2 - (r + 3 / 4)| ≤ 8 := abs_le.2 ⟨by linarith, by linarith⟩
  have hDb : 4 * (1 / 100 : ℚ) * 8 ≤ ((r : ℚ) + 3 / 4 - (r + 1 / 4)) *
      ((cg S n τ τ true 0 r).xR - 0) := by nlinarith
  exact vert_contact (x := 0) (y1 := (r : ℚ) + 1 / 4) (y2 := (r : ℚ) + 3 / 4) (a := (-7, (r : ℚ)))
    (b := ((cg S n τ τ true 0 r).xR, (r : ℚ) + 1 / 2)) (M := 8) (r := 1 / 100)
    (Pc'.wl (H n) (H_gt n)).convex ((cg S n τ τ true 0 r).vl hg).convex
    (wl_side _ _ (by linarith) (by linarith)) (wl_side _ _ (by linarith) (by linarith))
    (wl_mem _ _ le_rfl (by norm_num) hr0 (by linarith)) h1B h2B h3B
    (by norm_num) (by norm_num) (by linarith)
    ⟨abs_le.2 ⟨by norm_num, by norm_num⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    (abs_le.2 ⟨by linarith, by linarith⟩) hb1 hb2 (by simp only; linarith) hDb
    (pl.small _) (pl.small _) (by push_cast; linarith) hd

/-- **An unpaired row touches the right wall**: `X(W - 1, r) ≤ r'`. -/
theorem wr_row (pl : Plc hW hs hτ δ) {s r : ℕ} (hsW : s + 1 = W S) (hr : r < H n)
    (hp : ¬ paired n r) (hδ : 6 * δ < 1 / 100) :
    pl.t (.cell (cc s r (by omega) hr)) 0 ≤ pl.t .wr 0 := by
  have hs' : s < W S := by omega
  have hd := pl.disj (.cell (cc s r hs' hr)) .wr (by simp)
  rw [wr_set, cell_set] at hd
  have hg : (cg S n τ τ true s r).Good := cg_good hW hs hs' hr (fun _ => hτ)
  have hxR : (cg S n τ τ true s r).xR = W S := by
    rw [xR_of (h := fun h => hp h.1), hsW, Xq_W]
  have hH := H_ge hW
  have hrH : (r : ℚ) + 1 ≤ H n := by exact_mod_cast hr
  have hr0 : (0 : ℚ) ≤ r := by positivity
  have hWs : (s : ℚ) + 1 = W S := by exact_mod_cast hsW
  obtain ⟨xa1, xa2⟩ := cg_xL (out := true) (s := s) (r := r) hW hs
  have r0 := cg_r0 (out := true) (s := s) (r := r) hW hs
  have r1 := cg_r1 (out := true) (s := s) (r := r) hW hs
  have l0 := cg_l0 (out := true) (s := s) (r := r) hW hs
  have l1 := cg_l1 (out := true) (s := s) (r := r) hW hs
  have h1A : qp ((W S : ℚ), (r : ℚ) + 1 / 4) ∈ ((cg S n τ τ true s r).vl hg).set := by
    rw [← hxR]; exact CellG.pt_right hg (by linarith) (by linarith)
  have h2A : qp ((W S : ℚ), (r : ℚ) + 3 / 4) ∈ ((cg S n τ τ true s r).vl hg).set := by
    rw [← hxR]; exact CellG.pt_right hg (by linarith) (by linarith)
  have h3A : qp ((cg S n τ τ true s r).xL, (r : ℚ) + 1 / 2) ∈ ((cg S n τ τ true s r).vl hg).set :=
    CellG.pt_left hg (by linarith) (by linarith)
  have ha1 : |(cg S n τ τ true s r).xL - W S| ≤ 8 ∧ |(r : ℚ) + 1 / 2 - (r + 1 / 4)| ≤ 8 :=
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have ha2 : |(r : ℚ) + 1 / 2 - (r + 3 / 4)| ≤ 8 := abs_le.2 ⟨by linarith, by linarith⟩
  have hDa : 4 * (1 / 100 : ℚ) * 8 ≤ ((r : ℚ) + 3 / 4 - (r + 1 / 4)) *
      ((W S : ℚ) - (cg S n τ τ true s r).xL) := by nlinarith
  exact vert_contact (x := (W S : ℚ)) (y1 := (r : ℚ) + 1 / 4) (y2 := (r : ℚ) + 3 / 4)
    (a := ((cg S n τ τ true s r).xL, (r : ℚ) + 1 / 2)) (b := ((W S : ℚ) + 7, (r : ℚ)))
    (M := 8) (r := 1 / 100)
    ((cg S n τ τ true s r).vl hg).convex (Pc'.wr (W S) (H n) (H_gt n)).convex
    h1A h2A h3A (wr_side _ _ _ (by linarith) (by linarith)) (wr_side _ _ _ (by linarith) (by linarith))
    (wr_mem _ _ _ (by linarith) le_rfl hr0 (by linarith))
    (by norm_num) (by norm_num) (by linarith) ha1 ha2
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    (abs_le.2 ⟨by linarith, by linarith⟩) hDa (by simp only; linarith)
    (pl.small _) (pl.small _) (by push_cast; linarith) hd

end Plc

end Hull.Cham.Lay
