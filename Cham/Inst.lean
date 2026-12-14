import Cham.Pieces

/-!
# The pieces of the output and of the zero tiling

Both families are indexed by the pieces `Pc (tmpl S n)` of the zero tiling. The output is at
scale `τ > 0` with clearance `hc = τ`; its top pieces carry the nominal tips on the curve
`f(x) = τ x (W - x)`, and its grid cells carry roofs over the posts and vertical outputs.
-/

namespace Hull.Cham.Lay

open Sig Matrix Set

variable {S : Sys} {n : ℕ}

/-- The curve of the nominal tips, above height `H`. -/
def fq (S : Sys) (τ x : ℚ) : ℚ := τ * x * (W S - x)

/-- The tip of the top piece `jt` relative to height `H`: on the chord of `f` for `P`
(`jt` even), on `f` for `Q`. -/
def tipT (S : Sys) (τ : ℚ) (jt : ℕ) : ℚ × ℚ :=
  if jt % 2 = 0 then
    (post (triBlock S jt) + dd,
      fq S τ (post (triBlock S jt)) + τ * (W S - 2 * post (triBlock S jt) - DD) * dd)
  else (post (triBlock S jt) + DD, fq S τ (post (triBlock S jt) + DD))

theorem tipT_fst (τ : ℚ) (jt : ℕ) : (tipT S τ jt).1 = triSeam S jt := by
  unfold tipT triSeam post dd DD
  split_ifs <;> push_cast <;> ring

theorem triBlock_lt {jt : ℕ} (hj : jt < nT S) : 12 * triBlock S jt + 9 ≤ W S := by
  have := tri_lt hj
  unfold triSeam at this
  unfold W
  rw [nB_eq]
  unfold triBlock nT at *
  omega

theorem tipT_snd {τ : ℚ} (hτ : 0 ≤ τ) {jt : ℕ} (hj : jt < nT S) :
    0 ≤ (tipT S τ jt).2 ∧ (tipT S τ jt).2 ≤ τ * (W S) ^ 2 := by
  have hb := triBlock_lt (S := S) hj
  have hb' : (12 : ℚ) * triBlock S jt + 9 ≤ W S := by exact_mod_cast hb
  have hp0 : (0 : ℚ) ≤ triBlock S jt := by positivity
  have hW0 : (0 : ℚ) ≤ W S := by positivity
  unfold tipT fq post dd DD
  split_ifs <;> dsimp only
  · constructor
    · have e : τ * (1 / 2 + 12 * ↑(triBlock S jt)) * (↑(W S) - (1 / 2 + 12 * ↑(triBlock S jt))) +
          τ * (↑(W S) - 2 * (1 / 2 + 12 * ↑(triBlock S jt)) - 15 / 2) * (7 / 2) =
          τ * ((8 / 15) * ((1 / 2 + 12 * ↑(triBlock S jt)) * (↑(W S) - (1 / 2 + 12 * ↑(triBlock S jt)))) +
            (7 / 15) * ((1 / 2 + 12 * ↑(triBlock S jt) + 15 / 2) *
              (↑(W S) - (1 / 2 + 12 * ↑(triBlock S jt) + 15 / 2)))) := by ring
      rw [e]
      apply mul_nonneg hτ
      have : (0 : ℚ) ≤ (1 / 2 + 12 * ↑(triBlock S jt)) * (↑(W S) - (1 / 2 + 12 * ↑(triBlock S jt))) :=
        mul_nonneg (by linarith) (by linarith)
      have : (0 : ℚ) ≤ (1 / 2 + 12 * ↑(triBlock S jt) + 15 / 2) *
          (↑(W S) - (1 / 2 + 12 * ↑(triBlock S jt) + 15 / 2)) := mul_nonneg (by linarith) (by linarith)
      linarith
    · have : (1 / 2 + 12 * (triBlock S jt : ℚ)) * (W S - (1 / 2 + 12 * ↑(triBlock S jt))) +
          (W S - 2 * (1 / 2 + 12 * ↑(triBlock S jt)) - 15 / 2) * (7 / 2) ≤ (W S) ^ 2 := by
        nlinarith
      nlinarith
  · constructor
    · apply mul_nonneg (mul_nonneg hτ (by linarith)) (by linarith)
    · have : (1 / 2 + 12 * (triBlock S jt : ℚ) + 15 / 2) *
          (W S - (1 / 2 + 12 * ↑(triBlock S jt) + 15 / 2)) ≤ (W S) ^ 2 := by nlinarith
      nlinarith

/-! ## Basic facts -/

theorem Tb_pos : (0 : ℚ) < Tb S n := by unfold Tb; have := W_pos (S := S); positivity

theorem H_gt (n : ℕ) : (1 : ℚ) < H n := by
  have : 4 ≤ H n := by unfold H; omega
  exact_mod_cast (by omega : 1 < H n)

theorem aL_pos (hW : WF S n) {a : ℕ} (ha : a < n) : 0 < aL S n a := by
  have := aL_mem hW ha; have := alpha_pos (S := S); linarith

theorem aR_pos (hW : WF S n) {a : ℕ} (ha : a < n) : 0 < aR S n a := by
  have := aR_mem hW ha; have := alpha_pos (S := S); linarith

theorem gOf_pos (jt : ℕ) : 0 < gOf S jt := by have := gOf_gt (S := S) jt; linarith

theorem cellW (k : Cell (tmpl S n).D) : (k 0 : ℕ) < W S := (k 0).2

theorem cellH (k : Cell (tmpl S n).D) : (k 1 : ℕ) < H n := (k 1).2

/-- The top cut is wider than the offset of the seam from the tip. -/
theorem top_tip_x (hW : WF S n) {τ : ℚ} (hτ : τ ≤ 1 / 10) {jt : ℕ} (hj : jt < nT S) :
    Xq S n (H n - 1) (triSeam S jt) - (1 / 5 - τ) / gOf S jt < triSeam S jt ∧
      (triSeam S jt : ℚ) < Xq S n (H n - 1) (triSeam S jt) + (1 / 5 - τ) / gOf S jt := by
  have hW2 : 2 ≤ W S := by have := W_ge hW; omega
  have hx := abs_le.1 (nearX_q (S := S) (n := n) (H n - 1) (triSeam S jt) hW2)
  have hβ := βq_le hW
  have g1 := gOf_gt (S := S) jt
  have g2 := gOf_lt hj
  have he : 1 / 13 < (1 / 5 - τ) / gOf S jt := by
    rw [lt_div_iff₀ (by linarith)]; nlinarith
  constructor <;> linarith [hx.1, hx.2]

/-! ## The pieces -/

variable (hW : WF S n) {τ : ℚ} (hs : Sm S τ τ) (hτ : 0 < τ)

/-- **The output pieces.** -/
noncomputable def outV : Pc (tmpl S n) → VL
  | .base => Pc'.base (W S) (Tb S n) W_pos Tb_pos
  | .wl => Pc'.wl (H n) (H_gt n)
  | .wr => Pc'.wr (W S) (H n) (H_gt n)
  | .cell k => (cg S n τ τ true (k 0) (k 1)).vl (cg_good hW hs (cellW k) (cellH k) (fun _ => hτ))
  | .ancL i => Pc'.ancL (Yt S n τ (3 * i + 3) 0) (aL S n i) (aL_pos hW i.2)
  | .ancR i => Pc'.ancR (W S) (Yt S n τ (3 * i + 3) (W S - 1)) (aR S n i) (aR_pos hW i.2)
  | .top j => Pc'.top (Xq S n (H n - 1) (triSeam S j)) (H n) ((1 / 5 - τ) / gOf S j) τ
      (some ((tipT S τ j).1, H n + (tipT S τ j).2))
      (div_pos (by have := hs.τκ.trans κ_le'; linarith) (gOf_pos _))
      (by have := hs.τκ.trans κ_le'; linarith)
      (by
        intro t ht
        cases ht
        have hj : (j : ℕ) < nT S := j.2
        obtain ⟨h1, h2⟩ := top_tip_x (τ := τ) hW (by have := hs.τκ.trans κ_le'; linarith) hj
        refine ⟨by rw [tipT_fst]; exact h1, by rw [tipT_fst]; exact h2, ?_⟩
        have := (tipT_snd hτ.le hj).1
        dsimp only; linarith)

theorem sm_zero : Sm S 0 0 := ⟨le_rfl, κ_pos.le, le_rfl, κ_pos.le⟩

/-- **The pieces of the zero tiling.** -/
noncomputable def tmplV : Pc (tmpl S n) → VL
  | .base => Pc'.base (W S) (Tb S n) W_pos Tb_pos
  | .wl => Pc'.wl (H n) (H_gt n)
  | .wr => Pc'.wr (W S) (H n) (H_gt n)
  | .cell k => (cg S n 0 0 false (k 0) (k 1)).vl (cg_good hW sm_zero (cellW k) (cellH k)
      (fun h => by cases h))
  | .ancL i => Pc'.ancL (Yq S n (lam0 S n) (3 * i + 3) 0) (aL S n i) (aL_pos hW i.2)
  | .ancR i => Pc'.ancR (W S) (Yq S n (lam0 S n) (3 * i + 3) (W S - 1)) (aR S n i) (aR_pos hW i.2)
  | .top j => Pc'.top (Xq S n (H n - 1) (triSeam S j)) (H n) ((1 / 5 - 0) / gOf S j) 0 none
      (div_pos (by norm_num) (gOf_pos _)) (by norm_num) (fun _ h => by cases h)

/-- **The zero tiling is the convex hull of its vertex lists.** -/
theorem hSet_L0 (k : Pc (tmpl S n)) : HSet ((tmpl S n).L0 k) = (tmplV hW k).set := by
  cases k with
  | base =>
    have := Pc'.hSet_base (W S) (Tb S n) W_pos Tb_pos
    simp only [Rat.cast_natCast] at this
    exact this
  | wl =>
    have := Pc'.hSet_wl (H n : ℚ) (H_gt n)
    simp only [Rat.cast_natCast] at this
    exact this
  | wr =>
    have := Pc'.hSet_wr (W S : ℚ) (H n : ℚ) (H_gt n)
    simp only [Rat.cast_natCast] at this
    exact this
  | cell k =>
    show HSet ((tmpl S n).cell (k 0) (k 1)) = _
    rw [tmpl_cell hW (cellW k) (cellH k)]
    exact CellG.hSet_vl (cg_good hW sm_zero (cellW k) (cellH k) (fun h => by cases h))
  | ancL i =>
    exact Pc'.hSet_ancL _ _ (aL_pos hW i.2)
  | ancR i =>
    have := Pc'.hSet_ancR (W S : ℚ) (Yq S n (lam0 S n) (3 * i + 3) (W S - 1)) (aR S n i)
      (aR_pos hW i.2)
    simp only [Rat.cast_natCast] at this
    exact this
  | top j =>
    have hg := gOf_pos (S := S) j
    have := Pc'.hSet_top (Xq S n (H n - 1) (triSeam S j)) (H n : ℚ) (gOf S j) ((1 / 5 - 0) / gOf S j)
      (by field_simp; ring) (div_pos (by norm_num) hg) (by norm_num) (fun _ h => by cases h)
    simp only [Rat.cast_natCast] at this
    exact this

end Hull.Cham.Lay
