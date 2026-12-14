import Per.LayCut
import Per.POut

/-!
# The nominal roof of the perimeter layout

Numeric bounds on the frame and the nominal roof of `sec:alsframe` (`../paper/sec-length.tex`), as
defined in `Per/Lay.lean`.

* **Slopes.** `slope t = 4 t (1 - t²) / (1 - 6 t² + t⁴)` is odd, and for `|t| ≤ 1/10` it is within
  `22 |t|³` of `4 t` (`abs_slope_sub_le`) and strictly increasing (`slope_lt_slope`, from
  `slope t - slope s = 4 (t - s) (1 + t s) ((1 + t s)² - (t - s)²) / (q(t) q(s))`). Hence
  `a₀ = slope (21 p / 80)` and `b₀ = slope (p / 4)` are within `p³` of `21 p / 20` and `p`.
* **Roof parameters.** `tIn` is nonincreasing and `|tIn D j| ≤ 2 #cuts σ + j D / 4`
  (`GSys.tIn_succ_le`, `GSys.abs_tIn_le`).
* **Hypotheses** `RoofPar`: `0 < p`, `N p ≤ 1/1000`, `0 ≤ D`, `(m + 1) D ≤ p / 1000`, `0 ≤ σ`,
  `(#cuts + 1) σ ≤ D`, the scales `γB j ≥ 1`, `#cuts ≤ m`, and the top seams within `1/100` of the
  integers (`seam`; it follows from `PLay.OK`, `seam_of_ok`). Under them:
  - the roof parameters of the blocks `j ≤ m` are at most `2 (m + 1) D ≤ p / 500` and their
    slopes at most `10 (m + 1) D ≤ p / 100` in absolute value;
  - the corner abscissae satisfy `12 j + 6 < xC j < 12 j + 8`, so `1/2 < xC j`,
    `xC j + 1/2 ≤ xC (j + 1)` and `xC j ≤ N - 1` for `j < m`;
  - `|gC j| ≤ 10 (m + 1) D N ≤ N p / 100` for `j < m`, the same for `gPost`, and `J` is within
    `N p / 100 + p³` of `-p / 4` (the `_D` lemmas keep the factor `10 (m + 1) D N`, which is small
    against `p` when `N (m + 1) D` is);
  - the frame width closes the chain, `a₀ (wF - A + 1/2) + J = b₀ (wF - N)` (`RoofPar.wF_close`),
    `7 N < wF < 12 N` and `5 N p ≤ h₀ ≤ 20 N p`; all heights `h₀ + gC j` (`j < m`), `h₀ + gPost`,
    `h₀ + J` are positive;
  - the tips of the layout `G.play P` lie above the rim over the inside of their top cells
    (`RoofPar.tipX`, the condition `tipX` of `PLay.OutOK`), and the cut corners are above the rim
    (`RoofPar.hcut_pos`);
  - the extra vertex `(xb, hb)` of the bottom pocket, where the rays of slopes `a₀` and `-b₀` from
    the two ends meet (`RoofPar.hb_eq`), has `xb = (b₀ N + a₀ / 2 + J) / (a₀ + b₀)`
    (`RoofPar.xb_eq`), `0 < xb < A` and `0 < hb` (`RoofPar.xb_pos`, `RoofPar.xb_lt`,
    `RoofPar.hb_pos`).
-/

namespace Hull.Per

/-! ## The slope of a roof direction -/

/-- `slope 0 = 0`. -/
theorem slope_zero : slope 0 = 0 := by simp [slope, eds]

/-- The slope is odd. -/
theorem slope_neg (t : ℚ) : slope (-t) = -slope t := by
  unfold slope eds edc; ring

/-- `t² ≤ 1/100` for `|t| ≤ 1/10`. -/
theorem sq_le_of_abs_le_tenth {t : ℚ} (ht : |t| ≤ 1 / 10) : t ^ 2 ≤ 1 / 100 := by
  rw [← sq_abs]; nlinarith [abs_nonneg t]

/-- The denominator `1 - 6 t² + t⁴` of the slope is at least `47/50` for `|t| ≤ 1/10`. -/
theorem slope_den_ge {t : ℚ} (ht : |t| ≤ 1 / 10) : 47 / 50 ≤ 1 - 6 * t ^ 2 + t ^ 4 := by
  have h2 := sq_le_of_abs_le_tenth ht
  nlinarith [sq_nonneg (t ^ 2)]

/-- The slope as a rational function: `slope t = 4 t (1 - t²) / (1 - 6 t² + t⁴)`. -/
theorem slope_eq (t : ℚ) : slope t = 4 * t * (1 - t ^ 2) / (1 - 6 * t ^ 2 + t ^ 4) := by
  have h1 : (1 + t ^ 2) ^ 2 ≠ 0 := by positivity
  unfold slope eds edc
  rw [div_div_div_cancel_right₀ h1]

/-- `slope t - 4 t = 4 t³ (5 - t²) / (1 - 6 t² + t⁴)` for `|t| ≤ 1/10`. -/
theorem slope_sub_four {t : ℚ} (ht : |t| ≤ 1 / 10) :
    slope t - 4 * t = 4 * t ^ 3 * (5 - t ^ 2) / (1 - 6 * t ^ 2 + t ^ 4) := by
  have hq : (1 - 6 * t ^ 2 + t ^ 4) ≠ 0 := by linarith [slope_den_ge ht]
  rw [slope_eq, eq_div_iff hq, sub_mul, div_mul_cancel₀ _ hq]
  ring

/-- **The slope is within `22 |t|³` of `4 t`** for `|t| ≤ 1/10`. -/
theorem abs_slope_sub_le {t : ℚ} (ht : |t| ≤ 1 / 10) : |slope t - 4 * t| ≤ 22 * |t| ^ 3 := by
  have hq := slope_den_ge ht
  have h2 := sq_le_of_abs_le_tenth ht
  have hq0 : (0 : ℚ) < 1 - 6 * t ^ 2 + t ^ 4 := by linarith
  rw [slope_sub_four ht, abs_div, abs_of_pos hq0, div_le_iff₀ hq0]
  have he : |4 * t ^ 3 * (5 - t ^ 2)| = |t| ^ 3 * (4 * (5 - t ^ 2)) := by
    rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℚ) < 4),
      abs_of_pos (by linarith : (0 : ℚ) < 5 - t ^ 2)]
    ring
  rw [he]
  have key : 4 * (5 - t ^ 2) ≤ 22 * (1 - 6 * t ^ 2 + t ^ 4) := by nlinarith [sq_nonneg (t ^ 2)]
  have h3 : 0 ≤ |t| ^ 3 := pow_nonneg (abs_nonneg t) 3
  nlinarith [mul_le_mul_of_nonneg_left key h3]

/-- `|slope t| ≤ 5 |t|` for `|t| ≤ 1/10`. -/
theorem abs_slope_le {t : ℚ} (ht : |t| ≤ 1 / 10) : |slope t| ≤ 5 * |t| := by
  have h := abs_slope_sub_le ht
  have h0 := abs_nonneg t
  have h3 : 22 * |t| ^ 3 ≤ |t| := by
    have : |t| ^ 2 ≤ 1 / 100 := by nlinarith
    nlinarith
  have h4 : |slope t| ≤ |slope t - 4 * t| + |4 * t| := by
    have := abs_add_le (slope t - 4 * t) (4 * t)
    rwa [sub_add_cancel] at this
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℚ) < 4)] at h4
  linarith

/-- The difference of two slopes:
`slope t - slope s = 4 (t - s) (1 + t s) ((1 + t s)² - (t - s)²) / (q(t) q(s))`. -/
theorem slope_sub_slope {s t : ℚ} (hs : |s| ≤ 1 / 10) (ht : |t| ≤ 1 / 10) :
    slope t - slope s = 4 * (t - s) * (1 + t * s) * ((1 + t * s) ^ 2 - (t - s) ^ 2) /
      ((1 - 6 * t ^ 2 + t ^ 4) * (1 - 6 * s ^ 2 + s ^ 4)) := by
  have hqt : (1 - 6 * t ^ 2 + t ^ 4) ≠ 0 := by linarith [slope_den_ge ht]
  have hqs : (1 - 6 * s ^ 2 + s ^ 4) ≠ 0 := by linarith [slope_den_ge hs]
  rw [slope_eq, slope_eq, div_sub_div _ _ hqt hqs]
  congr 1
  ring

/-- **The slope is strictly increasing on `[-1/10, 1/10]`.** -/
theorem slope_lt_slope {s t : ℚ} (hs : |s| ≤ 1 / 10) (ht : |t| ≤ 1 / 10) (hst : s < t) :
    slope s < slope t := by
  have hqt := slope_den_ge ht
  have hqs := slope_den_ge hs
  have hts : |t * s| ≤ 1 / 100 := by
    rw [abs_mul]; nlinarith [abs_nonneg t, abs_nonneg s]
  have h1 : 99 / 100 ≤ 1 + t * s := by linarith [(abs_le.1 hts).1]
  have hd : |t - s| ≤ 1 / 5 := (abs_sub _ _).trans (by linarith)
  have hd2 : (t - s) ^ 2 ≤ 1 / 25 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (t - s)]
  have h2 : 0 < (1 + t * s) ^ 2 - (t - s) ^ 2 := by nlinarith
  have hpos : 0 < slope t - slope s := by
    rw [slope_sub_slope hs ht]
    apply div_pos
    · have : 0 < t - s := by linarith
      positivity
    · positivity
  linarith

/-- The slope is monotone on `[-1/10, 1/10]`. -/
theorem slope_le_slope {s t : ℚ} (hs : |s| ≤ 1 / 10) (ht : |t| ≤ 1 / 10) (hst : s ≤ t) :
    slope s ≤ slope t := by
  rcases hst.lt_or_eq with h | rfl
  · exact (slope_lt_slope hs ht h).le
  · exact le_rfl

/-- The slope is strictly increasing on `[-1/10, 1/10]`. -/
theorem slope_strictMonoOn : StrictMonoOn slope (Set.Icc (-(1 / 10)) (1 / 10)) :=
  fun _ hs _ ht hst => slope_lt_slope (abs_le.2 hs) (abs_le.2 ht) hst

/-- A slope `slope (k p)` with `|k| ≤ 1/3` and `0 ≤ p ≤ 1/10` is within `p³` of `4 k p`. -/
theorem abs_slope_mul_sub_le {k p : ℚ} (hk : |k| ≤ 1 / 3) (hp0 : 0 ≤ p) (hp : p ≤ 1 / 10) :
    |slope (k * p) - 4 * (k * p)| ≤ p ^ 3 := by
  have hkp : |k * p| ≤ 1 / 10 := by
    rw [abs_mul, abs_of_nonneg hp0]; nlinarith [abs_nonneg k]
  refine (abs_slope_sub_le hkp).trans ?_
  rw [abs_mul, abs_of_nonneg hp0, mul_pow]
  have : |k| ^ 3 ≤ (1 / 3) ^ 3 := pow_le_pow_left₀ (abs_nonneg k) hk 3
  have hp3 : 0 ≤ p ^ 3 := by positivity
  nlinarith

/-! ## The roof parameters -/

/-- Tangent subtraction of `σ ≥ 0` does not increase the parameter: `cutT σ (c + 1) ≤ cutT σ c`
when `(c + 1) σ ≤ 1/2`. -/
theorem cutT_succ_le {σ : ℚ} (hσ : 0 ≤ σ) {c : ℕ} (hc : ((c : ℚ) + 1) * σ ≤ 1 / 2) :
    cutT σ (c + 1) ≤ cutT σ c := by
  have hc0 : (0 : ℚ) ≤ c := Nat.cast_nonneg c
  have hcσ : (c : ℚ) * σ ≤ 1 / 2 := by nlinarith
  obtain ⟨h0, h1⟩ := cutT_bounds hσ hcσ
  have hσ1 : σ ≤ 1 / 2 := by nlinarith
  have hx : -(1 / 2) ≤ cutT σ c * σ := by nlinarith
  have hpos : 0 < 1 + cutT σ c * σ := by linarith
  show (cutT σ c - σ) / (1 + cutT σ c * σ) ≤ cutT σ c
  rw [div_le_iff₀ hpos]
  nlinarith [mul_nonneg (sq_nonneg (cutT σ c)) hσ]

namespace GSys

variable (G : GSys)

/-- The roof parameter entering the first block is `0`. -/
theorem tIn_zero (D : ℚ) : G.tIn D 0 = 0 := rfl

/-- After a cut block the roof parameter is that of the cuts. -/
theorem tIn_succ_of_lt (D : ℚ) {j : ℕ} (hj : j < G.cuts.length) :
    G.tIn D (j + 1) = cutT G.σ (j + 1) := by
  rw [tIn, if_pos hj]

/-- After a test or unused block the roof parameter drops by `D / (4 γB j)`. -/
theorem tIn_succ_of_le (D : ℚ) {j : ℕ} (hj : G.cuts.length ≤ j) :
    G.tIn D (j + 1) = G.tIn D j - D / (4 * G.γB j) := by
  rw [tIn, if_neg (by omega)]

/-- Up to the last cut the roof parameter is that of the cuts. -/
theorem tIn_of_le (D : ℚ) {j : ℕ} (hj : j ≤ G.cuts.length) : G.tIn D j = cutT G.σ j := by
  cases j with
  | zero => rfl
  | succ j => exact G.tIn_succ_of_lt D (by omega)

variable {G}

/-- **The roof parameter is nonincreasing** from block to block. -/
theorem tIn_succ_le {D : ℚ} (hσ : 0 ≤ G.σ) (hcσ : (G.cuts.length : ℚ) * G.σ ≤ 1 / 2)
    (hD : 0 ≤ D) (hγ : ∀ j, 1 ≤ G.γB j) (j : ℕ) : G.tIn D (j + 1) ≤ G.tIn D j := by
  by_cases hj : j < G.cuts.length
  · rw [G.tIn_succ_of_lt D hj, G.tIn_of_le D hj.le]
    apply cutT_succ_le hσ
    have : (j : ℚ) + 1 ≤ G.cuts.length := by exact_mod_cast hj
    nlinarith
  · rw [G.tIn_succ_of_le D (by omega)]
    have : 0 ≤ D / (4 * G.γB j) := div_nonneg hD (by linarith [hγ j])
    linarith

/-- The roof parameter is antitone. -/
theorem tIn_antitone {D : ℚ} (hσ : 0 ≤ G.σ) (hcσ : (G.cuts.length : ℚ) * G.σ ≤ 1 / 2)
    (hD : 0 ≤ D) (hγ : ∀ j, 1 ≤ G.γB j) : Antitone (G.tIn D) :=
  antitone_nat_of_succ_le (tIn_succ_le hσ hcσ hD hγ)

/-- **The roof parameter entering block `j`** is at most `2 #cuts σ + j D / 4` in absolute
value. -/
theorem abs_tIn_le {D : ℚ} (hσ : 0 ≤ G.σ) (hcσ : (G.cuts.length : ℚ) * G.σ ≤ 1 / 2)
    (hD : 0 ≤ D) (hγ : ∀ j, 1 ≤ G.γB j) :
    ∀ j : ℕ, |G.tIn D j| ≤ 2 * G.cuts.length * G.σ + j * D / 4
  | 0 => by
    rw [tIn_zero, abs_zero]; push_cast
    have : (0 : ℚ) ≤ G.cuts.length := Nat.cast_nonneg _
    nlinarith
  | j + 1 => by
    have hj0 : (0 : ℚ) ≤ j := Nat.cast_nonneg j
    by_cases hj : j < G.cuts.length
    · rw [G.tIn_succ_of_lt D hj]
      have hjc : (j : ℚ) + 1 ≤ G.cuts.length := by exact_mod_cast hj
      have h := abs_cutT_le hσ (c := j + 1) (by push_cast; nlinarith)
      push_cast at h ⊢
      nlinarith
    · rw [G.tIn_succ_of_le D (by omega)]
      have ih := abs_tIn_le hσ hcσ hD hγ j
      have hγj := hγ j
      have h1 : 0 ≤ D / (4 * G.γB j) := div_nonneg hD (by linarith)
      have h2 : D / (4 * G.γB j) ≤ D / 4 :=
        div_le_div_of_nonneg_left hD (by norm_num) (by linarith)
      have h3 : |G.tIn D j - D / (4 * G.γB j)| ≤ |G.tIn D j| + D / (4 * G.γB j) := by
        have := abs_sub (G.tIn D j) (D / (4 * G.γB j))
        rwa [abs_of_nonneg h1] at this
      push_cast
      linarith

end GSys

/-! ## The corner heights for bounded slopes -/

namespace GSys

/-- If the slopes of the blocks `i ≤ j` are at most `S` in absolute value and the corner abscissae
increase from `xC 0 ≥ 1/2`, then the corner of block `j` is at most `S (xC j - 1/2)` away from the
height of the first post. -/
theorem abs_gC_le_of (G : GSys) (P : LPar) {S : ℚ} (hmono : ∀ i, G.xC P i ≤ G.xC P (i + 1))
    (h0 : 1 / 2 ≤ G.xC P 0) :
    ∀ j, (∀ i, i ≤ j → |slope (G.tIn P.D i)| ≤ S) → |G.gC P j| ≤ S * (G.xC P j - 1 / 2)
  | 0, hS => by
    rw [GSys.gC, abs_mul, abs_of_nonneg (by linarith : (0 : ℚ) ≤ G.xC P 0 - 1 / 2)]
    exact mul_le_mul_of_nonneg_right (hS 0 le_rfl) (by linarith)
  | j + 1, hS => by
    have ih := abs_gC_le_of G P hmono h0 j (fun i hi => hS i (by omega))
    rw [GSys.gC]
    have hd : 0 ≤ G.xC P (j + 1) - G.xC P j := by linarith [hmono j]
    have h1 := abs_add_le (G.gC P j) (slope (G.tIn P.D (j + 1)) * (G.xC P (j + 1) - G.xC P j))
    rw [abs_mul, abs_of_nonneg hd] at h1
    have h2 := mul_le_mul_of_nonneg_right (hS (j + 1) le_rfl) hd
    linarith

variable (G : GSys) (P : LPar)

/-- The abscissa of the extra vertex of the bottom pocket: the rays of slopes `a₀` and `-b₀` from
the two ends of the chain, `(A - w, 0)` and `(w, 0)`, meet over `xb`. -/
def xb : ℚ := (P.a₀ * P.A - (P.a₀ - P.b₀) * G.wF P) / (P.a₀ + P.b₀)

/-- The height of the extra vertex of the bottom pocket. -/
def hb : ℚ := P.a₀ * (G.xb P + G.wF P - P.A)

end GSys

/-! ## The hypotheses -/

namespace LPar

/-- The side of the grid is at least `6`. -/
theorem N_ge_six (P : LPar) : 6 ≤ P.N := by unfold LPar.N; omega

/-- `N = 12 m + 6` in `ℚ`. -/
theorem N_cast (P : LPar) : (P.N : ℚ) = 12 * P.m + 6 := by unfold LPar.N; push_cast; ring

/-- `6 ≤ N` in `ℚ`. -/
theorem six_le_N (P : LPar) : (6 : ℚ) ≤ P.N := by exact_mod_cast P.N_ge_six

end LPar

/-- **The numeric hypotheses on the nominal roof.** The roof scale `p` is positive with
`N p ≤ 1/1000`; the turn `D ≥ 0` of an ordinary block satisfies `(m + 1) D ≤ p / 1000`; the cut
parameter `σ ≥ 0` satisfies `(#cuts + 1) σ ≤ D`; the scales of the blocks are at least `1`; the
cuts fit in the `m` blocks; and the top seams are within `1/100` of the integers (`seam_of_ok`). -/
structure RoofPar (G : GSys) (P : LPar) : Prop where
  p0 : 0 < P.p
  pN : (P.N : ℚ) * P.p ≤ 1 / 1000
  D0 : 0 ≤ P.D
  mD : ((P.m : ℚ) + 1) * P.D ≤ P.p / 1000
  σ0 : 0 ≤ G.σ
  σD : ((G.cuts.length : ℚ) + 1) * G.σ ≤ P.D
  γ1 : ∀ j, 1 ≤ G.γB j
  cuts : G.cuts.length ≤ P.m
  seam : ∀ s, s ≤ P.N → |P.xq (P.N - 1) s - s| ≤ 1 / 100

/-- The seams of the layout are those of the parameters. -/
theorem GSys.play_Xq (G : GSys) (P : LPar) (r s : ℕ) : (G.play P).Xq r s = P.xq r s := rfl

/-- The top seams of the layout. -/
theorem GSys.play_XTq (G : GSys) (P : LPar) (s : ℕ) : (G.play P).XTq s = P.xq (P.N - 1) s := rfl

/-- The seam hypothesis of `RoofPar` follows from the numeric conditions `PLay.OK` of the layout
(`PLay.OK.nearXq`). -/
theorem seam_of_ok {G : GSys} {P : LPar} {η ρ M gm δ wm κ : ℚ}
    (hok : (G.play P).OK η ρ M gm δ wm κ) :
    ∀ s, s ≤ P.N → |P.xq (P.N - 1) s - s| ≤ 1 / 100 := by
  intro s hs
  obtain ⟨h1, h2⟩ := hok.nearXq ((G.play P).N - 1) (s := s) hs
  have e : (G.play P).N = P.N := rfl
  rw [GSys.play_Xq, e] at h1 h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

namespace RoofPar

variable {G : GSys} {P : LPar} (h : RoofPar G P)
include h

/-! ### Elementary consequences -/

/-- `0 < N p`. -/
theorem Np0 : 0 < (P.N : ℚ) * P.p := mul_pos (by linarith [P.six_le_N]) h.p0

/-- `6 p ≤ N p`. -/
theorem six_p_le : 6 * P.p ≤ (P.N : ℚ) * P.p :=
  mul_le_mul_of_nonneg_right P.six_le_N h.p0.le

/-- `p ≤ 1/6000`. -/
theorem p_le : P.p ≤ 1 / 6000 := by linarith [h.six_p_le, h.pN]

/-- `p³ ≤ p / 10⁷`. -/
theorem p3_le : P.p ^ 3 ≤ P.p / 10 ^ 7 := by
  have h0 := h.p0
  have h1 := h.p_le
  have : P.p ^ 2 ≤ 1 / 10 ^ 7 := by nlinarith
  nlinarith

/-- `D ≤ p / 1000`. -/
theorem D_le : P.D ≤ P.p / 1000 := by
  have hm : (0 : ℚ) ≤ P.m := Nat.cast_nonneg _
  nlinarith [h.mD, h.D0]

/-- `#cuts σ ≤ D`. -/
theorem cσ_le : (G.cuts.length : ℚ) * G.σ ≤ P.D := by nlinarith [h.σD, h.σ0]

/-- `#cuts σ ≤ 1/2`. -/
theorem cσ_half : (G.cuts.length : ℚ) * G.σ ≤ 1 / 2 := by
  linarith [h.cσ_le, h.D_le, h.p_le]

/-! ### The roof parameters and their slopes -/

/-- The roof parameters of the blocks `j ≤ m` are at most `2 (m + 1) D` in absolute value. -/
theorem abs_tIn_le_D {j : ℕ} (hj : j ≤ P.m) : |G.tIn P.D j| ≤ 2 * ((P.m : ℚ) + 1) * P.D := by
  have h1 := GSys.abs_tIn_le h.σ0 h.cσ_half h.D0 h.γ1 j
  have hjm : (j : ℚ) ≤ P.m := by exact_mod_cast hj
  have h2 : (j : ℚ) * P.D ≤ P.m * P.D := mul_le_mul_of_nonneg_right hjm h.D0
  have h3 := h.cσ_le
  have h5 : 0 ≤ (P.m : ℚ) * P.D := mul_nonneg (Nat.cast_nonneg _) h.D0
  linarith

/-- The roof parameters of the blocks `j ≤ m` are at most `p / 500` in absolute value. -/
theorem abs_tIn_le {j : ℕ} (hj : j ≤ P.m) : |G.tIn P.D j| ≤ P.p / 500 := by
  have := h.abs_tIn_le_D hj
  have := h.mD
  linarith

/-- The slopes of the roof over the blocks `j ≤ m` are at most `10 (m + 1) D` in absolute
value. -/
theorem abs_slope_tIn_le_D {j : ℕ} (hj : j ≤ P.m) :
    |slope (G.tIn P.D j)| ≤ 10 * ((P.m : ℚ) + 1) * P.D := by
  have h1 := h.abs_tIn_le_D hj
  have h2 := abs_slope_le (t := G.tIn P.D j) (by linarith [h.abs_tIn_le hj, h.p_le])
  linarith

/-- The slopes of the roof over the blocks `j ≤ m` are at most `p / 100` in absolute value. -/
theorem abs_slope_tIn_le {j : ℕ} (hj : j ≤ P.m) : |slope (G.tIn P.D j)| ≤ P.p / 100 := by
  have := h.abs_slope_tIn_le_D hj
  have := h.mD
  linarith

/-! ### The corner abscissae -/

/-- The top seams are within `1/100` of the integers. -/
theorem seam_near {s : ℕ} (hs : s ≤ P.N) :
    (s : ℚ) - 1 / 100 ≤ P.xq (P.N - 1) s ∧ P.xq (P.N - 1) s ≤ s + 1 / 100 := by
  have := abs_le.1 (h.seam s hs)
  constructor <;> linarith

/-- The corner of block `j` is strictly between `12 j + 6` and `12 j + 8`. -/
theorem xC_mem (j : ℕ) : (12 * j + 6 : ℚ) < G.xC P j ∧ G.xC P j < 12 * j + 8 := by
  unfold GSys.xC
  split_ifs with hj
  · have hs : 12 * j + 7 ≤ P.N := by have := h.cuts; unfold LPar.N; omega
    obtain ⟨h1, h2⟩ := h.seam_near hs
    push_cast at h1 h2
    constructor <;> linarith
  · constructor <;> linarith

/-- Every corner is right of the first post. -/
theorem half_lt_xC (j : ℕ) : 1 / 2 < G.xC P j := by
  have := (h.xC_mem j).1
  have : (0 : ℚ) ≤ j := Nat.cast_nonneg j
  linarith

/-- Consecutive corners are at least `1/2` apart. -/
theorem xC_succ (j : ℕ) : G.xC P j + 1 / 2 ≤ G.xC P (j + 1) := by
  have h1 := (h.xC_mem j).2
  have h2 := (h.xC_mem (j + 1)).1
  push_cast at h2
  linarith

/-- The corners of the blocks `j < m` are before the last post. -/
theorem xC_le_N {j : ℕ} (hj : j < P.m) : G.xC P j ≤ P.N - 1 := by
  have h1 := (h.xC_mem j).2
  have : (j : ℚ) + 1 ≤ P.m := by exact_mod_cast hj
  rw [P.N_cast]
  linarith

/-! ### The heights of the corners -/

/-- The bound `10 (m + 1) D` on the roof slopes is nonnegative. -/
theorem K0 : 0 ≤ 10 * ((P.m : ℚ) + 1) * P.D := by have := h.D0; positivity

/-- `10 (m + 1) D N ≤ N p / 100`. -/
theorem K_le : 10 * ((P.m : ℚ) + 1) * P.D * P.N ≤ P.N * P.p / 100 := by
  have := h.mD
  have hN0 : (0 : ℚ) ≤ P.N := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_right (by linarith : 10 * ((P.m : ℚ) + 1) * P.D ≤ P.p / 100) hN0
  linarith

/-- The corner of block `j ≤ m` is at most `10 (m + 1) D (xC j - 1/2)` away from the height of the
first post. -/
theorem abs_gC_le' {j : ℕ} (hj : j ≤ P.m) :
    |G.gC P j| ≤ 10 * ((P.m : ℚ) + 1) * P.D * (G.xC P j - 1 / 2) :=
  G.abs_gC_le_of P (fun i => by linarith [h.xC_succ i]) (h.half_lt_xC 0).le j
    (fun _ hi => h.abs_slope_tIn_le_D (by omega))

/-- The corners of the blocks `j < m` are within `10 (m + 1) D N` of the height of the first
post. -/
theorem abs_gC_le_D {j : ℕ} (hj : j < P.m) : |G.gC P j| ≤ 10 * ((P.m : ℚ) + 1) * P.D * P.N := by
  have h1 := h.abs_gC_le' hj.le
  have h2 := h.xC_le_N hj
  have h3 := mul_le_mul_of_nonneg_left (by linarith : G.xC P j - 1 / 2 ≤ P.N) h.K0
  linarith

/-- **The corners of the blocks `j < m`** are within `N p / 100` of the height of the first
post. -/
theorem abs_gC_le {j : ℕ} (hj : j < P.m) : |G.gC P j| ≤ P.N * P.p / 100 :=
  (h.abs_gC_le_D hj).trans h.K_le

/-- The last post is within `10 (m + 1) D N` of the height of the first post. -/
theorem abs_gPost_le_D : |G.gPost P| ≤ 10 * ((P.m : ℚ) + 1) * P.D * P.N := by
  have hK := h.K0
  have hN0 : (0 : ℚ) ≤ P.N := Nat.cast_nonneg _
  rcases Nat.eq_zero_or_pos P.m with hm | hm
  · have : G.gPost P = 0 := by
      simp [GSys.gPost, hm, GSys.gC, GSys.tIn_zero, slope_zero]
    rw [this, abs_zero]; positivity
  · have h1 := h.abs_gC_le' (j := P.m - 1) (by omega)
    have h2 := h.xC_le_N (j := P.m - 1) (by omega)
    have h3 := h.abs_slope_tIn_le_D (j := P.m) le_rfl
    have hd : 0 ≤ (P.N : ℚ) - 1 / 2 - G.xC P (P.m - 1) := by linarith
    have h4 := abs_add_le (G.gC P (P.m - 1))
      (slope (G.tIn P.D P.m) * ((P.N : ℚ) - 1 / 2 - G.xC P (P.m - 1)))
    rw [abs_mul, abs_of_nonneg hd] at h4
    have h5 := mul_le_mul_of_nonneg_right h3 hd
    unfold GSys.gPost
    linarith

/-- **The last post** is within `N p / 100` of the height of the first post. -/
theorem abs_gPost_le : |G.gPost P| ≤ P.N * P.p / 100 :=
  h.abs_gPost_le_D.trans h.K_le

/-! ### The chain directions -/

/-- `a₀` is within `p³` of `21 p / 20`. -/
theorem a₀_near : |P.a₀ - 21 * P.p / 20| ≤ P.p ^ 3 := by
  have h1 := abs_slope_mul_sub_le (k := 21 / 80) (p := P.p)
    (by rw [abs_of_pos (by norm_num)]; norm_num) h.p0.le (by linarith [h.p_le])
  have e : 21 * P.p / 80 = 21 / 80 * P.p := by ring
  have e2 : 4 * (21 / 80 * P.p) = 21 * P.p / 20 := by ring
  unfold LPar.a₀
  rw [e]
  rwa [e2] at h1

/-- `b₀` is within `p³` of `p`. -/
theorem b₀_near : |P.b₀ - P.p| ≤ P.p ^ 3 := by
  have h1 := abs_slope_mul_sub_le (k := 1 / 4) (p := P.p)
    (by rw [abs_of_pos (by norm_num)]; norm_num) h.p0.le (by linarith [h.p_le])
  have e : P.p / 4 = 1 / 4 * P.p := by ring
  have e2 : 4 * (1 / 4 * P.p) = P.p := by ring
  unfold LPar.b₀
  rw [e]
  rwa [e2] at h1

/-- The slope from the last post to the right filler is within `p³` of `-p/2`. -/
theorem slope_last_near : |slope (-(P.p / 8)) + P.p / 2| ≤ P.p ^ 3 := by
  have h1 := abs_slope_mul_sub_le (k := 1 / 8) (p := P.p)
    (by rw [abs_of_pos (by norm_num)]; norm_num) h.p0.le (by linarith [h.p_le])
  have e : slope (-(P.p / 8)) + P.p / 2 = -(slope (1 / 8 * P.p) - 4 * (1 / 8 * P.p)) := by
    rw [slope_neg]; ring_nf
  rwa [e, abs_neg]

/-- `a₀` is within `p / 10⁷` of `21 p / 20`. -/
theorem a₀_fine : 21 * P.p / 20 - P.p / 10 ^ 7 ≤ P.a₀ ∧ P.a₀ ≤ 21 * P.p / 20 + P.p / 10 ^ 7 := by
  have := abs_le.1 h.a₀_near
  have := h.p3_le
  constructor <;> linarith

/-- `b₀` is within `p / 10⁷` of `p`. -/
theorem b₀_fine : P.p - P.p / 10 ^ 7 ≤ P.b₀ ∧ P.b₀ ≤ P.p + P.p / 10 ^ 7 := by
  have := abs_le.1 h.b₀_near
  have := h.p3_le
  constructor <;> linarith

/-- `a₀ ∈ [104 p / 100, 106 p / 100]`. -/
theorem a₀_bounds : 104 * P.p / 100 ≤ P.a₀ ∧ P.a₀ ≤ 106 * P.p / 100 := by
  have := h.a₀_fine
  have := h.p0
  constructor <;> linarith

/-- `b₀ ∈ [99 p / 100, 101 p / 100]`. -/
theorem b₀_bounds : 99 * P.p / 100 ≤ P.b₀ ∧ P.b₀ ≤ 101 * P.p / 100 := by
  have := h.b₀_fine
  have := h.p0
  constructor <;> linarith

/-- `0 < a₀`. -/
theorem a₀_pos : 0 < P.a₀ := by linarith [h.a₀_bounds.1, h.p0]

/-- `0 < b₀`. -/
theorem b₀_pos : 0 < P.b₀ := by linarith [h.b₀_bounds.1, h.p0]

/-- The first direction is steeper than the reflected last one: `a₀ - b₀ ≥ p / 25`. -/
theorem a₀_sub_b₀ : P.p / 25 ≤ P.a₀ - P.b₀ := by
  have := h.a₀_fine
  have := h.b₀_fine
  have := h.p0
  linarith

/-! ### The rise `J` -/

/-- The rise from the first post to the right filler is within `10 (m + 1) D N + p³` of
`-p/4`. -/
theorem J_near_D : |G.J P + P.p / 4| ≤ 10 * ((P.m : ℚ) + 1) * P.D * P.N + P.p ^ 3 := by
  have h1 := h.abs_gPost_le_D
  have h2 := h.slope_last_near
  have e : G.J P + P.p / 4 = G.gPost P + (slope (-(P.p / 8)) + P.p / 2) / 2 := by
    unfold GSys.J; ring
  rw [e]
  have h3 := abs_add_le (G.gPost P) ((slope (-(P.p / 8)) + P.p / 2) / 2)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℚ) < 2)] at h3
  have := h.p0
  nlinarith [pow_pos h.p0 3]

/-- **The rise from the first post to the right filler** is within `N p / 100 + p³` of `-p/4`. -/
theorem J_near : |G.J P + P.p / 4| ≤ P.N * P.p / 100 + P.p ^ 3 := by
  linarith [h.J_near_D, h.K_le]

/-- `J` is within `N p / 100 + p / 10⁷` of `-p / 4`. -/
theorem J_bounds : -(P.N * P.p / 100) - P.p / 4 - P.p / 10 ^ 7 ≤ G.J P ∧
    G.J P ≤ P.N * P.p / 100 - P.p / 4 + P.p / 10 ^ 7 := by
  have := abs_le.1 h.J_near
  have := h.p3_le
  constructor <;> linarith

/-- `|J| ≤ N p / 100 + p / 3`. -/
theorem abs_J_le : |G.J P| ≤ P.N * P.p / 100 + P.p / 3 := by
  have := h.J_bounds
  have := h.p0
  rw [abs_le]
  constructor <;> linarith

/-! ### The frame width and the first post -/

/-- **The frame width closes the chain**: `a₀ (w - A + 1/2) + J = b₀ (w - N)`. -/
theorem wF_close : P.a₀ * (G.wF P - P.A + 1 / 2) + G.J P = P.b₀ * (G.wF P - P.N) := by
  have hab : P.a₀ - P.b₀ ≠ 0 := by linarith [h.a₀_sub_b₀, h.p0]
  unfold GSys.wF
  field_simp
  ring

/-- **The frame width** is between `7 N` and `12 N`. -/
theorem wF_bounds : 7 * (P.N : ℚ) < G.wF P ∧ G.wF P < 12 * P.N := by
  have hab : 0 < P.a₀ - P.b₀ := by linarith [h.a₀_sub_b₀, h.p0]
  have hN0 : (0 : ℚ) ≤ P.N := Nat.cast_nonneg _
  obtain ⟨ha1, ha2⟩ := h.a₀_fine
  obtain ⟨hb1, hb2⟩ := h.b₀_fine
  obtain ⟨hJ1, hJ2⟩ := h.J_bounds
  have haN1 := mul_le_mul_of_nonneg_right ha1 hN0
  have haN2 := mul_le_mul_of_nonneg_right ha2 hN0
  have hbN1 := mul_le_mul_of_nonneg_right hb1 hN0
  have hbN2 := mul_le_mul_of_nonneg_right hb2 hN0
  have h6 := h.six_p_le
  have hp := h.p0
  unfold GSys.wF LPar.A
  rw [lt_div_iff₀ hab, div_lt_iff₀ hab]
  constructor <;> linarith

/-- The frame width exceeds the extent `A` of the frame cuts. -/
theorem A_lt_wF : P.A + 1 < G.wF P := by
  have := h.wF_bounds.1
  have := P.six_le_N
  unfold LPar.A
  linarith

/-- **The first post** is between `5 N p` and `20 N p` above the rim. -/
theorem h₀_bounds : 5 * (P.N : ℚ) * P.p ≤ G.h₀ P ∧ G.h₀ P ≤ 20 * P.N * P.p := by
  obtain ⟨hw1, hw2⟩ := h.wF_bounds
  obtain ⟨ha1, ha2⟩ := h.a₀_bounds
  have hp := h.p0
  have h6 := h.six_p_le
  have hX1 : 67 * (P.N : ℚ) / 12 ≤ G.wF P - P.A + 1 / 2 := by unfold LPar.A; linarith
  have hX2 : G.wF P - P.A + 1 / 2 ≤ 127 * (P.N : ℚ) / 12 + 1 / 2 := by unfold LPar.A; linarith
  have hX0 : 0 ≤ G.wF P - P.A + 1 / 2 := le_trans (by linarith [P.six_le_N]) hX1
  have k1 := mul_le_mul_of_nonneg_right ha1 hX0
  have k2 := mul_le_mul_of_nonneg_right ha2 hX0
  have k3 := mul_le_mul_of_nonneg_left hX1 (by linarith : (0 : ℚ) ≤ 104 * P.p / 100)
  have k4 := mul_le_mul_of_nonneg_left hX2 (by linarith : (0 : ℚ) ≤ 106 * P.p / 100)
  unfold GSys.h₀
  constructor <;> linarith

/-- The first post is above the rim. -/
theorem h₀_pos : 0 < G.h₀ P := by
  have := h.h₀_bounds.1
  have := h.Np0
  linarith

/-! ### Positive heights -/

/-- The corners of the blocks `j < m` are above the rim. -/
theorem h₀_add_gC_pos {j : ℕ} (hj : j < P.m) : 0 < G.h₀ P + G.gC P j := by
  have h1 := h.h₀_bounds.1
  have h2 := (abs_le.1 (h.abs_gC_le hj)).1
  have := h.Np0
  linarith

/-- The last post is above the rim. -/
theorem h₀_add_gPost_pos : 0 < G.h₀ P + G.gPost P := by
  have h1 := h.h₀_bounds.1
  have h2 := (abs_le.1 h.abs_gPost_le).1
  have := h.Np0
  linarith

/-- The vertex of the right filler is above the rim. -/
theorem h₀_add_J_pos : 0 < G.h₀ P + G.J P := by
  have h1 := h.h₀_bounds.1
  have h2 := h.J_bounds.1
  have := h.Np0
  have := h.six_p_le
  linarith

/-! ### The tips and the cut corners of the layout -/

/-- A tip of column `s` is over the middle `s + 1/2` of a column `s < N`, above the rim. -/
theorem tip_spec {s : ℕ} {t : ℚ × ℚ} (hst : G.tip P s = some t) :
    t.1 = s + 1 / 2 ∧ s + 1 ≤ P.N ∧ (P.N : ℚ) < t.2 := by
  have hN := P.N_ge_six
  unfold GSys.tip at hst
  split_ifs at hst with h0 h1 h2
  · cases hst
    subst h0
    refine ⟨by simp, by omega, ?_⟩
    have := h.h₀_pos
    show (P.N : ℚ) < P.N + G.h₀ P
    linarith
  · cases hst
    subst h1
    refine ⟨?_, by omega, ?_⟩
    · show (P.N : ℚ) - 1 / 2 = ((P.N - 1 : ℕ) : ℚ) + 1 / 2
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    · have := h.h₀_add_gPost_pos
      show (P.N : ℚ) < P.N + G.h₀ P + G.gPost P
      linarith
  · cases hst
    obtain ⟨_, _, h3⟩ := h2
    refine ⟨rfl, by unfold LPar.N; omega, ?_⟩
    have := h.h₀_add_gC_pos h3
    show (P.N : ℚ) < P.N + G.h₀ P + G.gC P (s / 12)
    linarith

/-- **The tips of the layout** lie over the inside of their top cells and above the rim (the
condition `tipX` of `PLay.OutOK`). -/
theorem tipX : ∀ s t, (G.play P).tip s = some t →
    (G.play P).XTq s < t.1 ∧ t.1 < (G.play P).XTq (s + 1) ∧ ((G.play P).N : ℚ) < t.2 := by
  intro s t hst
  obtain ⟨e1, hs, e2⟩ := h.tip_spec hst
  rw [GSys.play_XTq, GSys.play_XTq]
  have k1 := (h.seam_near (s := s) (by omega)).2
  have k2 := (h.seam_near (s := s + 1) hs).1
  push_cast at k2
  refine ⟨by linarith, by linarith, e2⟩

/-- **The cut corners of the layout** are above the rim. -/
theorem hcut_pos (c : Fin (G.play P).nC) : 0 < (G.play P).hcut c :=
  h.h₀_add_gC_pos (lt_of_lt_of_le c.isLt h.cuts)

/-! ### The bottom pocket -/

/-- The extra vertex of the bottom pocket: `xb = (b₀ N + a₀ / 2 + J) / (a₀ + b₀)`. -/
theorem xb_eq : G.xb P = (P.b₀ * P.N + P.a₀ / 2 + G.J P) / (P.a₀ + P.b₀) := by
  have hc := h.wF_close
  unfold GSys.xb
  congr 1
  linarith

/-- The extra vertex is also on the ray of slope `-b₀` from `(w, 0)`: `hb = b₀ (w - xb)`. -/
theorem hb_eq : G.hb P = P.b₀ * (G.wF P - G.xb P) := by
  have hs : P.a₀ + P.b₀ ≠ 0 := by linarith [h.a₀_pos, h.b₀_pos]
  have hx : (P.a₀ + P.b₀) * G.xb P = P.a₀ * P.A - (P.a₀ - P.b₀) * G.wF P := by
    unfold GSys.xb; field_simp
  unfold GSys.hb
  linarith

/-- **The extra vertex is right of the left end of the pocket.** -/
theorem xb_pos : 0 < G.xb P := by
  rw [h.xb_eq]
  have hN0 : (0 : ℚ) ≤ P.N := Nat.cast_nonneg _
  obtain ⟨hb1, _⟩ := h.b₀_bounds
  obtain ⟨ha1, _⟩ := h.a₀_bounds
  obtain ⟨hJ1, _⟩ := h.J_bounds
  have hbN := mul_le_mul_of_nonneg_right hb1 hN0
  have := h.six_p_le
  have := h.p0
  apply div_pos _ (by linarith [h.a₀_pos, h.b₀_pos])
  linarith

/-- **The extra vertex is left of the right end `A` of the pocket.** -/
theorem xb_lt : G.xb P < P.A := by
  rw [h.xb_eq, div_lt_iff₀ (by linarith [h.a₀_pos, h.b₀_pos])]
  have hN0 : (0 : ℚ) ≤ P.N := Nat.cast_nonneg _
  obtain ⟨hb1, hb2⟩ := h.b₀_bounds
  obtain ⟨ha1, ha2⟩ := h.a₀_bounds
  obtain ⟨_, hJ2⟩ := h.J_bounds
  have k1 := mul_le_mul_of_nonneg_right hb2 hN0
  have k2 := mul_le_mul_of_nonneg_right hb1 hN0
  have k3 := mul_le_mul_of_nonneg_right ha1 hN0
  have := h.six_p_le
  have := h.p0
  unfold LPar.A
  linarith

/-- **The extra vertex is above the rim.** -/
theorem hb_pos : 0 < G.hb P := by
  have := h.A_lt_wF
  have := h.xb_pos
  unfold GSys.hb
  exact mul_pos h.a₀_pos (by linarith)

end RoofPar

end Hull.Per
