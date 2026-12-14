import Per.LayRoof
import Per.Acct

/-!
# The angles of the nominal roof

The angle facts needed to instantiate the perimeter accounting `acct` (`Per/Acct.lean`) with the
nominal roof of `Per/Lay.lean`. The roof direction of parameter `t` is `ed t`, the unit vector at
angle `4 arctan t` (`ed_eq`); the angles of the chain are

* `θr G P j = 4 arctan (tIn D j)`, the roof entering block `j`;
* `θa P = 4 arctan (21 p / 80)` (into the first post, slope `a₀`), `θb P = 4 arctan (p / 4)`
  (the reflected last direction, slope `b₀`), `θR1 P = 4 arctan (-p / 8)` (from the last post to
  the right filler);
* `κF = arctan (12 / 5)`, the slanted side `(5, 12) / 13` of the frame (`cos_κF`, `sin_κF`).

Under `RoofPar G P`:

* **Order.** `θr` is antitone (for all `j`, `tIn_succ_le`), and the chain is ordered: the
  fields of `ChainOrd κF θa θR1 θb θr φ #cuts m` of `Per/Acct.lean` hold for every split `φ` of
  the cuts (`RoofPar.chainOrd_fields`). They are stated as a conjunction because `Per.Acct` and
  `Per.LayRoof` cannot be imported together yet: both `Per/Acct.lean` and `Per/Strip.lean`
  declare `Hull.Per.pt`.
* **Smallness.** `|θr j| ≤ p / 125` for `j ≤ m`, `p ≤ θa ≤ 21 p / 20`, `99 p / 100 ≤ θb ≤ p`,
  `-p / 2 ≤ θR1 ≤ -49 p / 100`, and `p ≤ 1/6000`.
* **Test and unused blocks** (`#cuts ≤ j < m`): the parameter drops by `D / (4 γB j)`, so the
  angle drops by between `D / γB j · (1 - p)` and `D / γB j` (`RoofPar.θr_test`, from the mean
  value bounds `four_arctan_sub_le`, `four_arctan_sub_ge`).
* **Cut blocks** (`j < #cuts`): tangent subtraction of `σ`, so the angle drops by exactly
  `4 arctan σ ∈ [0, 4 σ]`, whose cosine is `ec σ` (`RoofPar.θr_cut`, `RoofPar.cos_θr_cut`).
* **Totals, posts, right filler.** `θr 0 = 0`, `θr 0 - θr m ≤ p / 50`, `p ≤ θa - θr 0 ≤ 2 p`,
  `p / 3 ≤ θr m - θR1 ≤ p`, `p / 3 ≤ θR1 + θb ≤ p`.
* **Frame terms** with `m = 12 / 5`: `1 ≤ 2 cos θb - 2 m (sin θa + sin θb)`,
  `0 ≤ sin θa + sin θb ≤ 5 p`, `|cos θa - cos θb| ≤ m (sin θa + sin θb)` (the hypotheses of
  `bf_nonneg`).
-/

open Real

namespace Hull.Per

noncomputable section

/-! ## The angles -/

/-- The angle of the roof direction entering block `j`: `ed (tIn D j) = direction (θr G P j)`. -/
def θr (G : GSys) (P : LPar) (j : ℕ) : ℝ := 4 * arctan (G.tIn P.D j : ℝ)

/-- The angle of the roof direction into the first post, of parameter `21 p / 80` (slope `a₀`). -/
def θa (P : LPar) : ℝ := 4 * arctan ((21 * P.p / 80 : ℚ) : ℝ)

/-- The reflected angle of the last chain direction, of parameter `p / 4` (slope `b₀`). -/
def θb (P : LPar) : ℝ := 4 * arctan ((P.p / 4 : ℚ) : ℝ)

/-- The angle of the edge from the last post to the right filler, of parameter `-p / 8`. -/
def θR1 (P : LPar) : ℝ := 4 * arctan ((-(P.p / 8) : ℚ) : ℝ)

/-- The angle of the slanted side `(5, 12) / 13` of the frame. -/
def κF : ℝ := arctan (12 / 5)

/-- The roof enters the first block horizontally. -/
@[simp] theorem θr_zero (G : GSys) (P : LPar) : θr G P 0 = 0 := by
  simp [θr, GSys.tIn_zero]

/-! ## The frame angle -/

theorem sqrt_one_add_sq_twelve_fifths : √(1 + (12 / 5 : ℝ) ^ 2) = 13 / 5 := by
  rw [show (1 : ℝ) + (12 / 5) ^ 2 = (13 / 5) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

theorem cos_κF : cos κF = 5 / 13 := by
  rw [κF, cos_arctan, sqrt_one_add_sq_twelve_fifths]; norm_num

theorem sin_κF : sin κF = 12 / 13 := by
  rw [κF, sin_arctan, sqrt_one_add_sq_twelve_fifths]; norm_num

/-- `κF > 3/4`, since `κF ≥ arctan 1 = π / 4`. -/
theorem three_fourths_lt_κF : 3 / 4 < κF := by
  have h1 : arctan 1 ≤ arctan (12 / 5) := arctan_strictMono.monotone (by norm_num)
  rw [arctan_one] at h1
  unfold κF
  linarith [pi_gt_three]

theorem κF_le : κF ≤ π / 2 := (arctan_lt_pi_div_two _).le

/-! ## Bounds on `4 arctan` -/

/-- **Mean value lower bound.** If `|t|, |t'| ≤ B` then
`4 arctan t - 4 arctan t' ≥ 4 (t - t') (1 - B²)`. -/
theorem four_arctan_sub_ge {t t' B : ℝ} (h : t' ≤ t) (ht : |t| ≤ B) (ht' : |t'| ≤ B) :
    4 * (t - t') * (1 - B ^ 2) ≤ 4 * arctan t - 4 * arctan t' := by
  refine le_trans ?_ (le_four_arctan_sub h)
  have hM0 : 0 ≤ max (t ^ 2) (t' ^ 2) := le_max_of_le_left (sq_nonneg t)
  have hM : max (t ^ 2) (t' ^ 2) ≤ B ^ 2 := by
    refine max_le ?_ ?_
    · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
    · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht' 2
  have hd : 0 ≤ 4 * (t - t') := by linarith
  rw [le_div_iff₀ (by positivity)]
  have key : (1 - B ^ 2) * (1 + max (t ^ 2) (t' ^ 2)) ≤ 1 := by
    rcases le_total (B ^ 2) 1 with hB | hB
    · nlinarith [mul_nonneg (sub_nonneg.2 hB) (sub_nonneg.2 hM), sq_nonneg (B ^ 2)]
    · nlinarith [mul_nonneg (sub_nonneg.2 hB) (by positivity : (0 : ℝ) ≤ 1 + max (t ^ 2) (t' ^ 2))]
  nlinarith [mul_le_mul_of_nonneg_left key hd]

/-- For `0 ≤ t ≤ 1/10`, `4 arctan t` is between `99/100 · 4 t` and `4 t`. -/
theorem four_arctan_bounds {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 10) :
    4 * t * (99 / 100) ≤ 4 * arctan t ∧ 4 * arctan t ≤ 4 * t := by
  have hl := four_arctan_sub_ge (t := t) (t' := 0) (B := t) h0 (le_of_eq (abs_of_nonneg h0))
    (by rw [abs_zero]; exact h0)
  rw [arctan_zero, mul_zero, sub_zero, sub_zero] at hl
  have ht2 : t ^ 2 ≤ 1 / 100 := by nlinarith
  refine ⟨?_, by linarith [Core.arctan_le_self h0]⟩
  nlinarith [mul_le_mul_of_nonneg_left ht2 (by linarith : (0 : ℝ) ≤ 4 * t)]

/-- `x / 2 ≤ sin x` for `0 ≤ x ≤ 1`. -/
theorem half_le_sin {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : x / 2 ≤ sin x := by
  have hπ : 1 / 2 ≤ 2 / π := by
    rw [le_div_iff₀ pi_pos]; linarith [pi_le_four]
  have := mul_le_sin h0 (by linarith [pi_gt_three])
  nlinarith [mul_le_mul_of_nonneg_right hπ h0]

/-! ## The cut angle -/

/-- The angle of a cut, `4 arctan σ`, lies in `[0, 4 σ]` for `σ ≥ 0`. -/
theorem cut_angle_bounds {σ : ℚ} (hσ : 0 ≤ σ) :
    0 ≤ 4 * arctan (σ : ℝ) ∧ 4 * arctan (σ : ℝ) ≤ 4 * σ := by
  have h0 : (0 : ℝ) ≤ σ := by exact_mod_cast hσ
  exact ⟨by linarith [arctan_nonneg.2 h0], by linarith [Core.arctan_le_self h0]⟩

/-- The cosine of the cut angle is `ec σ`. -/
theorem cos_cut_angle (σ : ℚ) : cos (4 * arctan (σ : ℝ)) = (Core.ec σ : ℝ) := by
  rw [Core.ec_cast, cos_neg]

/-! ## Under the hypotheses of the nominal roof -/

namespace RoofPar

variable {G : GSys} {P : LPar} (h : RoofPar G P)
include h

/-! ### The parameters as reals -/

theorem angP_pos : (0 : ℝ) < P.p := by exact_mod_cast h.p0

/-- `p ≤ 1/6000` (`p_le`). -/
theorem angP_le : (P.p : ℝ) ≤ 1 / 6000 := by
  have h1 : ((P.p : ℚ) : ℝ) ≤ ((1 / 6000 : ℚ) : ℝ) := Rat.cast_le.2 h.p_le
  rwa [show ((1 / 6000 : ℚ) : ℝ) = 1 / 6000 by norm_num] at h1

theorem angD_nonneg : (0 : ℝ) ≤ P.D := by exact_mod_cast h.D0

theorem angσ_nonneg : (0 : ℝ) ≤ G.σ := by exact_mod_cast h.σ0

/-- `σ ≤ p / 1000`. -/
theorem angσ_le : (G.σ : ℝ) ≤ P.p / 1000 := by
  have h1 : G.σ ≤ P.D := by
    have := h.σD; have := h.σ0
    have : (0 : ℚ) ≤ G.cuts.length := Nat.cast_nonneg _
    nlinarith
  have h2 : G.σ ≤ P.p / 1000 := h1.trans h.D_le
  exact_mod_cast h2

theorem abs_tIn_le_real {j : ℕ} (hj : j ≤ P.m) : |(G.tIn P.D j : ℝ)| ≤ P.p / 500 := by
  exact_mod_cast h.abs_tIn_le hj

theorem tIn_succ_le_real (j : ℕ) : (G.tIn P.D (j + 1) : ℝ) ≤ G.tIn P.D j := by
  exact_mod_cast GSys.tIn_succ_le h.σ0 h.cσ_half h.D0 h.γ1 j

/-! ### Smallness -/

/-- **The roof angles are antitone**, for all `j`. -/
theorem θr_succ_le (j : ℕ) : θr G P (j + 1) ≤ θr G P j :=
  four_arctan_mono (h.tIn_succ_le_real j)

/-- `|θr j| ≤ p / 125` for `j ≤ m`. -/
theorem abs_θr_le' {j : ℕ} (hj : j ≤ P.m) : |θr G P j| ≤ P.p / 125 := by
  have h1 := abs_four_arctan_le (G.tIn P.D j : ℝ)
  have h2 := h.abs_tIn_le_real hj
  unfold θr
  linarith

/-- **`|θr j| ≤ p / 50`** for `j ≤ m`. -/
theorem abs_θr_le {j : ℕ} (hj : j ≤ P.m) : |θr G P j| ≤ P.p / 50 := by
  have := h.abs_θr_le' hj
  have := h.angP_pos
  linarith

/-- A split direction between two consecutive roof angles is small as well. -/
theorem abs_φ_le {j : ℕ} (hj : j < P.m) {φ : ℝ} (hφ : θr G P (j + 1) ≤ φ ∧ φ ≤ θr G P j) :
    |φ| ≤ P.p / 50 := by
  have h1 := abs_le.1 (h.abs_θr_le hj.le)
  have h2 := abs_le.1 (h.abs_θr_le (j := j + 1) hj)
  rw [abs_le]
  constructor <;> linarith [hφ.1, hφ.2]

/-- `p ≤ θa ≤ 21 p / 20`. -/
theorem θa_bounds : (P.p : ℝ) ≤ θa P ∧ θa P ≤ 21 * P.p / 20 := by
  have hp := h.angP_pos
  have hp1 := h.angP_le
  have e : ((21 * P.p / 80 : ℚ) : ℝ) = 21 * (P.p : ℝ) / 80 := by push_cast; ring
  unfold θa
  rw [e]
  obtain ⟨l, u⟩ := four_arctan_bounds (t := 21 * (P.p : ℝ) / 80) (by positivity) (by linarith)
  constructor <;> linarith

/-- `99 p / 100 ≤ θb ≤ p`. -/
theorem θb_bounds : 99 * (P.p : ℝ) / 100 ≤ θb P ∧ θb P ≤ P.p := by
  have hp := h.angP_pos
  have hp1 := h.angP_le
  have e : ((P.p / 4 : ℚ) : ℝ) = (P.p : ℝ) / 4 := by push_cast; ring
  unfold θb
  rw [e]
  obtain ⟨l, u⟩ := four_arctan_bounds (t := (P.p : ℝ) / 4) (by positivity) (by linarith)
  constructor <;> linarith

/-- `-p / 2 ≤ θR1 ≤ -49 p / 100`. -/
theorem θR1_bounds : -((P.p : ℝ) / 2) ≤ θR1 P ∧ θR1 P ≤ -(49 * (P.p : ℝ) / 100) := by
  have hp := h.angP_pos
  have hp1 := h.angP_le
  have e : ((-(P.p / 8) : ℚ) : ℝ) = -((P.p : ℝ) / 8) := by push_cast; ring
  unfold θR1
  rw [e, arctan_neg]
  obtain ⟨l, u⟩ := four_arctan_bounds (t := (P.p : ℝ) / 8) (by positivity) (by linarith)
  constructor <;> linarith

/-- `|θa| ≤ 2 p`. -/
theorem abs_θa_le : |θa P| ≤ 2 * P.p := by
  obtain ⟨l, u⟩ := h.θa_bounds
  have := h.angP_pos
  rw [abs_le]; constructor <;> linarith

/-- `|θb| ≤ 2 p`. -/
theorem abs_θb_le : |θb P| ≤ 2 * P.p := by
  obtain ⟨l, u⟩ := h.θb_bounds
  have := h.angP_pos
  rw [abs_le]; constructor <;> linarith

/-- `|θR1| ≤ 2 p`. -/
theorem abs_θR1_le : |θR1 P| ≤ 2 * P.p := by
  obtain ⟨l, u⟩ := h.θR1_bounds
  have := h.angP_pos
  rw [abs_le]; constructor <;> linarith

/-! ### The order of the chain -/

/-- **The order of the chain angles** for every split `φ` of the cuts: the fields of
`ChainOrd κF (θa P) (θR1 P) (θb P) (θr G P) φ #cuts m` (`Per/Acct.lean`), in order. -/
theorem chainOrd_fields {φ : ℕ → ℝ}
    (hφ : ∀ j < G.cuts.length, θr G P (j + 1) ≤ φ j ∧ φ j ≤ θr G P j) :
    (∀ j, θr G P (j + 1) ≤ θr G P j) ∧
      (∀ j < G.cuts.length, θr G P (j + 1) ≤ φ j ∧ φ j ≤ θr G P j) ∧
      θr G P 0 ≤ θa P ∧ θa P ≤ κF ∧ θR1 P ≤ θr G P P.m ∧ -θb P ≤ θR1 P ∧ 0 ≤ θb P ∧
      θb P ≤ π / 2 ∧ 0 ≤ θa P + θb P ∧ κF ≤ π / 2 := by
  have hp := h.angP_pos
  have hp1 := h.angP_le
  obtain ⟨a1, a2⟩ := h.θa_bounds
  obtain ⟨b1, b2⟩ := h.θb_bounds
  obtain ⟨r1, r2⟩ := h.θR1_bounds
  have hm := abs_le.1 (h.abs_θr_le' (j := P.m) le_rfl)
  have hκ := three_fourths_lt_κF
  refine ⟨h.θr_succ_le, hφ, by rw [θr_zero]; linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith [pi_gt_three], by linarith, κF_le⟩

/-! ### The blocks -/

/-- **A test or unused block** (`#cuts ≤ j < m`) turns the roof by between `D / γB j · (1 - p)`
and `D / γB j`. -/
theorem θr_test {j : ℕ} (hj1 : G.cuts.length ≤ j) (hj2 : j < P.m) :
    (P.D : ℝ) / G.γB j * (1 - P.p) ≤ θr G P j - θr G P (j + 1) ∧
      θr G P j - θr G P (j + 1) ≤ (P.D : ℝ) / G.γB j := by
  have hp := h.angP_pos
  have hp1 := h.angP_le
  have hD := h.angD_nonneg
  have hγ : (1 : ℝ) ≤ G.γB j := by exact_mod_cast h.γ1 j
  have e : (G.tIn P.D (j + 1) : ℝ) = (G.tIn P.D j : ℝ) - (P.D : ℝ) / (4 * (G.γB j : ℝ)) := by
    rw [G.tIn_succ_of_le P.D hj1]; push_cast; ring
  have ht := h.abs_tIn_le_real hj2.le
  have ht' := h.abs_tIn_le_real (j := j + 1) hj2
  rw [e] at ht'
  have hq : 0 ≤ (P.D : ℝ) / (4 * G.γB j) := div_nonneg hD (by linarith)
  have hle : (G.tIn P.D j : ℝ) - (P.D : ℝ) / (4 * G.γB j) ≤ (G.tIn P.D j : ℝ) := by linarith
  have key : 4 * ((G.tIn P.D j : ℝ) - ((G.tIn P.D j : ℝ) - (P.D : ℝ) / (4 * G.γB j))) =
      (P.D : ℝ) / G.γB j := by
    field_simp; ring
  have u := four_arctan_sub_le hle
  have l := four_arctan_sub_ge hle ht ht'
  rw [key] at u l
  unfold θr
  rw [e]
  have hB : (P.p : ℝ) * P.p ≤ P.p := by nlinarith
  have hDγ : 0 ≤ (P.D : ℝ) / G.γB j := div_nonneg hD (by linarith)
  refine ⟨?_, u⟩
  refine le_trans ?_ l
  refine mul_le_mul_of_nonneg_left ?_ hDγ
  nlinarith

/-- **A cut block** (`j < #cuts`) turns the roof by exactly `4 arctan σ` (tangent
subtraction). -/
theorem θr_cut {j : ℕ} (hj : j < G.cuts.length) :
    θr G P j - θr G P (j + 1) = 4 * arctan (G.σ : ℝ) := by
  have hp := h.angP_pos
  have hp1 := h.angP_le
  have e0 : G.tIn P.D j = cutT G.σ j := G.tIn_of_le P.D hj.le
  have e1 : G.tIn P.D (j + 1) = (cutT G.σ j - G.σ) / (1 + cutT G.σ j * G.σ) := by
    rw [G.tIn_succ_of_lt P.D hj]; rfl
  have ht : |(cutT G.σ j : ℝ)| ≤ 1 / 2 := by
    have := h.abs_tIn_le_real (j := j) (hj.le.trans h.cuts)
    rw [e0] at this
    linarith
  have hσ : |(G.σ : ℝ)| ≤ 1 / 2 := by
    rw [abs_of_nonneg h.angσ_nonneg]; linarith [h.angσ_le]
  have hpos := one_add_mul_pos ht hσ
  unfold θr
  rw [e0, e1]
  push_cast
  rw [← mul_sub, arctan_sub_tan hpos]

/-- The cosine of the turn of a cut block is `ec σ`. -/
theorem cos_θr_cut {j : ℕ} (hj : j < G.cuts.length) :
    cos (θr G P j - θr G P (j + 1)) = (Core.ec G.σ : ℝ) := by
  rw [h.θr_cut hj, cos_cut_angle]

/-- The turn of a cut block lies in `[0, 4 σ]`. -/
theorem θr_cut_bounds {j : ℕ} (hj : j < G.cuts.length) :
    0 ≤ θr G P j - θr G P (j + 1) ∧ θr G P j - θr G P (j + 1) ≤ 4 * G.σ := by
  rw [h.θr_cut hj]
  exact cut_angle_bounds h.σ0

/-! ### Totals, posts and the right filler -/

/-- **The total turn of the blocks** is at most `p / 50`. -/
theorem θr_total : θr G P 0 - θr G P P.m ≤ P.p / 50 := by
  have := abs_le.1 (h.abs_θr_le (j := P.m) le_rfl)
  rw [θr_zero]
  linarith

/-- **The first post** turns the roof by between `p` and `2 p`. -/
theorem post1 : (P.p : ℝ) ≤ θa P - θr G P 0 ∧ θa P - θr G P 0 ≤ 2 * P.p := by
  obtain ⟨l, u⟩ := h.θa_bounds
  have := h.angP_pos
  rw [θr_zero, sub_zero]
  constructor <;> linarith

/-- **The last post** turns the roof by between `p / 3` and `p`. -/
theorem post2 : (P.p : ℝ) / 3 ≤ θr G P P.m - θR1 P ∧ θr G P P.m - θR1 P ≤ P.p := by
  obtain ⟨l, u⟩ := h.θR1_bounds
  have hm := abs_le.1 (h.abs_θr_le' (j := P.m) le_rfl)
  have := h.angP_pos
  constructor <;> linarith

/-- **The right filler** turns the chain by between `p / 3` and `p`. -/
theorem rfill : (P.p : ℝ) / 3 ≤ θR1 P + θb P ∧ θR1 P + θb P ≤ P.p := by
  obtain ⟨l, u⟩ := h.θR1_bounds
  obtain ⟨l', u'⟩ := h.θb_bounds
  have := h.angP_pos
  constructor <;> linarith

/-! ### The frame terms -/

/-- `0 ≤ sin θa + sin θb`. -/
theorem frame_sin_nonneg : 0 ≤ sin (θa P) + sin (θb P) := by
  obtain ⟨a1, a2⟩ := h.θa_bounds
  obtain ⟨b1, b2⟩ := h.θb_bounds
  have hp := h.angP_pos
  have hp1 := h.angP_le
  have hπ := pi_gt_three
  exact add_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
    (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))

/-- `sin θa + sin θb ≤ 5 p`. -/
theorem frame_sin_le : sin (θa P) + sin (θb P) ≤ 5 * P.p := by
  obtain ⟨a1, a2⟩ := h.θa_bounds
  obtain ⟨b1, b2⟩ := h.θb_bounds
  have hp := h.angP_pos
  have s1 := sin_le (by linarith : 0 ≤ θa P)
  have s2 := sin_le (by linarith : 0 ≤ θb P)
  linarith

/-- **The coefficient of `σ`** in the frame terms: `1 ≤ 2 cos θb - 2 (12/5) (sin θa + sin θb)`. -/
theorem frame_σ : 1 ≤ 2 * cos (θb P) - 2 * (12 / 5) * (sin (θa P) + sin (θb P)) := by
  obtain ⟨b1, b2⟩ := h.θb_bounds
  have hp := h.angP_pos
  have hp1 := h.angP_le
  have hc := one_sub_sq_div_two_le_cos (x := θb P)
  have hs := h.frame_sin_le
  have hb2 : θb P ^ 2 ≤ 1 / 100 := by nlinarith
  linarith

/-- **The bottom filler** (the hypothesis of `bf_nonneg` with `m = 12/5`):
`|cos θa - cos θb| ≤ (12/5) (sin θa + sin θb)`. -/
theorem frame_bf : |cos (θa P) - cos (θb P)| ≤ 12 / 5 * (sin (θa P) + sin (θb P)) := by
  obtain ⟨a1, a2⟩ := h.θa_bounds
  obtain ⟨b1, b2⟩ := h.θb_bounds
  have hp := h.angP_pos
  have hp1 := h.angP_le
  have ha0 : 0 ≤ θa P := by linarith
  have hb0 : 0 ≤ θb P := by linarith
  have ha1 : θa P ≤ 1 / 1000 := by linarith
  have hb1 : θb P ≤ 1 / 1000 := by linarith
  have ca := one_sub_sq_div_two_le_cos (x := θa P)
  have cb := one_sub_sq_div_two_le_cos (x := θb P)
  have ca1 := cos_le_one (θa P)
  have cb1 := cos_le_one (θb P)
  have sa := half_le_sin ha0 (by linarith)
  have sb := half_le_sin hb0 (by linarith)
  have qa := mul_le_mul_of_nonneg_left ha1 ha0
  have qb := mul_le_mul_of_nonneg_left hb1 hb0
  rw [abs_le]
  constructor <;> nlinarith

theorem chainOrd {φ : ℕ → ℝ}
    (hφ : ∀ j < G.cuts.length, θr G P (j + 1) ≤ φ j ∧ φ j ≤ θr G P j) :
    ChainOrd κF (θa P) (θR1 P) (θb P) (θr G P) φ G.cuts.length P.m := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h.chainOrd_fields hφ
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

end RoofPar

end

end Hull.Per
