import Per.RigNum

/-!
# A parametric grid of the perimeter template

A square grid template (`Cham.Tmpl` with `W = H = n`, no top triangles) built from parameters:
the widths `w s` of the cells of the bottom row, and at every interior junction `(r, s)`
(`1 ≤ r < n`, `1 ≤ s < n`) a horizontal run `l r s > 0` and a slope `lam r s > 0`.

* The seam before column `s` (`1 ≤ s < n`) in row `r` is at `∑_{j < s} w j` in the bottom row and
  moves left by the run `l r' s` at each junction `r' = 1, …, r` going up.
* The seam below row `r` (`1 ≤ r < n`) in column `s` is at height `r` in the first column and
  moves down by `lam r s' * l r s'` at each junction `s' = 1, …, s` going right.

So `X (r - 1) s - X r s = l r s` and `Y r (s - 1) - Y r s = lam r s * l r s` at every interior
junction (`X_run`, `Y_run`). If the widths are within `η` of `1` and add up to `n`, the runs are at
most `ρ` and the slopes at most `M`, the seams are within `β = n (η + ρ + M ρ)` of the integers
(`OK.gridOK`). The bottom row is wider than the first column as soon as the first width is the
smallest (`OK.wid`), and `wStd` is a standard choice of such widths.
-/

namespace Hull.Per

open Hull.Cham

noncomputable section

/-- The parameters of a square grid. -/
structure GridPar where
  /-- The side of the grid: `W = H = n`. -/
  n : ℕ
  /-- The widths of the cells of the bottom row, columns `0, …, n - 1`. -/
  w : ℕ → ℝ
  /-- The horizontal run at the junction `(r, s)`. -/
  l : ℕ → ℕ → ℝ
  /-- The slope at the junction `(r, s)`. -/
  lam : ℕ → ℕ → ℝ
  /-- The anchors, passed to the template unchanged. -/
  nA : ℕ
  ar : Fin nA → ℕ
  aL : Fin nA → ℝ
  aR : Fin nA → ℝ

namespace GridPar

variable (G : GridPar)

/-- The abscissa of the seam before column `s` in row `r`. -/
def X (r s : ℕ) : ℝ :=
  if s = 0 then 0
  else if G.n ≤ s then G.n
  else ∑ j ∈ Finset.range s, G.w j - ∑ i ∈ Finset.Ioc 0 (min r (G.n - 1)), G.l i s

/-- The height of the seam below row `r` in column `s`. -/
def Y (r s : ℕ) : ℝ :=
  if r = 0 then 0
  else if G.n ≤ r then G.n
  else r - ∑ j ∈ Finset.Ioc 0 (min s (G.n - 1)), G.lam r j * G.l r j

/-- The grid template. The constant `T` (the depth of the base of the area reduction) is not used
by the perimeter template and is set to `0`. -/
def tmpl : Tmpl where
  W := G.n
  H := G.n
  X := G.X
  Y := G.Y
  lam := G.lam
  T := 0
  nA := G.nA
  ar := G.ar
  aL := G.aL
  aR := G.aR
  nT := 0
  tc := Fin.elim0
  g := Fin.elim0

@[simp] theorem tmpl_W : G.tmpl.W = G.n := rfl
@[simp] theorem tmpl_H : G.tmpl.H = G.n := rfl
@[simp] theorem tmpl_X : G.tmpl.X = G.X := rfl
@[simp] theorem tmpl_Y : G.tmpl.Y = G.Y := rfl
@[simp] theorem tmpl_lam : G.tmpl.lam = G.lam := rfl
@[simp] theorem tmpl_nT : G.tmpl.nT = 0 := rfl
@[simp] theorem tmpl_nA : G.tmpl.nA = G.nA := rfl

theorem tmpl_sq : G.tmpl.W = G.tmpl.H := rfl

theorem tmpl_ar (i : Fin G.nA) : G.tmpl.ar i = G.ar i := rfl
theorem tmpl_aL (i : Fin G.nA) : G.tmpl.aL i = G.aL i := rfl
theorem tmpl_aR (i : Fin G.nA) : G.tmpl.aR i = G.aR i := rfl

/-! ## The seams -/

@[simp] theorem X_zero_right (r : ℕ) : G.X r 0 = 0 := by simp [X]

@[simp] theorem Y_zero_left (s : ℕ) : G.Y 0 s = 0 := by simp [Y]

/-- The seam before an inner column. -/
theorem X_mid (r : ℕ) {s : ℕ} (hs : 1 ≤ s) (hsn : s < G.n) :
    G.X r s = ∑ j ∈ Finset.range s, G.w j - ∑ i ∈ Finset.Ioc 0 (min r (G.n - 1)), G.l i s := by
  rw [X, if_neg (show s ≠ 0 by omega), if_neg (show ¬G.n ≤ s by omega)]

/-- The seam below an inner row. -/
theorem Y_mid {r : ℕ} (hr : 1 ≤ r) (hrn : r < G.n) (s : ℕ) :
    G.Y r s = r - ∑ j ∈ Finset.Ioc 0 (min s (G.n - 1)), G.lam r j * G.l r j := by
  rw [Y, if_neg (show r ≠ 0 by omega), if_neg (show ¬G.n ≤ r by omega)]

/-- **The run of a junction.** -/
theorem X_run {r s : ℕ} (hr : 1 ≤ r) (hrn : r < G.n) (hs : 1 ≤ s) (hsn : s < G.n) :
    G.X (r - 1) s - G.X r s = G.l r s := by
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rw [Nat.add_sub_cancel, G.X_mid _ hs hsn, G.X_mid _ hs hsn,
    show min r (G.n - 1) = r by omega, show min (r + 1) (G.n - 1) = r + 1 by omega,
    Finset.sum_Ioc_succ_top (Nat.zero_le r)]
  ring

/-- **The drop of a junction.** -/
theorem Y_run {r s : ℕ} (hr : 1 ≤ r) (hrn : r < G.n) (hs : 1 ≤ s) (hsn : s < G.n) :
    G.Y r (s - 1) - G.Y r s = G.lam r s * G.l r s := by
  obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  rw [Nat.add_sub_cancel, G.Y_mid hr hrn, G.Y_mid hr hrn,
    show min s (G.n - 1) = s by omega, show min (s + 1) (G.n - 1) = s + 1 by omega,
    Finset.sum_Ioc_succ_top (Nat.zero_le s)]
  ring

/-- The seam after the first column of an upper row. -/
theorem X_one {t : ℕ} (ht : 1 ≤ t) (htn : t < G.n) :
    G.X t 1 = G.w 0 - ∑ i ∈ Finset.Ioc 0 t, G.l i 1 := by
  rw [G.X_mid t le_rfl (by omega), show min t (G.n - 1) = t by omega, Finset.sum_range_one]

/-! ## The conditions on the parameters -/

/-- The conditions on the parameters: the widths are within `η` of `1` and add up to `n`, the runs
are positive and at most `ρ`, the slopes are positive and at most `M`. -/
structure OK (η ρ M : ℝ) : Prop where
  n3 : 3 ≤ G.n
  wsum : ∑ s ∈ Finset.range G.n, G.w s = G.n
  wη : ∀ s, s < G.n → |G.w s - 1| ≤ η
  l_pos : ∀ r s, 1 ≤ r → r < G.n → 1 ≤ s → s < G.n → 0 < G.l r s
  l_le : ∀ r s, 1 ≤ r → r < G.n → 1 ≤ s → s < G.n → G.l r s ≤ ρ
  lam_pos : ∀ r s, 1 ≤ r → r < G.n → 1 ≤ s → s < G.n → 0 < G.lam r s
  lam_le : ∀ r s, 1 ≤ r → r < G.n → 1 ≤ s → s < G.n → G.lam r s ≤ M
  small : (G.n : ℝ) * (η + ρ + M * ρ) < 1 / 100

/-- The distance of the seams from the integers. -/
def β (η ρ M : ℝ) : ℝ := G.n * (η + ρ + M * ρ)

/-- The bound `βN` of `PT.Good`. -/
theorem βN {η ρ M : ℝ} (hs : 120 * (G.n : ℝ) ^ 3 * (η + ρ + M * ρ) ≤ 1) :
    4 * G.β η ρ M * (G.tmpl.W : ℝ) ^ 2 ≤ 1 / 30 := by
  show 4 * (G.n * (η + ρ + M * ρ)) * (G.n : ℝ) ^ 2 ≤ 1 / 30
  linarith

namespace OK

variable {G} {η ρ M : ℝ} (h : G.OK η ρ M)
include h

theorem η0 : 0 ≤ η := (abs_nonneg _).trans (h.wη 0 (by have := h.n3; omega))

theorem ρ0 : 0 ≤ ρ :=
  (h.l_pos 1 1 le_rfl (by have := h.n3; omega) le_rfl (by have := h.n3; omega)).le.trans
    (h.l_le 1 1 le_rfl (by have := h.n3; omega) le_rfl (by have := h.n3; omega))

theorem M0 : 0 ≤ M :=
  (h.lam_pos 1 1 le_rfl (by have := h.n3; omega) le_rfl (by have := h.n3; omega)).le.trans
    (h.lam_le 1 1 le_rfl (by have := h.n3; omega) le_rfl (by have := h.n3; omega))

theorem β0 : 0 ≤ G.β η ρ M := by
  have := h.η0; have := h.ρ0; have := h.M0
  unfold β; positivity

/-- The seams of the bottom row. -/
theorem X_bot {s : ℕ} (hs : s ≤ G.n) : G.X 0 s = ∑ j ∈ Finset.range s, G.w j := by
  unfold X
  split_ifs with h1 h2
  · subst h1; simp
  · rw [le_antisymm hs h2, h.wsum]
  · simp

theorem sum_w {s : ℕ} (hs : s ≤ G.n) : |∑ j ∈ Finset.range s, G.w j - s| ≤ G.n * η := by
  have e : ∑ j ∈ Finset.range s, G.w j - s = ∑ j ∈ Finset.range s, (G.w j - 1) := by
    rw [Finset.sum_sub_distrib]; simp
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ η fun j hj => h.wη j ?_).trans ?_)
  · rw [Finset.mem_range] at hj; omega
  · rw [Finset.card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) h.η0

theorem sum_l (r : ℕ) {s : ℕ} (hs : 1 ≤ s) (hsn : s < G.n) :
    0 ≤ ∑ i ∈ Finset.Ioc 0 (min r (G.n - 1)), G.l i s ∧
      ∑ i ∈ Finset.Ioc 0 (min r (G.n - 1)), G.l i s ≤ G.n * ρ := by
  have hm : ∀ i ∈ Finset.Ioc 0 (min r (G.n - 1)), 1 ≤ i ∧ i < G.n := fun i hi => by
    rw [Finset.mem_Ioc] at hi; omega
  refine ⟨Finset.sum_nonneg fun i hi => (h.l_pos i s (hm i hi).1 (hm i hi).2 hs hsn).le, ?_⟩
  refine (Finset.sum_le_card_nsmul _ _ ρ fun i hi =>
    h.l_le i s (hm i hi).1 (hm i hi).2 hs hsn).trans ?_
  rw [Nat.card_Ioc, nsmul_eq_mul]
  have : ((min r (G.n - 1) - 0 : ℕ) : ℝ) ≤ G.n := by
    exact_mod_cast (show min r (G.n - 1) - 0 ≤ G.n by omega)
  exact mul_le_mul_of_nonneg_right this h.ρ0

theorem sum_lam {r : ℕ} (hr : 1 ≤ r) (hrn : r < G.n) (s : ℕ) :
    0 ≤ ∑ j ∈ Finset.Ioc 0 (min s (G.n - 1)), G.lam r j * G.l r j ∧
      ∑ j ∈ Finset.Ioc 0 (min s (G.n - 1)), G.lam r j * G.l r j ≤ G.n * (M * ρ) := by
  have hm : ∀ j ∈ Finset.Ioc 0 (min s (G.n - 1)), 1 ≤ j ∧ j < G.n := fun j hj => by
    rw [Finset.mem_Ioc] at hj; omega
  refine ⟨Finset.sum_nonneg fun j hj => (mul_pos (h.lam_pos r j hr hrn (hm j hj).1 (hm j hj).2)
    (h.l_pos r j hr hrn (hm j hj).1 (hm j hj).2)).le, ?_⟩
  refine (Finset.sum_le_card_nsmul _ _ (M * ρ) fun j hj =>
    mul_le_mul (h.lam_le r j hr hrn (hm j hj).1 (hm j hj).2)
      (h.l_le r j hr hrn (hm j hj).1 (hm j hj).2)
      (h.l_pos r j hr hrn (hm j hj).1 (hm j hj).2).le h.M0).trans ?_
  rw [Nat.card_Ioc, nsmul_eq_mul]
  have : ((min s (G.n - 1) - 0 : ℕ) : ℝ) ≤ G.n := by
    exact_mod_cast (show min s (G.n - 1) - 0 ≤ G.n by omega)
  exact mul_le_mul_of_nonneg_right this (mul_nonneg h.M0 h.ρ0)

theorem nearX (r : ℕ) {s : ℕ} (hs : s ≤ G.n) : |G.X r s - s| ≤ G.β η ρ M := by
  have hβ : G.n * η + G.n * ρ ≤ G.β η ρ M := by
    have : (0 : ℝ) ≤ G.n * (M * ρ) := mul_nonneg G.n.cast_nonneg (mul_nonneg h.M0 h.ρ0)
    unfold β; linarith
  unfold X
  split_ifs with h1 h2
  · subst h1; simpa using h.β0
  · rw [le_antisymm hs h2, sub_self, abs_zero]; exact h.β0
  · have hw := abs_le.1 (h.sum_w hs)
    obtain ⟨l0, l1⟩ := h.sum_l r (s := s) (by omega) (by omega)
    rw [abs_le]; constructor <;> linarith

theorem nearY (s : ℕ) {r : ℕ} (hr : r ≤ G.n) : |G.Y r s - r| ≤ G.β η ρ M := by
  have hβ : G.n * (M * ρ) ≤ G.β η ρ M := by
    have : (0 : ℝ) ≤ G.n * (η + ρ) := mul_nonneg G.n.cast_nonneg (add_nonneg h.η0 h.ρ0)
    unfold β; linarith
  unfold Y
  split_ifs with h1 h2
  · subst h1; simpa using h.β0
  · rw [le_antisymm hr h2, sub_self, abs_zero]; exact h.β0
  · obtain ⟨l0, l1⟩ := h.sum_lam (r := r) (by omega) (by omega) s
    rw [abs_le]; constructor <;> linarith

/-- **The grid conditions.** -/
theorem gridOK : GridOK G.tmpl (G.β η ρ M) where
  W2 := by have := h.n3; show 2 ≤ G.n; omega
  H3 := h.n3
  X0 r := G.X_zero_right r
  XW r := by
    show G.X r G.n = G.n
    rw [X, if_neg (show G.n ≠ 0 by have := h.n3; omega), if_pos le_rfl]
  Y0 s := G.Y_zero_left s
  YH s := by
    show G.Y G.n s = G.n
    rw [Y, if_neg (show G.n ≠ 0 by have := h.n3; omega), if_pos le_rfl]
  nearX r _ hs := h.nearX r hs
  nearY _ s hr := h.nearY s hr
  β0 := h.β0
  β_lt := h.small
  stag r s h1 h2 h3 h4 := by
    show 0 < G.X (r - 1) s - G.X r s
    rw [G.X_run h1 h2 h3 h4]; exact h.l_pos r s h1 h2 h3 h4
  stagY r s h1 h2 h3 h4 := by
    show G.Y r (s - 1) - G.Y r s = G.lam r s * (G.X (r - 1) s - G.X r s)
    rw [G.X_run h1 h2 h3 h4, G.Y_run h1 h2 h3 h4]
  lam_pos := h.lam_pos

/-- **The bottom row is wider than the first column** (the field `wid` of `PT.Good`), as soon as
the first width plus `κ` is at most every other width. -/
theorem wid {κ : ℝ} (hw : ∀ t, 1 ≤ t → t < G.n → G.w 0 + κ ≤ G.w t) {τ : Tmpl}
    (hτ : τ = G.tmpl) :
    ∀ a b : Cell τ.D, (a 0 : ℕ) = 0 → (b 1 : ℕ) = 0 → (a 1 : ℕ) = b 0 → 1 ≤ (b 0 : ℕ) →
      τ.hi a 0 - τ.lo a 0 + κ < τ.hi b 0 - τ.lo b 0 := by
  subst hτ
  intro a b ha hb hab hb0
  have hbn : (b 0 : ℕ) < G.n := (b 0).isLt
  simp only [Tmpl.hi, Tmpl.lo, Matrix.cons_val_zero, ha, hb, hab, tmpl_X]
  rw [zero_add, G.X_one hb0 hbn, X_zero_right, h.X_bot hbn.le, h.X_bot (by omega),
    Finset.sum_range_succ]
  have hpos : 0 < ∑ i ∈ Finset.Ioc 0 (b 0 : ℕ), G.l i 1 := by
    refine Finset.sum_pos (fun i hi => ?_) ⟨1, by rw [Finset.mem_Ioc]; omega⟩
    rw [Finset.mem_Ioc] at hi
    exact h.l_pos i 1 (by omega) (by omega) le_rfl (by have := h.n3; omega)
  linarith [hw _ hb0 hbn]

end OK

/-- **Every junction has a run of at least `wm`** (the field `wF` of `PT.Good`). -/
theorem wF {wm : ℝ} (hl : ∀ r s, 1 ≤ r → r < G.n → 1 ≤ s → s < G.n → wm ≤ G.l r s) {π : PT}
    (hπ : π.g = G.tmpl) : ∀ r s, π.Jn r s → wm ≤ π.g.X (r - 1) s - π.g.X r s := by
  rintro r s ⟨h1, h2, h3, h4⟩
  rw [hπ] at h2 h4 ⊢
  rw [tmpl_X, G.X_run h1 h2 h3 h4]
  exact hl r s h1 h2 h3 h4

/-! ## Standard widths -/

/-- The standard widths: `1 + (2 s - (n - 1)) η`, increasing by `2 η` from column to column and
adding up to `n`. -/
def wStd (n : ℕ) (η : ℝ) (s : ℕ) : ℝ := 1 + (2 * (s : ℝ) - ((n : ℝ) - 1)) * η

theorem sum_two_mul (n : ℕ) : ∑ s ∈ Finset.range n, 2 * (s : ℝ) = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem wStd_sum (n : ℕ) (η : ℝ) : ∑ s ∈ Finset.range n, wStd n η s = n := by
  have e : ∀ s ∈ Finset.range n, wStd n η s = 1 + η * (2 * (s : ℝ)) - η * ((n : ℝ) - 1) :=
    fun s _ => by unfold wStd; ring
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_two_mul, Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    nsmul_eq_mul]
  ring

theorem wStd_near {n : ℕ} {η : ℝ} (hη : 0 ≤ η) {s : ℕ} (hs : s < n) :
    |wStd n η s - 1| ≤ n * η := by
  have h1 : (s : ℝ) + 1 ≤ n := by exact_mod_cast hs
  have h0 : (0 : ℝ) ≤ s := s.cast_nonneg
  unfold wStd
  rw [abs_le]; constructor <;> nlinarith

theorem wStd_gap {n : ℕ} {η : ℝ} (hη : 0 ≤ η) {t : ℕ} (ht : 1 ≤ t) :
    wStd n η 0 + 2 * η ≤ wStd n η t := by
  have : (1 : ℝ) ≤ t := by exact_mod_cast ht
  unfold wStd
  push_cast
  nlinarith

end GridPar

end

end Hull.Per
