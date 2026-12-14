import Per.RigFace
import Per.RigTag

/-!
# The two fillers on the hypotenuse of the pocket

The hypotenuse of the pocket runs from `Z1 = (0, -12 N / 5)` along `dH = (17 N / 12, 17 N / 5)`;
`nH = (-12, 5)` points into the pocket. The strip estimate over it (`facing_hyp`), with the other
shrunken pieces and the two other exterior half-planes as obstacles, shows that almost every point
of it faces a row parallel to it. If the only such template rows are the hypotenuses of the two
fillers, every facing parameter lies in the window of one filler (`faces_hyp`). Two windows that
cover `[0, 1]` up to measure `γ` start at its ends and meet (`two_windows`). Hence the fillers sit
in the displayed order or in the reversed one, up to `3 γ` along the hypotenuse (`fillers`).
-/

namespace Hull.Per

open Hull.Cham MeasureTheory Set Matrix
open scoped ENNReal

noncomputable section

/-! ## Two windows -/

section Windows

variable {F1 F2 : Set ℝ} {a1 a2 ℓ1 ℓ2 γ : ℝ} (hγ : 0 ≤ γ)
  (hF1 : ∀ u ∈ F1, a1 ≤ u ∧ u ≤ a1 + ℓ1) (hF2 : ∀ u ∈ F2, a2 ≤ u ∧ u ≤ a2 + ℓ2)
  (hcov : volume {u ∈ Icc (0 : ℝ) 1 | u ∉ F1 ∧ u ∉ F2} ≤ ENNReal.ofReal γ)
include hγ hF1 hF2 hcov

/-- The covering inequality on a subinterval `[p, q]` of `[0, 1]`. -/
theorem cov_J {p q : ℝ} (hp : 0 ≤ p) (hq : q ≤ 1) :
    q - p ≤ γ + max (min (a1 + ℓ1) q - max a1 p) 0 + max (min (a2 + ℓ2) q - max a2 p) 0 := by
  have hsub : Icc p q ⊆ {u ∈ Icc (0 : ℝ) 1 | u ∉ F1 ∧ u ∉ F2} ∪
      (Icc a1 (a1 + ℓ1) ∩ Icc p q) ∪ (Icc a2 (a2 + ℓ2) ∩ Icc p q) := by
    intro u hu
    by_cases h1 : u ∈ F1
    · left; right; exact ⟨hF1 u h1, hu⟩
    · by_cases h2 : u ∈ F2
      · right; exact ⟨hF2 u h2, hu⟩
      · left; left; exact ⟨⟨hp.trans hu.1, hu.2.trans hq⟩, h1, h2⟩
  have h := (measure_mono (μ := volume) hsub).trans ((measure_union_le _ _).trans
    (add_le_add (measure_union_le _ _) le_rfl))
  rw [Real.volume_Icc, Icc_inter_Icc, Icc_inter_Icc, Real.volume_Icc, Real.volume_Icc] at h
  have h' := h.trans (add_le_add (add_le_add hcov
    (ENNReal.ofReal_le_ofReal (le_max_left _ 0))) (ENNReal.ofReal_le_ofReal (le_max_left _ 0)))
  rw [← ENNReal.ofReal_add hγ (le_max_right _ _),
    ← ENNReal.ofReal_add (add_nonneg hγ (le_max_right _ _)) (le_max_right _ _),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (add_nonneg hγ (le_max_right _ _))
      (le_max_right _ _))] at h'
  exact h'

/-- The case where the first window comes first. -/
theorem windows_le (hℓ1 : 2 * γ < ℓ1) (hℓ2 : 2 * γ < ℓ2) (hsum : ℓ1 + ℓ2 ≤ 1) (h12 : a1 ≤ a2) :
    |a1| ≤ γ ∧ |a2 - (a1 + ℓ1)| ≤ 2 * γ := by
  have hγ1 : γ < 1 := by linarith
  -- the start
  have h1 : a1 ≤ γ := by
    by_contra hc
    push Not at hc
    have := cov_J hγ hF1 hF2 hcov (p := 0) (q := min a1 1) le_rfl (min_le_right _ _)
    have e1 : max (min (a1 + ℓ1) (min a1 1) - max a1 0) 0 = 0 := by
      apply max_eq_right
      have : min (a1 + ℓ1) (min a1 1) ≤ a1 := (min_le_right _ _).trans (min_le_left _ _)
      linarith [le_max_left a1 0]
    have e2 : max (min (a2 + ℓ2) (min a1 1) - max a2 0) 0 = 0 := by
      apply max_eq_right
      have : min (a2 + ℓ2) (min a1 1) ≤ a1 := (min_le_right _ _).trans (min_le_left _ _)
      linarith [le_max_left a2 0]
    rw [e1, e2] at this
    rcases min_cases a1 1 with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at this <;> linarith
  have h2 : -γ ≤ a1 := by
    by_contra hc
    push Not at hc
    have := cov_J hγ hF1 hF2 hcov (p := 0) (q := 1) le_rfl le_rfl
    have e1 : max (min (a1 + ℓ1) 1 - max a1 0) 0 ≤ max (a1 + ℓ1) 0 := by
      apply max_le_max _ le_rfl
      have := min_le_left (a1 + ℓ1) 1
      have := le_max_right a1 0
      linarith
    have e2 : max (min (a2 + ℓ2) 1 - max a2 0) 0 ≤ ℓ2 := by
      apply max_le _ (by linarith)
      have := min_le_left (a2 + ℓ2) 1
      have := le_max_left a2 0
      linarith
    rcases max_cases (a1 + ℓ1) 0 with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at e1 <;> linarith
  -- no gap after the first window
  have h3 : a2 ≤ a1 + ℓ1 + γ := by
    by_contra hc
    push Not at hc
    have hq : a1 + ℓ1 ≤ min a2 1 := le_min (by linarith) (by linarith)
    have := cov_J hγ hF1 hF2 hcov (p := a1 + ℓ1) (q := min a2 1) (by linarith)
      (min_le_right _ _)
    have e1 : max (min (a1 + ℓ1) (min a2 1) - max a1 (a1 + ℓ1)) 0 = 0 := by
      apply max_eq_right
      have := min_le_left (a1 + ℓ1) (min a2 1)
      have := le_max_right a1 (a1 + ℓ1)
      linarith
    have e2 : max (min (a2 + ℓ2) (min a2 1) - max a2 (a1 + ℓ1)) 0 = 0 := by
      apply max_eq_right
      have := (min_le_right (a2 + ℓ2) (min a2 1)).trans (min_le_left a2 1)
      have := le_max_left a2 (a1 + ℓ1)
      linarith
    rw [e1, e2] at this
    rcases min_cases a2 1 with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at this <;> linarith
  -- no overlap
  have h4 : a1 + ℓ1 - 2 * γ ≤ a2 := by
    by_contra hc
    push Not at hc
    set M := max (a1 + ℓ1) (a2 + ℓ2) with hM
    have hM1 : M < 1 - γ := max_lt (by linarith) (by linarith)
    have hM0 : 0 ≤ max M 0 := le_max_right _ _
    have := cov_J hγ hF1 hF2 hcov (p := max M 0) (q := 1) hM0 le_rfl
    have e1 : max (min (a1 + ℓ1) 1 - max a1 (max M 0)) 0 = 0 := by
      apply max_eq_right
      have := min_le_left (a1 + ℓ1) 1
      have := (le_max_left M 0).trans (le_max_right a1 (max M 0))
      have := le_max_left (a1 + ℓ1) (a2 + ℓ2)
      linarith
    have e2 : max (min (a2 + ℓ2) 1 - max a2 (max M 0)) 0 = 0 := by
      apply max_eq_right
      have := min_le_left (a2 + ℓ2) 1
      have := (le_max_left M 0).trans (le_max_right a2 (max M 0))
      have := le_max_right (a1 + ℓ1) (a2 + ℓ2)
      linarith
    rw [e1, e2] at this
    rcases max_cases M 0 with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at this <;> linarith
  exact ⟨abs_le.2 ⟨h2, h1⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

omit hγ hF1 hF2 hcov in
/-- **Two windows.** If the parameters of `[0, 1]` outside `F1 ∪ F2` have measure at most `γ`,
`F i` lies in the window `[a i, a i + ℓ i]`, and the windows are not too short, then one window
starts at `0` and the other where it ends. -/
theorem two_windows (hγ : 0 ≤ γ) (hℓ1 : 2 * γ < ℓ1) (hℓ2 : 2 * γ < ℓ2) (hsum : ℓ1 + ℓ2 ≤ 1)
    (hF1 : ∀ u ∈ F1, a1 ≤ u ∧ u ≤ a1 + ℓ1) (hF2 : ∀ u ∈ F2, a2 ≤ u ∧ u ≤ a2 + ℓ2)
    (hcov : volume {u ∈ Icc (0 : ℝ) 1 | u ∉ F1 ∧ u ∉ F2} ≤ ENNReal.ofReal γ) :
    (|a1| ≤ γ ∧ |a2 - (a1 + ℓ1)| ≤ 2 * γ) ∨ (|a2| ≤ γ ∧ |a1 - (a2 + ℓ2)| ≤ 2 * γ) := by
  rcases le_total a1 a2 with h | h
  · exact Or.inl (windows_le hγ hF1 hF2 hcov hℓ1 hℓ2 hsum h)
  · refine Or.inr (windows_le hγ hF2 hF1 ?_ hℓ2 hℓ1 (by linarith) h)
    refine le_trans (measure_mono fun u (hu : u ∈ {u ∈ Icc (0 : ℝ) 1 | u ∉ F2 ∧ u ∉ F1}) =>
      (⟨hu.1, hu.2.2, hu.2.1⟩ : u ∈ {u ∈ Icc (0 : ℝ) 1 | u ∉ F1 ∧ u ∉ F2})) hcov

end Windows

/-! ## The hypotenuse -/

namespace PT

variable (π : PT)

/-- The two half-planes outside the pocket other than the one beyond the hypotenuse. -/
def extH : Fin 2 → RRep := ![[(![1, 0], 0)], [(![0, -1], -π.N)]]

/-- The lower end of the hypotenuse, its direction and the inward normal. -/
def Z1 : P := ![0, -(12 * π.N / 5)]
def dH : P := ![17 * π.N / 12, 17 * π.N / 5]
def nH : P := ![-12, 5]

theorem dH_nH : π.dH ⬝ᵥ PT.nH = 0 := by
  rw [nH, dotProduct_comm, dot_vec]; simp only [dH, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

omit π in
theorem nH_nH : PT.nH ⬝ᵥ PT.nH = 169 := by
  rw [nH, dot_vec]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

theorem pt0 (u s : ℝ) : pt π.Z1 π.dH PT.nH u s 0 = u * (17 * π.N / 12) - 12 * s := by
  simp [pt, Z1, dH, nH]; ring

theorem pt1 (u s : ℝ) : pt π.Z1 π.dH PT.nH u s 1 = -(12 * π.N / 5) + u * (17 * π.N / 5) + 5 * s := by
  simp [pt, Z1, dH, nH]; ring

/-- A point of the line of the hypotenuse, by its abscissa. -/
theorem dH_on_line {x : P} (hN : π.N ≠ 0) (hx : 12 * x 0 - 5 * x 1 = 12 * π.N) :
    π.dH ⬝ᵥ x = π.dH ⬝ᵥ π.Z1 + 12 * x 0 / (17 * π.N) * (π.dH ⬝ᵥ π.dH) := by
  rw [dH, dot_vec, dot_vec, dot_vec]
  simp only [Z1, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hx1 : x 1 = (12 * x 0 - 12 * π.N) / 5 := by linarith
  rw [hx1]
  field_simp
  ring

theorem nH_on_line {x : P} (hx : 12 * x 0 - 5 * x 1 = 12 * π.N) : PT.nH ⬝ᵥ x = PT.nH ⬝ᵥ π.Z1 := by
  rw [nH, dot_vec, dot_vec]
  simp only [Z1, Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith

theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

theorem mem_extH0 {y : P} : y ∈ HSet (π.extH 0) ↔ y 0 ≤ 0 := by
  simp [extH, HSet]

theorem mem_extH1 {y : P} : y ∈ HSet (π.extH 1) ↔ π.N ≤ y 1 := by
  simp [extH, HSet]

end PT

/-! ## Separation of slopes from the hypotenuse -/

/-- Bounds on the slope parameters of the template: no row other than the hypotenuses of the
fillers is nearly parallel to the hypotenuse, and all normals are bounded by `M`. -/
structure PT.Sep (π : PT) (M : ℝ) : Prop where
  M2 : 2 ≤ M
  lam : ∀ r s, 1 ≤ r → r < π.g.H → 1 ≤ s → s < π.g.W → 0 < π.g.lam r s ∧ π.g.lam r s ≤ M
  aL : ∀ i, 0 ≤ π.g.aL i ∧ π.g.aL i ≤ 1 / 3
  aR : ∀ i, 0 ≤ π.g.aR i ∧ π.g.aR i ≤ 1 / 3
  sg : ∀ b, 3 ≤ π.sg b ∧ π.sg b ≤ M
  gL : ∀ c, 0 ≤ π.gL c ∧ π.gL c ≤ 2
  gR : ∀ c, 0 ≤ π.gR c ∧ π.gR c ≤ 2
  fL : ∀ c, 0 ≤ π.fL c ∧ π.fL c ≤ 2
  fR : ∀ c, 0 ≤ π.fR c ∧ π.fR c ≤ 2

theorem sep_of {a b M : ℝ} (h : 1 ≤ |5 * a + 12 * b|) (ha : |a| ≤ M) (hb : |b| ≤ M) :
    1 ≤ |5 * a + 12 * b| ∧ |a| ≤ M ∧ |b| ≤ M := ⟨h, ha, hb⟩

/-- **Separation.** A kind other than the hypotenuse is not parallel to it. -/
theorem Tg.sep {π : PT} {M : ℝ} (hS : π.Sep M) {j : PPc π} {q : P × ℝ} {T : Tg π}
    (hI : T.Info j q) (hT : T ≠ .hyp) :
    1 ≤ |5 * T.nrm 0 + 12 * T.nrm 1| ∧ |T.nrm 0| ≤ M ∧ |T.nrm 1| ≤ M := by
  have hM := hS.M2
  have h1 : |(1 : ℝ)| ≤ M := by rw [abs_one]; linarith
  have hm1 : |(-1 : ℝ)| ≤ M := by rw [abs_neg, abs_one]; linarith
  have h0 : |(0 : ℝ)| ≤ M := by rw [abs_zero]; linarith
  have hsmall : ∀ x : ℝ, 0 ≤ x → x ≤ 2 → |x| ≤ M ∧ |-x| ≤ M := fun x h0 h2 =>
    ⟨by rw [abs_of_nonneg h0]; linarith, by rw [abs_neg, abs_of_nonneg h0]; linarith⟩
  cases T with
  | ax v =>
    fin_cases v <;> simp only [Tg.nrm, Tg.axv] <;> simp <;>
      exact ⟨by linarith, by linarith⟩
  | hyp => exact absurd rfl hT
  | bl r s =>
    obtain ⟨k, -, h0k, h1k, hr, hs, -⟩ := hI
    have hk0 : (k 0 : ℕ) < π.g.W := (k 0).isLt
    have hk1 : (k 1 : ℕ) < π.g.H := (k 1).isLt
    obtain ⟨hl0, hlM⟩ := hS.lam r s hr (by omega) hs (by omega)
    simp only [Tg.nrm, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨?_, by rw [abs_neg, abs_of_pos hl0]; exact hlM, hm1⟩
    rw [abs_of_neg (by linarith)]; linarith
  | tr r s =>
    obtain ⟨k, -, h0k, h1k, hr, hs, -⟩ := hI
    have hk0 : (k 0 : ℕ) < π.g.W := (k 0).isLt
    have hk1 : (k 1 : ℕ) < π.g.H := (k 1).isLt
    obtain ⟨hl0, hlM⟩ := hS.lam r s (by omega) hr (by omega) hs
    simp only [Tg.nrm, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨?_, by rw [abs_of_pos hl0]; exact hlM, h1⟩
    rw [abs_of_pos (by linarith)]; linarith
  | cLlo i =>
    obtain ⟨a0, a1⟩ := hS.aL i
    simp only [Tg.nrm, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by rw [abs_of_neg (by linarith)]; linarith, hm1, (hsmall _ a0 (by linarith)).1⟩
  | cLup i =>
    obtain ⟨a0, a1⟩ := hS.aL i
    simp only [Tg.nrm, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by rw [abs_of_neg (by linarith)]; linarith, hm1, (hsmall _ a0 (by linarith)).2⟩
  | cRlo i =>
    obtain ⟨a0, a1⟩ := hS.aR i
    simp only [Tg.nrm, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by rw [abs_of_pos (by linarith)]; linarith, h1, (hsmall _ a0 (by linarith)).1⟩
  | cRup i =>
    obtain ⟨a0, a1⟩ := hS.aR i
    simp only [Tg.nrm, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by rw [abs_of_pos (by linarith)]; linarith, h1, (hsmall _ a0 (by linarith)).2⟩
  | aLlo i =>
    obtain ⟨a0, a1⟩ := hS.aL i
    simp only [Tg.nrm, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by rw [abs_of_pos (by linarith)]; linarith, h1, (hsmall _ a0 (by linarith)).2⟩
  | aLup i =>
    obtain ⟨a0, a1⟩ := hS.aL i
    simp only [Tg.nrm, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by rw [abs_of_pos (by linarith)]; linarith, h1, (hsmall _ a0 (by linarith)).1⟩
  | aRlo i =>
    obtain ⟨a0, a1⟩ := hS.aR i
    simp only [Tg.nrm, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by rw [abs_of_neg (by linarith)]; linarith, hm1, (hsmall _ a0 (by linarith)).2⟩
  | aRup i =>
    obtain ⟨a0, a1⟩ := hS.aR i
    simp only [Tg.nrm, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by rw [abs_of_neg (by linarith)]; linarith, hm1, (hsmall _ a0 (by linarith)).1⟩
  | slot b =>
    obtain ⟨a0, a1⟩ := hS.sg b
    simp only [Tg.nrm, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by rw [abs_of_pos (by linarith)]; linarith, by rw [abs_of_pos (by linarith)]; exact a1,
      hm1⟩
  | plg b =>
    obtain ⟨a0, a1⟩ := hS.sg b
    simp only [Tg.nrm, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by rw [abs_of_neg (by linarith)]; linarith,
      by rw [abs_neg, abs_of_pos (by linarith)]; exact a1, h1⟩
  | cLi c =>
    obtain ⟨a0, a1⟩ := hS.gL c
    simp only [Tg.nrm, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by rw [abs_of_pos (by linarith)]; linarith, (hsmall _ a0 a1).2, h1⟩
  | cLo c =>
    obtain ⟨a0, a1⟩ := hS.fL c
    simp only [Tg.nrm, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by rw [abs_of_pos (by linarith)]; linarith, (hsmall _ a0 a1).1, h1⟩
  | cRi c =>
    obtain ⟨a0, a1⟩ := hS.gR c
    simp only [Tg.nrm, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by rw [abs_of_pos (by linarith)]; linarith, (hsmall _ a0 a1).1, h1⟩
  | cRo c =>
    obtain ⟨a0, a1⟩ := hS.fR c
    simp only [Tg.nrm, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by rw [abs_of_pos (by linarith)]; linarith, (hsmall _ a0 a1).2, h1⟩
  | tLi c =>
    obtain ⟨a0, a1⟩ := hS.gL c
    simp only [Tg.nrm, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by rw [abs_of_neg (by linarith)]; linarith, (hsmall _ a0 a1).1, hm1⟩
  | tLo c =>
    obtain ⟨a0, a1⟩ := hS.fL c
    simp only [Tg.nrm, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by rw [abs_of_neg (by linarith)]; linarith, (hsmall _ a0 a1).2, hm1⟩
  | tRi c =>
    obtain ⟨a0, a1⟩ := hS.gR c
    simp only [Tg.nrm, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by rw [abs_of_neg (by linarith)]; linarith, (hsmall _ a0 a1).2, hm1⟩
  | tRo c =>
    obtain ⟨a0, a1⟩ := hS.fR c
    simp only [Tg.nrm, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by rw [abs_of_neg (by linarith)]; linarith, (hsmall _ a0 a1).1, hm1⟩

/-- The rows of the template parallel to the hypotenuse are those of the two fillers. -/
def PT.HypPar (π : PT) : Prop :=
  ∀ j, ∀ q ∈ π.L0 j, q.1 ⬝ᵥ π.dH = 0 → (j = .fLow ∨ j = .fRight) ∧ q = (![12, -5], 12 * π.N)

theorem PT.dot_dH (π : PT) (a : P) : a ⬝ᵥ π.dH = 17 * π.N / 60 * (5 * a 0 + 12 * a 1) := by
  rw [dot_two]; simp only [PT.dH, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

theorem PT.dot_nH (a : P) : a ⬝ᵥ PT.nH = -12 * a 0 + 5 * a 1 := by
  rw [dot_two]; simp only [PT.nH, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

section Sep

variable {π : PT} {M : ℝ}

theorem PT.hypPar (hT : π.g.nT = 0) (hS : π.Sep M) (hN : 0 < π.N) : π.HypPar := by
  intro j q hq hqd
  obtain ⟨T, hTn, hI⟩ := census hT hq
  by_cases hh : T = .hyp
  · subst hh; exact hI
  · exfalso
    have h1 := (Tg.sep hS hI hh).1
    rw [hTn, π.dot_dH] at hqd
    rcases mul_eq_zero.1 hqd with h | h
    · have : (0 : ℝ) < 17 * π.N / 60 := by positivity
      linarith
    · rw [h, abs_zero] at h1; linarith

theorem PT.lam_hyp (hT : π.g.nT = 0) (hS : π.Sep M) (hN : 0 < π.N) :
    ∀ j, ∀ q ∈ π.L0 j, q.1 ⬝ᵥ π.dH ≠ 0 → |q.1 ⬝ᵥ PT.nH| ≤ 60 * M / π.N * |q.1 ⬝ᵥ π.dH| := by
  intro j q hq hqd
  obtain ⟨T, hTn, hI⟩ := census hT hq
  have hh : T ≠ .hyp := by
    rintro rfl
    apply hqd
    rw [hTn, π.dot_dH]
    simp only [Tg.nrm, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  obtain ⟨h1, ha, hb⟩ := Tg.sep hS hI hh
  rw [hTn, π.dot_dH, PT.dot_nH, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 17 * π.N / 60)]
  have e : 60 * M / π.N * (17 * π.N / 60 * |5 * T.nrm 0 + 12 * T.nrm 1|) =
      17 * M * |5 * T.nrm 0 + 12 * T.nrm 1| := by field_simp
  rw [e]
  have hM := hS.M2
  calc |-12 * T.nrm 0 + 5 * T.nrm 1| ≤ 12 * |T.nrm 0| + 5 * |T.nrm 1| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]; norm_num
    _ ≤ 17 * M * 1 := by linarith
    _ ≤ 17 * M * |5 * T.nrm 0 + 12 * T.nrm 1| :=
        mul_le_mul_of_nonneg_left h1 (by linarith)

theorem PT.lam_hypE (hS : π.Sep M) (hN : 0 < π.N) :
    ∀ i, ∀ q ∈ π.extH i, q.1 ⬝ᵥ π.dH ≠ 0 → |q.1 ⬝ᵥ PT.nH| ≤ 60 * M / π.N * |q.1 ⬝ᵥ π.dH| := by
  have hM := hS.M2
  intro i q hq _
  rcases PT.fin2_cases i with rfl | rfl
  · simp only [PT.extH, Matrix.cons_val_zero, List.mem_singleton] at hq
    subst hq
    rw [π.dot_dH, PT.dot_nH]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have e : 60 * M / π.N * |17 * π.N / 60 * (5 * 1 + 12 * 0)| = 85 * M := by
      rw [abs_of_pos (by positivity)]; field_simp; ring
    rw [e]; norm_num; linarith
  · simp [PT.extH] at hq
    subst hq
    rw [π.dot_dH, PT.dot_nH]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have e : 60 * M / π.N * |17 * π.N / 60 * (5 * 0 + 12 * -1)| = 204 * M := by
      rw [abs_of_neg (by nlinarith)]; field_simp; ring
    rw [e]; norm_num; linarith

end Sep

namespace Cfg

variable {π : PT} (C : Cfg π)

/-- The obstacles seen from the hypotenuse. -/
def obsH : PPc π ⊕ Fin 2 → RRep
  | .inl j => C.V j
  | .inr i => π.extH i

/-- The offset of a filler from its place, in the frame of the hypotenuse. -/
def DH (j : PPc π) : P := C.t j + C.s • (C.c j - π.Z1)

variable {C} {r : ℝ}

/-- **The strip estimate over the hypotenuse.** -/
theorem facing_hyp (hC : C.OK r) (hN : 0 < π.N) {t Λ A : ℝ} (ht : 0 < t) (hA0 : 0 ≤ A)
    (hA : volume (HSet π.pocket \ ⋃ k, HSet (C.V k)) ≤ ENNReal.ofReal A)
    (hΛ : ∀ j, ∀ q ∈ π.L0 j, q.1 ⬝ᵥ π.dH ≠ 0 → |q.1 ⬝ᵥ PT.nH| ≤ Λ * |q.1 ⬝ᵥ π.dH|)
    (hΛe : ∀ i, ∀ q ∈ π.extH i, q.1 ⬝ᵥ π.dH ≠ 0 → |q.1 ⬝ᵥ PT.nH| ≤ Λ * |q.1 ⬝ᵥ π.dH|)
    (hΛ0 : 0 ≤ Λ) :
    volume {u ∈ Icc (0 : ℝ) 1 | ¬ Faces C.obsH π.Z1 π.dH PT.nH t u} ≤
      ENNReal.ofReal (A / (|π.dH 0 * PT.nH 1 - PT.nH 0 * π.dH 1| * t) +
        (∑ k, ((C.obsH k).length : ℝ)) * (t * Λ)) := by
  refine strip C.obsH hA0 ht ?_ ?_ hΛ0 ?_ ?_
  · simp only [PT.dH, PT.nH, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [abs_pos]; nlinarith
  · intro k q hq hqd
    rcases k with j | i
    · simp only [obsH] at hq
      obtain ⟨q₀, hq₀, rfl⟩ := C.mem_V.1 hq
      exact hΛ j q₀ hq₀ hqd
    · exact hΛe i q hq hqd
  · intro u hu
    refine ⟨1, one_pos, fun s hs hocc => ?_⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 hocc
    have e0 := π.pt0 u s
    have e1 := π.pt1 u s
    rcases k with j | i
    · have := (PT.mem_pocket.1 (hC.inside j hk)).2.2
      rw [e0, e1] at this
      nlinarith [hs.2]
    · rcases PT.fin2_cases i with rfl | rfl
      · have := π.mem_extH0.1 hk
        rw [e0] at this
        nlinarith [hu.1, hs.2]
      · have := π.mem_extH1.1 hk
        rw [e1] at this
        nlinarith [hu.2, hs.2]
  · refine le_trans (measure_mono ?_) hA
    rintro y ⟨⟨u, hu, s, hs, rfl⟩, hocc⟩
    have hnot : ∀ k, pt π.Z1 π.dH PT.nH u s ∉ HSet (C.obsH k) := fun k h =>
      hocc (mem_iUnion.2 ⟨k, h⟩)
    have e0 := π.pt0 u s
    have e1 := π.pt1 u s
    refine ⟨?_, ?_⟩
    · rw [PT.mem_pocket]
      have h0 : ¬ _ := fun h => hnot (.inr 0) (π.mem_extH0.2 h)
      have h1 : ¬ _ := fun h => hnot (.inr 1) (π.mem_extH1.2 h)
      push Not at h0 h1
      rw [e0] at h0 ⊢; rw [e1] at h1 ⊢
      refine ⟨by linarith, by linarith, by nlinarith [hs.1]⟩
    · rw [mem_iUnion]
      rintro ⟨j, hj⟩
      exact hnot (.inl j) hj

/-- The parameters at which the hypotenuse faces the filler `j`. -/
def FH (C : Cfg π) (t : ℝ) (j : PPc π) : Set ℝ :=
  {u | ∃ s' ∈ Icc 0 t, ∃ x ∈ HSet (π.L0 j), 12 * x 0 - 5 * x 1 = 12 * π.N ∧
    pt π.Z1 π.dH PT.nH u s' = C.mp j x}

/-- **What the hypotenuse faces.** -/
theorem faces_hyp (hs1 : C.s < 1) (hN : 0 < π.N) (hpar : π.HypPar) {t u : ℝ}
    (hf : Faces C.obsH π.Z1 π.dH PT.nH t u) : u ∈ C.FH t .fLow ∨ u ∈ C.FH t .fRight := by
  obtain ⟨k, q, hq, hqd, hqn, s', hs', hin, htight⟩ := hf
  rcases k with j | i
  · simp only [obsH] at hq hin
    obtain ⟨q₀, hq₀, rfl⟩ := C.mem_V.1 hq
    obtain ⟨hj, rfl⟩ := hpar j q₀ hq₀ hqd
    rw [C.hSet_V hs1] at hin
    obtain ⟨x, hx, hpx⟩ := hin
    have e := C.dot_mp (k := j) (![12, -5], 12 * π.N) x
    rw [hpx] at e
    simp only at htight
    rw [htight, sub_self] at e
    have h1s : (1 - C.s) ≠ 0 := by linarith
    have hxl : (![12, -5] : P) ⬝ᵥ x = 12 * π.N := by
      rcases mul_eq_zero.1 e.symm with h | h
      · exact absurd h h1s
      · linarith
    rw [dot_vec] at hxl
    have hmem : u ∈ C.FH t j := ⟨s', hs', x, hx, by linarith, hpx.symm⟩
    rcases hj with rfl | rfl
    · exact Or.inl hmem
    · exact Or.inr hmem
  · exfalso
    rcases PT.fin2_cases i with rfl | rfl
    · simp only [obsH, PT.extH, Matrix.cons_val_zero, List.mem_singleton] at hq
      rw [hq] at hqd
      simp only [PT.dH, dot_vec, Matrix.cons_val_zero, Matrix.cons_val_one] at hqd
      nlinarith
    · simp [obsH, PT.extH] at hq
      rw [hq] at hqd
      simp only [PT.dH, dot_vec, Matrix.cons_val_zero, Matrix.cons_val_one] at hqd
      nlinarith

/-- The position of a facing parameter in the window of the filler. -/
theorem FH_eq (hN : 0 < π.N) {t u : ℝ} {j : PPc π} (hu : u ∈ C.FH t j) :
    ∃ s' ∈ Icc 0 t, ∃ x ∈ HSet (π.L0 j), 12 * x 0 - 5 * x 1 = 12 * π.N ∧
      u = (1 - C.s) * (12 * x 0 / (17 * π.N)) + π.dH ⬝ᵥ C.DH j / (π.dH ⬝ᵥ π.dH) ∧
      PT.nH ⬝ᵥ C.DH j = 169 * s' := by
  obtain ⟨s', hs', x, hx, hxl, hpx⟩ := hu
  refine ⟨s', hs', x, hx, hxl, ?_, ?_⟩
  · have hdd : 0 < π.dH ⬝ᵥ π.dH := by
      simp only [PT.dH, dot_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      positivity
    have e := congrArg (fun y => π.dH ⬝ᵥ y) hpx
    simp only [pt, mp, DH, dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul,
      π.dH_nH] at e ⊢
    rw [π.dH_on_line hN.ne' hxl] at e
    apply mul_right_cancel₀ hdd.ne'
    rw [add_mul, div_mul_cancel₀ _ hdd.ne']
    linear_combination e
  · have e := congrArg (fun y => PT.nH ⬝ᵥ y) hpx
    simp only [pt, mp, DH, dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul,
      dotProduct_comm PT.nH π.dH, π.dH_nH, PT.nH_nH] at e ⊢
    rw [π.nH_on_line hxl] at e
    linarith

/-- The along-hypotenuse coordinate of the offset of a filler. -/
def al (C : Cfg π) (j : PPc π) : ℝ := π.dH ⬝ᵥ C.DH j / (π.dH ⬝ᵥ π.dH)

theorem FH_low (hs : C.OK r) (hN : 0 < π.N) {t u : ℝ} (hu : u ∈ C.FH t .fLow) :
    C.al .fLow ≤ u ∧ u ≤ C.al .fLow + (1 - C.s) * (12 / 17) := by
  obtain ⟨s', -, x, hx, hxl, hu, -⟩ := C.FH_eq hN hu
  have hx' := π.mem_fLow.1 hx
  have hv0 : 0 ≤ 12 * x 0 / (17 * π.N) := by have := hx'.1; positivity
  have hv1 : 12 * x 0 / (17 * π.N) ≤ 12 / 17 := by
    rw [div_le_iff₀ (by positivity)]; linarith [hx'.2.1]
  have h1s : 0 ≤ 1 - C.s := by linarith [hs.s1]
  rw [hu, al]
  constructor
  · nlinarith
  · nlinarith

theorem FH_right (hs : C.OK r) (hN : 0 < π.N) {t u : ℝ} (hu : u ∈ C.FH t .fRight) :
    C.al .fRight + (1 - C.s) * (12 / 17) ≤ u ∧
      u ≤ C.al .fRight + (1 - C.s) * (12 / 17) + (1 - C.s) * (5 / 17) := by
  obtain ⟨s', -, x, hx, hxl, hu, -⟩ := C.FH_eq hN hu
  have hx' := π.mem_fRight.1 hx
  have hv0 : 12 / 17 ≤ 12 * x 0 / (17 * π.N) := by
    rw [le_div_iff₀ (by positivity)]; linarith [hx'.1]
  have hv1 : 12 * x 0 / (17 * π.N) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]; linarith [hx'.2.1]
  have h1s : 0 ≤ 1 - C.s := by linarith [hs.s1]
  rw [hu, al]
  constructor
  · nlinarith
  · nlinarith

/-- The error of the strip estimate over the hypotenuse. -/
def gH (C : Cfg π) (A t M : ℝ) : ℝ :=
  A / (|π.dH 0 * PT.nH 1 - PT.nH 0 * π.dH 1| * t) +
    (∑ k, ((C.obsH k).length : ℝ)) * (t * (60 * M / π.N))

/-- **The fillers.** Up to `3 γ` along the hypotenuse, the fillers sit in the displayed order or
in the reversed one, and each is pushed at most `t` off the hypotenuse. -/
theorem fillers (hC : C.OK r) (hT : π.g.nT = 0) {M : ℝ} (hS : π.Sep M) (hN : 0 < π.N)
    {t A : ℝ} (ht : 0 < t) (hA0 : 0 ≤ A)
    (hA : volume (HSet π.pocket \ ⋃ k, HSet (C.V k)) ≤ ENNReal.ofReal A)
    (hγ : 2 * C.gH A t M < (1 - C.s) * (5 / 17)) :
    ((|C.al .fLow| ≤ C.gH A t M ∧ |C.al .fRight| ≤ 3 * C.gH A t M) ∨
      (|C.al .fLow - (1 - C.s) * (5 / 17)| ≤ 3 * C.gH A t M ∧
        |C.al .fRight + (1 - C.s) * (12 / 17)| ≤ C.gH A t M)) ∧
    (0 ≤ PT.nH ⬝ᵥ C.DH .fLow ∧ PT.nH ⬝ᵥ C.DH .fLow ≤ 169 * t) ∧
    (0 ≤ PT.nH ⬝ᵥ C.DH .fRight ∧ PT.nH ⬝ᵥ C.DH .fRight ≤ 169 * t) := by
  set γ := C.gH A t M with hγdef
  have hM := hS.M2
  have hM0 : 0 ≤ M := by linarith
  have hγ0 : 0 ≤ γ := by
    rw [hγdef, gH]
    have : 0 ≤ ∑ k, ((C.obsH k).length : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have : 0 ≤ t * (60 * M / π.N) := by positivity
    positivity
  have h1s : 0 ≤ 1 - C.s := by linarith [hC.s1]
  have hcov0 := facing_hyp hC hN ht hA0 hA (π.lam_hyp hT hS hN) (π.lam_hypE hS hN)
    (by positivity)
  have hcov : volume {u ∈ Icc (0 : ℝ) 1 | u ∉ C.FH t .fLow ∧ u ∉ C.FH t .fRight} ≤
      ENNReal.ofReal γ := by
    refine le_trans (measure_mono ?_) hcov0
    rintro u ⟨hu0, hu1, hu2⟩
    refine ⟨hu0, fun hf => ?_⟩
    rcases faces_hyp hC.s1 hN (π.hypPar hT hS hN) hf with h | h
    · exact hu1 h
    · exact hu2 h
  have hℓ1 : 2 * γ < (1 - C.s) * (12 / 17) := by nlinarith
  have hsum : (1 - C.s) * (12 / 17) + (1 - C.s) * (5 / 17) ≤ 1 := by nlinarith [hC.s0]
  have hγ1 : γ < 1 / 2 := by nlinarith [hC.s0]
  -- both windows are met
  have hne1 : (C.FH t .fLow).Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty] at he
    rcases two_windows (a1 := 5) hγ0 hℓ1 hγ hsum (by simp [he]) (fun u hu => FH_right hC hN hu)
      hcov with h | h
    · rw [abs_of_pos (by norm_num : (0 : ℝ) < 5)] at h; linarith [h.1]
    · have := (abs_le.1 h.1).2; have := (abs_le.1 h.2).2; nlinarith
  have hne2 : (C.FH t .fRight).Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty] at he
    rcases two_windows (a2 := 5) hγ0 hℓ1 hγ hsum (fun u hu => FH_low hC hN hu) (by simp [he])
      hcov with h | h
    · have := (abs_le.1 h.1).2; have := (abs_le.1 h.2).2; nlinarith
    · rw [abs_of_pos (by norm_num : (0 : ℝ) < 5)] at h; linarith [h.1]
  refine ⟨?_, ?_, ?_⟩
  · rcases two_windows hγ0 hℓ1 hγ hsum (fun u hu => FH_low hC hN hu)
      (fun u hu => FH_right hC hN hu) hcov with h | h
    · refine Or.inl ⟨h.1, ?_⟩
      have := abs_le.1 h.1; have := abs_le.1 h.2
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · refine Or.inr ⟨?_, h.1⟩
      have := abs_le.1 h.1; have := abs_le.1 h.2
      exact abs_le.2 ⟨by linarith, by linarith⟩
  · obtain ⟨u, hu⟩ := hne1
    obtain ⟨s', hs', -, -, -, -, e⟩ := C.FH_eq hN hu
    rw [e]; exact ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
  · obtain ⟨u, hu⟩ := hne2
    obtain ⟨s', hs', -, -, -, -, e⟩ := C.FH_eq hN hu
    rw [e]; exact ⟨by linarith [hs'.1], by linarith [hs'.2]⟩

end Cfg

end

end Hull.Per
