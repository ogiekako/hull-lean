import Per.PLay
import Per.RigPlug

/-!
# The numeric conditions on a rational layout

`PLay.OK` collects the conditions on the rational data of a layout `L : PLay`, stated in `ℚ` so
that a concrete layout discharges them by rational arithmetic:

* the grid: side `N = 12 m + 6`, bottom widths within `η` of `1` adding up to `N`, the first width
  smaller than the others by `κ`, runs in `[wm, ρ]` and slopes in `[1, M]` at every interior
  junction, slopes of distinct junctions `δ` apart, and `120 N³ (η + ρ + M ρ) ≤ 1`;
* the anchors: the conditions of `PT.AncOK` and `3 ≤ ar i`;
* the cuts: the conditions of `PT.CutOK`, `4 ≤ cc c` and `wm ≤ gm`;
* the plugs: tiny legs, slopes in `[3, M]` and `δ` apart, two slots of a bit in distinct columns;
* the constants: `2 ≤ M`, `0 < δ`, `0 < wm ≤ 1 / 5`, `κ ≤ 1 / 50`.

From these, the template `L.pt` satisfies the hypotheses `PT.Good` and `PT.PlugOK` of the rigidity
theorem `pocket_rigid` (`OK.good`, `OK.plugOK`), with the grid distance `β = L.grid.β η ρ M` and
the area `L.Vs = 2 nB pl² / 3` of the small pieces. The only geometric facts beyond `GridPar.OK`
are the area of a plug (`PT.volume_plug_le`: it lies in a box `pl / 3` wide and `pl` high) and
the ratio of the depth of a cut triangle to its outer slope (`PT.wL_of`, `PT.wR_of`).
-/

namespace Hull.Per

open Hull.Cham MeasureTheory Set

noncomputable section

/-! ## The small pieces -/

namespace PT

variable {π : PT}

/-- **A plug lies in a box `pl / 3` wide and `pl` high** when its slope is at least `3`. -/
theorem plug_sub_box {b : Fin π.nB} {e : Fin 2} (hs : 3 ≤ π.sg b) :
    HSet (π.plug b e) ⊆ Icc ![π.px b e - π.pl / 3, 0] ![π.px b e, π.pl] := by
  intro y hy
  obtain ⟨h1, h2, h3⟩ := mem_plug.1 hy
  have h4 : 3 * (π.px b e - y 0) ≤ π.sg b * (π.px b e - y 0) :=
    mul_le_mul_of_nonneg_right hs (by linarith)
  have h5 : 0 ≤ π.sg b * (π.px b e - y 0) := by nlinarith
  refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    linarith

/-- **The area of a plug** is at most `pl² / 3`. -/
theorem volume_plug_le {b : Fin π.nB} {e : Fin 2} (hs : 3 ≤ π.sg b) (hp : 0 ≤ π.pl) :
    volume (HSet (π.plug b e)) ≤ ENNReal.ofReal (π.pl ^ 2 / 3) := by
  refine (measure_mono (plug_sub_box hs)).trans (le_of_eq ?_)
  rw [Real.volume_Icc_pi, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_sub_cancel, sub_zero]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- The small pieces are the plugs. -/
theorem sum_small_eq (f : PPc π → ENNReal) :
    ∑ j : PPc π, (if j.isSmall then f j else 0) = ∑ p : Fin π.nB × Fin 2, f (.plug p.1 p.2) := by
  refine (Fintype.sum_of_injective (fun p : Fin π.nB × Fin 2 => PPc.plug p.1 p.2) ?_
    (fun p => f (.plug p.1 p.2)) (fun j => if j.isSmall then f j else 0) ?_ ?_).symm
  · rintro ⟨b, e⟩ ⟨b', e'⟩ h
    simp only [PPc.plug.injEq] at h
    rw [h.1, h.2]
  · intro j hj
    cases j with
    | plug b e => exact absurd ⟨(b, e), rfl⟩ hj
    | _ => rfl
  · intro p
    rfl

/-- **The small pieces have area at most `2 nB v`** if every plug has area at most `v`. -/
theorem sum_small_le {v : ℝ}
    (hv : ∀ b e, volume (HSet (π.plug b e)) ≤ ENNReal.ofReal v) :
    ∑ j : PPc π, (if j.isSmall then volume (HSet (π.L0 j)) else 0) ≤
      ENNReal.ofReal (2 * π.nB * v) := by
  rw [sum_small_eq (fun j => volume (HSet (π.L0 j)))]
  refine (Finset.sum_le_sum fun p _ => hv p.1 p.2).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, show (2 : ℝ) * π.nB * v = ((π.nB * 2 : ℕ) : ℝ) * v by push_cast; ring,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]

/-! ## The cut triangles -/

/-- **The left triangle of a cut is deep enough** for its outer slope. -/
theorem wL_of {β gm δ wm : ℝ} (hG : GridOK π.g β) (hK : π.CutOK gm δ) (hw : wm ≤ gm)
    (hw0 : 0 ≤ wm) (c : Fin π.nC) : wm ≤ π.dL c / π.fL c := by
  obtain ⟨g1, -⟩ := hK.gL c
  obtain ⟨f1, f2⟩ := hK.fL c
  have hgap := (XT_gap hG (s := π.cc c) (by have := hK.cc2 c; omega)
    (by have := hK.ccW c; omega)).1
  have hβ := hG.β_lt
  have hgm : 0 ≤ gm := hw0.trans hw
  have e1 : gm * (1 - 2 * β) ≤ π.dL c := by
    unfold dL
    exact mul_le_mul g1 hgap (by linarith) (by linarith)
  have e2 : wm * π.fL c ≤ wm * (1 / 2) := mul_le_mul_of_nonneg_left f2 hw0
  have e3 : gm * β ≤ gm * (1 / 100) := mul_le_mul_of_nonneg_left hβ.le hgm
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- **The right triangle of a cut is deep enough** for its outer slope. -/
theorem wR_of {β gm δ wm : ℝ} (hG : GridOK π.g β) (hK : π.CutOK gm δ) (hw : wm ≤ gm)
    (hw0 : 0 ≤ wm) (c : Fin π.nC) : wm ≤ π.dR c / π.fR c := by
  obtain ⟨g1, -⟩ := hK.gR c
  obtain ⟨f1, f2⟩ := hK.fR c
  have hgap := (XT_gap hG (s := π.cc c + 1) (by omega) (by have := hK.ccW c; omega)).1
  rw [Nat.add_sub_cancel] at hgap
  have hβ := hG.β_lt
  have hgm : 0 ≤ gm := hw0.trans hw
  have e1 : gm * (1 - 2 * β) ≤ π.dR c := by
    unfold dR
    exact mul_le_mul g1 hgap (by linarith) (by linarith)
  have e2 : wm * π.fR c ≤ wm * (1 / 2) := mul_le_mul_of_nonneg_left f2 hw0
  have e3 : gm * β ≤ gm * (1 / 100) := mul_le_mul_of_nonneg_left hβ.le hgm
  rw [le_div_iff₀ (by linarith)]
  linarith

end PT

/-! ## The conditions on the layout -/

namespace PLay

variable (L : PLay)

/-- An inequality of rationals, cast to the reals (push the casts with `push_cast` after). -/
theorem qle {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ b := Rat.cast_le.2 h

theorem qlt {a b : ℚ} (h : a < b) : (a : ℝ) < b := Rat.cast_lt.2 h

/-- The interior junctions of the layout (as `PT.Jn` for `L.pt`). -/
def Jn (r s : ℕ) : Prop := 1 ≤ r ∧ r < L.N ∧ 1 ≤ s ∧ s < L.N

/-- The area bound of the small pieces (the plugs). -/
def Vs : ℝ := 2 * L.nB * L.pl ^ 2 / 3

/-- **The numeric conditions on a rational layout**, under which the template `L.pt` satisfies
the hypotheses of `pocket_rigid` with grid distance `L.grid.β η ρ M`, least cut slope `gm`,
separation `δ`, slope bound `M`, least run `wm` and width margin `κ`. -/
structure OK (η ρ M gm δ wm κ : ℚ) : Prop where
  /-- The side is `12 m + 6`. -/
  six : ∃ m : ℕ, L.N = 12 * m + 6
  /-- The bottom widths add up to `N`. -/
  wsum : ∑ s ∈ Finset.range L.N, L.w s = L.N
  /-- The bottom widths are within `η` of `1`. -/
  wη : ∀ s, s < L.N → |L.w s - 1| ≤ η
  /-- The first bottom width is the smallest, by `κ`. -/
  wid : ∀ t, 1 ≤ t → t < L.N → L.w 0 + κ ≤ L.w t
  /-- The runs at the junctions are in `[wm, ρ]`. -/
  l : ∀ r s, L.Jn r s → wm ≤ L.l r s ∧ L.l r s ≤ ρ
  /-- The slopes at the junctions are in `[1, M]`. -/
  lam : ∀ r s, L.Jn r s → 1 ≤ L.lam r s ∧ L.lam r s ≤ M
  /-- Distinct junctions have slopes `δ` apart. -/
  lamI : ∀ r s r' s', L.Jn r s → L.Jn r' s' → (r ≠ r' ∨ s ≠ s') →
    δ ≤ |L.lam r s - L.lam r' s'|
  /-- The seams are close to the integers. -/
  small : 120 * (L.N : ℚ) ^ 3 * (η + ρ + M * ρ) ≤ 1
  /-- The left anchor slopes. -/
  aL : ∀ i, δ ≤ L.aL i ∧ L.aL i * M ≤ 1 / 2 ∧ L.aL i ≤ 1 / 5
  /-- The right anchor slopes. -/
  aR : ∀ i, δ ≤ L.aR i ∧ L.aR i * M ≤ 1 / 2 ∧ L.aR i ≤ 1 / 5
  aLi : ∀ i i', i ≠ i' → δ ≤ |L.aL i - L.aL i'|
  aRi : ∀ i i', i ≠ i' → δ ≤ |L.aR i - L.aR i'|
  aLR : ∀ i i', δ ≤ |L.aL i - L.aR i'|
  /-- The anchors are above the third row ... -/
  ar3 : ∀ i, 3 ≤ L.ar i
  /-- ... and below the top row. -/
  arN : ∀ i, L.ar i + 2 ≤ L.N
  /-- Anchors at distinct seams are two rows apart. -/
  sepa : ∀ i i', i ≠ i' → L.ar i + 2 ≤ L.ar i' ∨ L.ar i' + 2 ≤ L.ar i
  /-- The central seams of the cuts. -/
  cc4 : ∀ c, 4 ≤ L.cc c
  ccN : ∀ c, L.cc c + 2 ≤ L.N
  /-- Distinct cuts use disjoint columns. -/
  sepc : ∀ c c', c ≠ c' → L.cc c + 4 ≤ L.cc c' ∨ L.cc c' + 4 ≤ L.cc c
  /-- The inner and outer slopes of the cuts. -/
  gL : ∀ c, gm ≤ L.gL c ∧ L.gL c ≤ 1 / 8
  gR : ∀ c, gm ≤ L.gR c ∧ L.gR c ≤ 1 / 8
  fL : ∀ c, 1 / 4 ≤ L.fL c ∧ L.fL c ≤ 1 / 2
  fR : ∀ c, 1 / 4 ≤ L.fR c ∧ L.fR c ≤ 1 / 2
  gLi : ∀ c c', c ≠ c' → δ ≤ |L.gL c - L.gL c'|
  gRi : ∀ c c', c ≠ c' → δ ≤ |L.gR c - L.gR c'|
  fLi : ∀ c c', c ≠ c' → δ ≤ |L.fL c - L.fL c'|
  fRi : ∀ c c', c ≠ c' → δ ≤ |L.fR c - L.fR c'|
  δg : δ ≤ gm
  δ8 : δ ≤ 1 / 8
  /-- The least run is at most the least inner cut slope. -/
  wg : wm ≤ gm
  /-- The plugs are tiny. -/
  pl0 : 0 < L.pl
  pl1 : L.pl ≤ 1 / 10
  /-- The plug slopes. -/
  sg : ∀ b, 3 ≤ L.sg b ∧ L.sg b ≤ M
  sgi : ∀ b b', b ≠ b' → δ ≤ |L.sg b - L.sg b'|
  /-- The two slots of a bit are in distinct columns of the grid. -/
  sce : ∀ b, L.sc b 0 ≠ L.sc b 1
  scN : ∀ b e, L.sc b e < L.N
  M2 : 2 ≤ M
  δ0 : 0 < δ
  wm0 : 0 < wm
  wm5 : wm ≤ 1 / 5
  κ1 : κ ≤ 1 / 50

/-! ## The template in terms of the layout -/

@[simp] theorem pt_W : L.pt.g.W = L.N := rfl
@[simp] theorem pt_H : L.pt.g.H = L.N := rfl
@[simp] theorem pt_lam (r s : ℕ) : L.pt.g.lam r s = (L.lam r s : ℝ) := rfl
@[simp] theorem pt_ar (i : Fin L.nA) : L.pt.g.ar i = L.ar i := rfl
@[simp] theorem pt_aL (i : Fin L.nA) : L.pt.g.aL i = (L.aL i : ℝ) := rfl
@[simp] theorem pt_aR (i : Fin L.nA) : L.pt.g.aR i = (L.aR i : ℝ) := rfl
@[simp] theorem pt_sg (b : Fin L.nB) : L.pt.sg b = (L.sg b : ℝ) := rfl
@[simp] theorem pt_pl : L.pt.pl = (L.pl : ℝ) := rfl
@[simp] theorem pt_cc (c : Fin L.nC) : L.pt.cc c = L.cc c := rfl
@[simp] theorem pt_gL (c : Fin L.nC) : L.pt.gL c = (L.gL c : ℝ) := rfl
@[simp] theorem pt_gR (c : Fin L.nC) : L.pt.gR c = (L.gR c : ℝ) := rfl
@[simp] theorem pt_fL (c : Fin L.nC) : L.pt.fL c = (L.fL c : ℝ) := rfl
@[simp] theorem pt_fR (c : Fin L.nC) : L.pt.fR c = (L.fR c : ℝ) := rfl
@[simp] theorem pt_sc (b : Fin L.nB) (e : Fin 2) : L.pt.sc b e = L.sc b e := rfl

theorem pt_Jn {r s : ℕ} : L.pt.Jn r s ↔ L.Jn r s := Iff.rfl

/-- The distance of the seams from the integers is rational. -/
theorem β_cast (η ρ M : ℚ) :
    L.grid.β η ρ M = (((L.N : ℚ) * (η + ρ + M * ρ) : ℚ) : ℝ) := by
  unfold GridPar.β
  push_cast
  rfl

namespace OK

variable {L} {η ρ M gm δ wm κ : ℚ} (h : L.OK η ρ M gm δ wm κ)
include h

/-! ## Elementary consequences -/

theorem N6 : 6 ≤ L.N := by obtain ⟨m, hm⟩ := h.six; omega

theorem jn11 : L.Jn 1 1 := by have := h.N6; exact ⟨le_rfl, by omega, le_rfl, by omega⟩

theorem η0 : 0 ≤ η := (abs_nonneg _).trans (h.wη 0 (by have := h.N6; omega))

theorem ρ0 : 0 ≤ ρ := h.wm0.le.trans ((h.l 1 1 h.jn11).1.trans (h.l 1 1 h.jn11).2)

theorem M0 : 0 ≤ M := by linarith [h.M2]

theorem gm0 : 0 < gm := h.δ0.trans_le h.δg

/-- The sum `η + ρ + M ρ` is nonnegative. -/
theorem sum0 : 0 ≤ η + ρ + M * ρ := by
  have := h.η0; have := h.ρ0; have := h.M0; positivity

/-- The condition `small` of `GridPar.OK`, in `ℚ`. -/
theorem smallQ : (L.N : ℚ) * (η + ρ + M * ρ) < 1 / 100 := by
  have hN : (6 : ℚ) ≤ L.N := by exact_mod_cast h.N6
  have hx := h.sum0
  have hNx : 0 ≤ (L.N : ℚ) * (η + ρ + M * ρ) := by positivity
  have h36 : (36 : ℚ) ≤ (L.N : ℚ) ^ 2 := by nlinarith
  have := mul_le_mul_of_nonneg_right h36 hNx
  nlinarith [h.small]

/-! ## The grid -/

/-- **The grid parameters satisfy `GridPar.OK`.** -/
theorem gridPar : L.grid.OK η ρ M where
  n3 := by have := h.N6; simp only [grid_n]; omega
  wsum := by
    show ∑ s ∈ Finset.range L.N, (L.w s : ℝ) = L.N
    exact_mod_cast h.wsum
  wη s hs := by
    show |(L.w s : ℝ) - 1| ≤ η
    exact_mod_cast h.wη s hs
  l_pos r s h1 h2 h3 h4 := by
    show (0 : ℝ) < L.l r s
    exact_mod_cast h.wm0.trans_le (h.l r s ⟨h1, h2, h3, h4⟩).1
  l_le r s h1 h2 h3 h4 := by
    show (L.l r s : ℝ) ≤ ρ
    exact_mod_cast (h.l r s ⟨h1, h2, h3, h4⟩).2
  lam_pos r s h1 h2 h3 h4 := by
    show (0 : ℝ) < L.lam r s
    exact_mod_cast zero_lt_one.trans_le (h.lam r s ⟨h1, h2, h3, h4⟩).1
  lam_le r s h1 h2 h3 h4 := by
    show (L.lam r s : ℝ) ≤ M
    exact_mod_cast (h.lam r s ⟨h1, h2, h3, h4⟩).2
  small := by
    have := qlt h.smallQ
    push_cast at this
    exact this

/-- The grid conditions of the template. -/
theorem gridOK : GridOK L.pt.g (L.grid.β η ρ M) := h.gridPar.gridOK

/-- **The distance of the seams from the integers** is at most `1 / (120 N²)`. -/
theorem β_le : L.grid.β η ρ M ≤ 1 / (120 * (L.N : ℝ) ^ 2) := by
  have hN : (0 : ℝ) < L.N := by exact_mod_cast (show 0 < L.N by have := h.N6; omega)
  have hs : 120 * (L.N : ℝ) ^ 3 * ((η : ℝ) + ρ + M * ρ) ≤ 1 := by exact_mod_cast h.small
  rw [le_div_iff₀ (by positivity)]
  show (L.N : ℝ) * ((η : ℝ) + ρ + M * ρ) * (120 * (L.N : ℝ) ^ 2) ≤ 1
  linarith

/-! ## The parts of `PT.Good` -/

/-- The covering conditions. -/
theorem coverOK : L.pt.CoverOK (L.grid.β η ρ M) where
  grid := h.gridOK
  sq := rfl
  nT := rfl
  aL_pos i := by
    rw [pt_aL]; exact_mod_cast h.δ0.trans_le (h.aL i).1
  aR_pos i := by
    rw [pt_aR]; exact_mod_cast h.δ0.trans_le (h.aR i).1
  sg_pos b := by
    rw [pt_sg]; exact_mod_cast (by norm_num : (0 : ℚ) < 3).trans_le (h.sg b).1
  gL_pos c := by
    rw [pt_gL]; exact_mod_cast h.gm0.le.trans (h.gL c).1
  gR_pos c := by
    rw [pt_gR]; exact_mod_cast h.gm0.le.trans (h.gR c).1
  fL_pos c := by
    rw [pt_fL]; exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1 / 4).trans (h.fL c).1
  fR_pos c := by
    rw [pt_fR]; exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1 / 4).trans (h.fR c).1

/-- The design of the cuts. -/
theorem cutOK : L.pt.CutOK gm δ where
  cc2 c := by rw [pt_cc]; have := h.cc4 c; omega
  ccW c := h.ccN c
  gL c := by
    have a1 := qle (h.gL c).1; have a2 := qle (h.gL c).2; push_cast at a2; exact ⟨a1, a2⟩
  gR c := by
    have a1 := qle (h.gR c).1; have a2 := qle (h.gR c).2; push_cast at a2; exact ⟨a1, a2⟩
  fL c := by
    have a1 := qle (h.fL c).1; have a2 := qle (h.fL c).2; push_cast at a1 a2; exact ⟨a1, a2⟩
  fR c := by
    have a1 := qle (h.fR c).1; have a2 := qle (h.fR c).2; push_cast at a1 a2; exact ⟨a1, a2⟩
  gLi c c' hc := by rw [pt_gL, pt_gL]; exact_mod_cast h.gLi c c' hc
  gRi c c' hc := by rw [pt_gR, pt_gR]; exact_mod_cast h.gRi c c' hc
  fLi c c' hc := by rw [pt_fL, pt_fL]; exact_mod_cast h.fLi c c' hc
  fRi c c' hc := by rw [pt_fR, pt_fR]; exact_mod_cast h.fRi c c' hc
  lam1 r s hj := by rw [pt_lam]; exact_mod_cast (h.lam r s hj).1
  lamI r s r' s' hj hj' hne := by
    rw [pt_lam, pt_lam]; exact_mod_cast h.lamI r s r' s' hj hj' hne
  δ0 := by exact_mod_cast h.δ0
  δg := by exact_mod_cast h.δg
  δ8 := by have := qle h.δ8; push_cast at this; exact this
  sepc := h.sepc

/-- The separation from the hypotenuse. -/
theorem sep : L.pt.Sep M where
  M2 := by exact_mod_cast h.M2
  lam r s h1 h2 h3 h4 := by
    rw [pt_lam]
    obtain ⟨a1, a2⟩ := h.lam r s ⟨h1, h2, h3, h4⟩
    exact ⟨by exact_mod_cast zero_lt_one.trans_le a1, by exact_mod_cast a2⟩
  aL i := by
    have a1 := qle (h.δ0.le.trans (h.aL i).1)
    have a3 := qle ((h.aL i).2.2.trans (by norm_num : (1 / 5 : ℚ) ≤ 1 / 3))
    push_cast at a1 a3
    exact ⟨a1, a3⟩
  aR i := by
    have a1 := qle (h.δ0.le.trans (h.aR i).1)
    have a3 := qle ((h.aR i).2.2.trans (by norm_num : (1 / 5 : ℚ) ≤ 1 / 3))
    push_cast at a1 a3
    exact ⟨a1, a3⟩
  sg b := by rw [pt_sg]; exact_mod_cast h.sg b
  gL c := by
    have a1 := qle (h.gm0.le.trans (h.gL c).1)
    have a2 := qle ((h.gL c).2.trans (by norm_num : (1 / 8 : ℚ) ≤ 2))
    push_cast at a1 a2
    exact ⟨a1, a2⟩
  gR c := by
    have a1 := qle (h.gm0.le.trans (h.gR c).1)
    have a2 := qle ((h.gR c).2.trans (by norm_num : (1 / 8 : ℚ) ≤ 2))
    push_cast at a1 a2
    exact ⟨a1, a2⟩
  fL c := by
    have a1 := qle ((by norm_num : (0 : ℚ) ≤ 1 / 4).trans (h.fL c).1)
    have a2 := qle ((h.fL c).2.trans (by norm_num : (1 / 2 : ℚ) ≤ 2))
    push_cast at a1 a2
    exact ⟨a1, a2⟩
  fR c := by
    have a1 := qle ((by norm_num : (0 : ℚ) ≤ 1 / 4).trans (h.fR c).1)
    have a2 := qle ((h.fR c).2.trans (by norm_num : (1 / 2 : ℚ) ≤ 2))
    push_cast at a1 a2
    exact ⟨a1, a2⟩

/-- The design of the anchors. -/
theorem ancOK : L.pt.AncOK M δ where
  aL i := by
    have a1 := qle (h.aL i).1; have a2 := qle (h.aL i).2.1; have a3 := qle (h.aL i).2.2
    push_cast at a2 a3
    exact ⟨a1, a2, a3⟩
  aR i := by
    have a1 := qle (h.aR i).1; have a2 := qle (h.aR i).2.1; have a3 := qle (h.aR i).2.2
    push_cast at a2 a3
    exact ⟨a1, a2, a3⟩
  aLi i i' hi := by rw [pt_aL, pt_aL]; exact_mod_cast h.aLi i i' hi
  aRi i i' hi := by rw [pt_aR, pt_aR]; exact_mod_cast h.aRi i i' hi
  aLR i i' := by rw [pt_aL, pt_aR]; exact_mod_cast h.aLR i i'
  ar1 i := by rw [pt_ar]; have := h.ar3 i; omega
  arH i := h.arN i
  sepa i i' hi := h.sepa i i' hi
  δ0 := by exact_mod_cast h.δ0
  δ2 := by
    have := qle (h.δ8.trans (by norm_num : (1 / 8 : ℚ) ≤ 1 / 2)); push_cast at this; exact this

/-- The plugs have area at most `pl² / 3` each. -/
theorem volume_plug (b : Fin L.nB) (e : Fin 2) :
    volume (HSet (L.pt.plug b e)) ≤ ENNReal.ofReal ((L.pl : ℝ) ^ 2 / 3) := by
  have hs : 3 ≤ L.pt.sg b := by rw [pt_sg]; exact_mod_cast (h.sg b).1
  have hp : 0 ≤ L.pt.pl := by rw [pt_pl]; exact_mod_cast h.pl0.le
  exact PT.volume_plug_le hs hp

/-- The small pieces have area at most `Vs`. -/
theorem small_le :
    ∑ j : PPc L.pt, (if j.isSmall then volume (HSet (L.pt.L0 j)) else 0) ≤
      ENNReal.ofReal L.Vs := by
  refine (PT.sum_small_le h.volume_plug).trans (le_of_eq ?_)
  unfold Vs
  congr 1
  show 2 * (L.nB : ℝ) * ((L.pl : ℝ) ^ 2 / 3) = 2 * L.nB * L.pl ^ 2 / 3
  ring

/-! ## The hypotheses of `pocket_rigid` -/

/-- **The template satisfies the design conditions `PT.Good`.** -/
theorem good : L.pt.Good (L.grid.β η ρ M) gm δ M wm κ L.Vs where
  cov := h.coverOK
  cut := h.cutOK
  sep := h.sep
  ar3 i := h.ar3 i
  cc4 c := h.cc4 c
  six := h.six
  βN := L.grid.βN (by exact_mod_cast h.small)
  wm0 := by exact_mod_cast h.wm0
  wm2 := by
    have := qle (h.wm5.trans (by norm_num : (1 / 5 : ℚ) ≤ 1 / 2)); push_cast at this; exact this
  wL := PT.wL_of h.gridOK h.cutOK (by exact_mod_cast h.wg) (by exact_mod_cast h.wm0.le)
  wR := PT.wR_of h.gridOK h.cutOK (by exact_mod_cast h.wg) (by exact_mod_cast h.wm0.le)
  wF := L.grid.wF (fun r s h1 h2 h3 h4 => by
    show (wm : ℝ) ≤ L.l r s
    exact_mod_cast (h.l r s ⟨h1, h2, h3, h4⟩).1) rfl
  wid := h.gridPar.wid (fun t h1 h2 => by
    show (L.w 0 : ℝ) + κ ≤ L.w t
    exact_mod_cast h.wid t h1 h2) rfl
  κ1 := by have := qle h.κ1; push_cast at this; exact this
  anc := h.ancOK
  wA := by have := qle h.wm5; push_cast at this; exact this
  small := h.small_le
  Vs0 := by have := h.pl0; unfold Vs; positivity

/-- **The template satisfies the design conditions of the plugs `PT.PlugOK`.** -/
theorem plugOK : L.pt.PlugOK δ where
  pl0 := by rw [pt_pl]; exact_mod_cast h.pl0
  pl1 := by have := qle h.pl1; push_cast at this; exact this
  sgi b b' hb := by rw [pt_sg, pt_sg]; exact_mod_cast h.sgi b b' hb
  sce b := h.sce b
  scW b e := h.scN b e

end OK

end PLay

end

end Hull.Per
