import Per.CData
import Per.CPathS
import Per.CutSupp

/-!
# The intended placement of the perimeter output at a solution (completeness): the data

Let the signals `u` of the core system solve every test (with the plug bonuses `bonT` of a plug
choice `tall` on the bit tests), `|u a| ≤ 2`, with nonnegative outputs `u (hX p k)`, `u (hY p k)`.
The intended data `cdat` of the placement of the perimeter output (Per/CData.lean) are:

* the displacement of row `r`: `X r = xs U r`, with the ideal displacements `U a = ε α_a u_a`
  (`lenU`) on the rows `3a + 2` (`+U a`) and `3a + 3` (`-U a`), `0` on the unpaired rows;
* the height of the cell `(s, r)`: the ideal path value `V r s = Vp r s` with the floors
  `pfl tall` of the placement;
* the cut triangles at the nominal cut points `tL c = -8 ε u_c e(t_c)` and
  `tR c = 8 ε v_c e(t_{c+1})`, where `u_c = u (hX c k)`, `v_c = u (hY c k)`, `t_c = cutT σ c` and
  `e(t) = (edc t, eds t)`.

They satisfy the conditions `CPar` with `ξ = ε`, `ν = ε · 1024 (F + 50)` and `τ = 16 ε`
(`cdat_cpar`), under `RoofPar` and the numeric conditions `0 ≤ ε`, `26 ≤ F`, `ν + 2^14 ε ≤ p`,
`64 ε ≤ pl`, `2 ε ≤ wm`:

* `|U a| ≤ ε` since `α_a ≤ 1/2` (`lenU_abs_le`), so `|X r| ≤ ε` (`xs_abs_le`);
* `V` is monotone in `r` (`PathVal.Vp_succ`), bounded by `ν` (`Sys.Vp_bound`) and starts at the
  floors; at a designated junction the step is that of `Vp` (`PathVal.Vp_step`), at an
  undesignated one the recess `p` covers `2 ν + 2^14 · 2 ε` (`jn_le`);
* the slots: `flo (sc b e) + sh b e = 0` (`Sys.flo_slot`);
* the triangles rest exactly on the four values of each cut (`Sys.Vp_cut`, `cutL_alg`, `cutR_alg`);
* the tips and the cut corners are at most `20 N p + N p / 100 ≤ 1/40` above the rim (`RoofPar`).
-/

namespace Hull.Per

open Hull.Core Hull.Core.Expand PIneqs

noncomputable section

namespace CSpec

/-- `|8 ε x y| ≤ 16 ε` for `|x| ≤ 2`, `|y| ≤ 1`. -/
theorem abs_le16 {ε x y : ℝ} (hε : 0 ≤ ε) (hx : |x| ≤ 2) (hy : |y| ≤ 1) :
    |8 * ε * x * y| ≤ 16 * ε ∧ |-(8 * ε * x) * y| ≤ 16 * ε := by
  have h1 : |8 * ε * x * y| = 8 * ε * (|x| * |y|) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_nonneg hε]
    ring
  have h2 : |x| * |y| ≤ 2 * 1 := mul_le_mul hx hy (abs_nonneg _) (by norm_num)
  have h3 : |-(8 * ε * x) * y| = |8 * ε * x * y| := by rw [neg_mul, abs_neg]
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 8 * ε)
  rw [h3, h1]
  constructor <;> linarith

end CSpec

namespace Sys

variable {C : Instance} {k : ℕ} {σ αη : ℚ} {Pa : LPar}

/-! ## The data -/

/-- **The intended data** of the placement of the perimeter output at the signals `u`. -/
def cdat (C : Instance) (k : ℕ) (σ αη : ℚ) (Pa : LPar)
    (tall : Fin ((sys C k σ αη).play Pa).nB → Fin 2 → Bool) (u : ℕ → ℝ) :
    PLay.CData ((sys C k σ αη).play Pa) where
  X r := xs (nSig C k) (lenU αη Pa.ε u) r
  V r s := Vp ((sys C k σ αη).play Pa) (nSig C k) (lenU αη Pa.ε u)
    (fun s => (((sys C k σ αη).play Pa).pfl tall s : ℝ)) r s
  tL c := ![-(8 * (Pa.ε : ℝ) * u (hX C k c k)) * (edc (cutT σ c) : ℝ),
    -(8 * (Pa.ε : ℝ) * u (hX C k c k)) * (eds (cutT σ c) : ℝ)]
  tR c := ![8 * (Pa.ε : ℝ) * u (hY C k c k) * (edc (cutT σ ((c : ℕ) + 1)) : ℝ),
    8 * (Pa.ε : ℝ) * u (hY C k c k) * (eds (cutT σ ((c : ℕ) + 1)) : ℝ)]

/-! ## The displacements -/

/-- The ideal displacements are at most `ε`: `α_a ≤ 1/2` for `a < nS`. -/
theorem lenU_abs_le (h : SysPar C k σ αη Pa) {ε : ℝ} (hε : 0 ≤ ε) {u : ℕ → ℝ}
    (hu : ∀ a, |u a| ≤ 2) {a : ℕ} (ha : a < nSig C k) : |lenU αη ε u a| ≤ ε := by
  have hA0 : (0 : ℚ) ≤ 1 / 4 + αη * a := by have := h.αη0; positivity
  have hA1 : (1 / 4 + αη * a : ℚ) ≤ 1 / 2 := by
    have : αη * (a : ℚ) ≤ αη * nSig C k :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast ha.le) h.αη0.le
    linarith [h.αη1]
  have hA0' : (0 : ℝ) ≤ ((1 / 4 + αη * a : ℚ) : ℝ) := by exact_mod_cast hA0
  have hA1' : ((1 / 4 + αη * a : ℚ) : ℝ) ≤ 1 / 2 := by
    have := (Rat.cast_le (K := ℝ)).2 hA1
    rwa [show (((1 / 2 : ℚ)) : ℝ) = 1 / 2 by push_cast; ring] at this
  unfold lenU
  rw [abs_mul, abs_mul, abs_of_nonneg hε, abs_of_nonneg hA0']
  have h1 : ((1 / 4 + αη * a : ℚ) : ℝ) * |u a| ≤ 1 / 2 * 2 :=
    mul_le_mul hA1' (hu a) (abs_nonneg _) (by norm_num)
  have h2 := mul_le_mul_of_nonneg_left h1 hε
  linarith

/-- The row displacements are at most `ε`. -/
theorem xs_abs_le (h : SysPar C k σ αη Pa) {ε : ℝ} (hε : 0 ≤ ε) {u : ℕ → ℝ}
    (hu : ∀ a, |u a| ≤ 2) (r : ℕ) : |xs (nSig C k) (lenU αη ε u) r| ≤ ε := by
  unfold xs
  split_ifs with h1 h2
  · exact lenU_abs_le h hε hu (by omega)
  · rw [abs_neg]; exact lenU_abs_le h hε hu (by omega)
  · rw [abs_zero]; exact hε

/-! ## The cut directions -/

/-- The roof parameters of the cuts are small. -/
theorem cutT_small (hrp : RoofPar (sys C k σ αη) Pa) {j : ℕ} (hj : j ≤ nO C) :
    |cutT σ j| ≤ 1 / 8 := by
  have hcuts : (sys C k σ αη).cuts.length = nO C := length_cuts C k
  have h1 := hrp.abs_tIn_le (j := j) (by have := hrp.cuts; rw [hcuts] at this; omega)
  rw [GSys.tIn_of_le _ _ (by rw [hcuts]; exact hj)] at h1
  have h2 := hrp.p_le
  have h3 : |cutT σ j| ≤ Pa.p / 500 := h1
  linarith

/-- The directions of the cuts: `edc > 0`, `|edc| ≤ 1`, `|eds| ≤ 1`. -/
theorem cut_ed (hrp : RoofPar (sys C k σ αη) Pa) {j : ℕ} (hj : j ≤ nO C) :
    (0 : ℝ) < (edc (cutT σ j) : ℝ) ∧ |(edc (cutT σ j) : ℝ)| ≤ 1 ∧
      |(eds (cutT σ j) : ℝ)| ≤ 1 := by
  have ht := cutT_small hrp hj
  have e1 := edc_ge_half ht
  have e2 := edc_le_one (cutT σ j)
  have e3 := abs_eds_le (cutT σ j)
  have q1 : (0 : ℚ) < edc (cutT σ j) := by linarith
  have q2 : |edc (cutT σ j)| ≤ 1 := abs_le.2 ⟨by linarith, e2⟩
  have q3 : |eds (cutT σ j)| ≤ 1 := by linarith
  exact ⟨by exact_mod_cast q1, by exact_mod_cast q2, by exact_mod_cast q3⟩

/-! ## The junctions -/

/-- **The junction `(r + 1, s + 1)`**: at a designated junction the step of the path values, at
an undesignated one the recess `p ≥ ν + 2^14 ε`. -/
theorem jn_le (h : SysPar C k σ αη Pa) (hε : 0 ≤ Pa.ε) (hF : 0 ≤ Pa.F)
    (hp : Pa.ε * (1024 * (Pa.F + 50)) + 2 ^ 14 * Pa.ε ≤ Pa.p)
    (tall : Fin ((sys C k σ αη).play Pa).nB → Fin 2 → Bool) {u : ℕ → ℝ} (hu : ∀ a, |u a| ≤ 2)
    {r s : ℕ} (hr : r + 1 < Pa.N) (hs : s + 1 < Pa.N) :
    Vp ((sys C k σ αη).play Pa) (nSig C k) (lenU αη Pa.ε u)
        (fun s => (((sys C k σ αη).play Pa).pfl tall s : ℝ)) r s +
        (((sys C k σ αη).play Pa).lam (r + 1) (s + 1) : ℝ) *
          (xs (nSig C k) (lenU αη Pa.ε u) r - xs (nSig C k) (lenU αη Pa.ε u) (r + 1)) ≤
      Vp ((sys C k σ αη).play Pa) (nSig C k) (lenU αη Pa.ε u)
          (fun s => (((sys C k σ αη).play Pa).pfl tall s : ℝ)) (r + 1) (s + 1) +
        2 * (((sys C k σ αη).play Pa).odel true (r + 1) (s + 1) : ℝ) := by
  by_cases hd : ((sys C k σ αη).play Pa).des (r + 1) (s + 1) = true
  · have h1 := PathVal.Vp_step (nS := nSig C k) (U := lenU αη Pa.ε u)
      (fl := fun s => (((sys C k σ αη).play Pa).pfl tall s : ℝ)) hd
    rw [Nat.add_sub_cancel] at h1
    have e : ((sys C k σ αη).play Pa).odel true (r + 1) (s + 1) = 0 := by
      unfold PLay.odel; rw [if_pos hd]
    rw [e]; push_cast; linarith
  · have e : ((sys C k σ αη).play Pa).odel true (r + 1) (s + 1) = Pa.p := by
      unfold PLay.odel PLay.opc; rw [if_neg hd, if_pos rfl]; rfl
    have hsi : (sys C k σ αη).stepInfo (r + 1) (s + 1) = none := by
      rcases hsi : (sys C k σ αη).stepInfo (r + 1) (s + 1) with _ | ⟨a, x⟩
      · rfl
      · exact absurd (des_iff.2 ⟨a, x, hsi⟩) hd
    rw [e, GSys.play_lam_none Pa hsi]
    have l0 := Pa.lamU_ge (r + 1) (s + 1)
    have l1 := Pa.lamU_lt hr hs
    have hl0 : (0 : ℝ) ≤ (Pa.lamU (r + 1) (s + 1) : ℝ) := by
      exact_mod_cast (le_trans (by norm_num) l0)
    have hl1 : (Pa.lamU (r + 1) (s + 1) : ℝ) ≤ 2 ^ 14 := by exact_mod_cast l1.le
    have hε' : (0 : ℝ) ≤ Pa.ε := by exact_mod_cast hε
    have hx1 := abs_le.1 (xs_abs_le h hε' hu r)
    have hx2 := abs_le.1 (xs_abs_le h hε' hu (r + 1))
    have hd1 : xs (nSig C k) (lenU αη Pa.ε u) r - xs (nSig C k) (lenU αη Pa.ε u) (r + 1) ≤
        2 * Pa.ε := by linarith
    have hm1 := mul_le_mul_of_nonneg_left hd1 hl0
    have hm2 := mul_le_mul_of_nonneg_right hl1 (by positivity : (0 : ℝ) ≤ 2 * Pa.ε)
    obtain ⟨-, hV⟩ := Vp_bound h hε' hF hu tall
    have v1 := (abs_le.1 (hV r s)).2
    have v2 := (abs_le.1 (hV (r + 1) (s + 1))).1
    have hp' : (Pa.ε : ℝ) * (1024 * ((Pa.F : ℝ) + 50)) + 2 ^ 14 * (Pa.ε : ℝ) ≤ (Pa.p : ℝ) := by
      exact_mod_cast hp
    linarith

/-! ## The cut triangles -/

/-- **The left triangle of cut `c`** rests on the values of the top cells `ctr c - 1`, `ctr c`. -/
theorem triL_eq (h : SysPar C k σ αη Pa) (hrp : RoofPar (sys C k σ αη) Pa) (hε : 0 ≤ Pa.ε)
    (hF : 26 ≤ Pa.F) (tall : Fin ((sys C k σ αη).play Pa).nB → Fin 2 → Bool) {u : ℕ → ℝ}
    (hu : ∀ a, |u a| ≤ 2)
    (htv : ∀ i T, (tests C k)[i]? = some T →
      tv T (bonT ((sys C k σ αη).play Pa).nB tall i) u ≤ 0) {c : ℕ} (hc : c < nO C) :
    Vp ((sys C k σ αη).play Pa) (nSig C k) (lenU αη Pa.ε u)
        (fun s => (((sys C k σ αη).play Pa).pfl tall s : ℝ)) (Pa.N - 1) (GSys.ctr c - 1) =
        -(8 * (Pa.ε : ℝ) * u (hX C k c k)) * (eds (cutT σ c) : ℝ) +
          (cfL (nC C k) c (cutT σ c) : ℝ) *
            (-(8 * (Pa.ε : ℝ) * u (hX C k c k)) * (edc (cutT σ c) : ℝ)) ∧
      Vp ((sys C k σ αη).play Pa) (nSig C k) (lenU αη Pa.ε u)
        (fun s => (((sys C k σ αη).play Pa).pfl tall s : ℝ)) (Pa.N - 1) (GSys.ctr c) =
        -(8 * (Pa.ε : ℝ) * u (hX C k c k)) * (eds (cutT σ c) : ℝ) -
          (cgL (nC C k) c (cutT σ c) : ℝ) *
            (-(8 * (Pa.ε : ℝ) * u (hX C k c k)) * (edc (cutT σ c) : ℝ)) := by
  have hε' : (0 : ℝ) ≤ Pa.ε := by exact_mod_cast hε
  obtain ⟨v1, v2, -, -⟩ := Vp_cut h hε' (by linarith) hu tall htv hc
  have hedc := (cut_ed hrp (j := c) hc.le).1.ne'
  have hedc' : edc (cutT σ c) ≠ 0 := by exact_mod_cast hedc
  obtain ⟨a1, a2⟩ := cutL_alg (nC C k) c hedc' (Pa.ε : ℝ) (u (hX C k c k))
  rw [cos_cut, sin_cut] at a1 a2
  rw [v1, v2, a1, a2]
  constructor <;> ring

/-- **The right triangle of cut `c`** rests on the values of the top cells `ctr c + 1`,
`ctr c + 2`. -/
theorem triR_eq (h : SysPar C k σ αη Pa) (hrp : RoofPar (sys C k σ αη) Pa) (hε : 0 ≤ Pa.ε)
    (hF : 26 ≤ Pa.F) (tall : Fin ((sys C k σ αη).play Pa).nB → Fin 2 → Bool) {u : ℕ → ℝ}
    (hu : ∀ a, |u a| ≤ 2)
    (htv : ∀ i T, (tests C k)[i]? = some T →
      tv T (bonT ((sys C k σ αη).play Pa).nB tall i) u ≤ 0) {c : ℕ} (hc : c < nO C) :
    Vp ((sys C k σ αη).play Pa) (nSig C k) (lenU αη Pa.ε u)
        (fun s => (((sys C k σ αη).play Pa).pfl tall s : ℝ)) (Pa.N - 1) (GSys.ctr c + 1) =
        8 * (Pa.ε : ℝ) * u (hY C k c k) * (eds (cutT σ (c + 1)) : ℝ) +
          (cgR (nC C k) c (cutT σ (c + 1)) : ℝ) *
            (8 * (Pa.ε : ℝ) * u (hY C k c k) * (edc (cutT σ (c + 1)) : ℝ)) ∧
      Vp ((sys C k σ αη).play Pa) (nSig C k) (lenU αη Pa.ε u)
        (fun s => (((sys C k σ αη).play Pa).pfl tall s : ℝ)) (Pa.N - 1) (GSys.ctr c + 2) =
        8 * (Pa.ε : ℝ) * u (hY C k c k) * (eds (cutT σ (c + 1)) : ℝ) -
          (cfR (nC C k) c (cutT σ (c + 1)) : ℝ) *
            (8 * (Pa.ε : ℝ) * u (hY C k c k) * (edc (cutT σ (c + 1)) : ℝ)) := by
  have hε' : (0 : ℝ) ≤ Pa.ε := by exact_mod_cast hε
  obtain ⟨-, -, v3, v4⟩ := Vp_cut h hε' (by linarith) hu tall htv hc
  have hedc := (cut_ed hrp (j := c + 1) hc).1.ne'
  have hedc' : edc (cutT σ (c + 1)) ≠ 0 := by exact_mod_cast hedc
  obtain ⟨a1, a2⟩ := cutR_alg (nC C k) c hedc' (Pa.ε : ℝ) (u (hY C k c k))
  rw [cos_cut, sin_cut] at a1 a2
  rw [v3, v4, a1, a2]
  constructor <;> ring

/-! ## The conditions -/

/-- **The intended data satisfy the conditions `CPar`** with `ξ = ε`, `ν = ε · 1024 (F + 50)`,
`τ = 16 ε`. -/
theorem cdat_cpar (h : SysPar C k σ αη Pa) (hrp : RoofPar (sys C k σ αη) Pa)
    (hε : 0 ≤ Pa.ε) (hF : 26 ≤ Pa.F)
    (hp : Pa.ε * (1024 * (Pa.F + 50)) + 2 ^ 14 * Pa.ε ≤ Pa.p)
    (hpl : 64 * Pa.ε ≤ Pa.pl) {wm : ℚ} (hwm : 2 * Pa.ε ≤ wm)
    (tall : Fin ((sys C k σ αη).play Pa).nB → Fin 2 → Bool) {u : ℕ → ℝ} (hu : ∀ a, |u a| ≤ 2)
    (hX0 : ∀ p < nO C, 0 ≤ u (hX C k p k)) (hY0 : ∀ p < nO C, 0 ≤ u (hY C k p k))
    (htv : ∀ i T, (tests C k)[i]? = some T →
      tv T (bonT ((sys C k σ αη).play Pa).nB tall i) u ≤ 0) :
    (cdat C k σ αη Pa tall u).CPar tall (Pa.ε : ℝ)
      ((Pa.ε : ℝ) * (1024 * ((Pa.F : ℝ) + 50))) (16 * (Pa.ε : ℝ)) wm := by
  have hε' : (0 : ℝ) ≤ Pa.ε := by exact_mod_cast hε
  have hF0 : 0 ≤ Pa.F := by linarith
  have hcuts : (sys C k σ αη).cuts.length = nO C := length_cuts C k
  have hcl : ∀ c : Fin ((sys C k σ αη).play Pa).nC, (c : ℕ) < nO C := fun c => by
    have := c.isLt; change (c : ℕ) < (sys C k σ αη).cuts.length at this; rwa [hcuts] at this
  have hpp := hrp.p_le
  have hν : Pa.ε * (1024 * (Pa.F + 50)) ≥ 0 := mul_nonneg hε (by linarith)
  have hN : ((sys C k σ αη).play Pa).N = Pa.N := rfl
  refine
    { X_un := fun r hr => xs_un (of_decide_eq_false hr)
      X0 := xs_un (nS := nSig C k) (U := lenU αη Pa.ε u) (r := 0) (by omega)
      X_bd := fun r => xs_abs_le h hε' hu r
      V_bd := fun r s => (Vp_bound h hε' hF0 hu tall).2 r s
      V_mono := fun r s => PathVal.Vp_succ r s
      V0 := fun s => rfl
      jn := fun r s hr hs => jn_le h hε hF0 hp tall hu hr hs
      anc := fun i => ?_
      slot := fun b e => ?_
      triL := fun c => ?_
      triR := fun c => ?_
      tLx := fun c => ?_
      tRx := fun c => ?_
      t_bd := fun c => ?_
      ξp := ?_
      ν1 := ?_
      τ0 := by positivity
      τ1 := ?_
      ξw := by exact_mod_cast hwm
      tip := fun s t hst => ?_
      hcut := fun c => ?_
      ht := ?_ }
  · -- the anchors
    have hi : (i : ℕ) < nSig C k := i.isLt
    show xs (nSig C k) (lenU αη Pa.ε u) (3 * (i : ℕ) + 3 - 1) +
      xs (nSig C k) (lenU αη Pa.ε u) (3 * (i : ℕ) + 3) = 0
    rw [show 3 * (i : ℕ) + 3 - 1 = 3 * (i : ℕ) + 2 by omega, xs_lo hi, xs_hi hi]
    ring
  · -- the slots
    have := flo_slot (C := C) (k := k) (σ := σ) (αη := αη) (P := Pa) b e
    linarith
  · -- the left triangle
    obtain ⟨v1, v2⟩ := triL_eq h hrp hε hF tall hu htv (hcl c)
    have e1 : ((sys C k σ αη).play Pa).cc c - 2 = GSys.ctr c - 1 := by
      show GSys.ctr c + 1 - 2 = _; simp only [GSys.ctr]; omega
    have e2 : ((sys C k σ αη).play Pa).cc c - 1 = GSys.ctr c := by
      show GSys.ctr c + 1 - 1 = _; omega
    refine ⟨?_, ?_⟩
    · show Vp ((sys C k σ αη).play Pa) (nSig C k) (lenU αη Pa.ε u)
        (fun s => (((sys C k σ αη).play Pa).pfl tall s : ℝ)) (Pa.N - 1)
        (((sys C k σ αη).play Pa).cc c - 2) ≤ _
      rw [e1, v1]; exact le_rfl
    · show Vp ((sys C k σ αη).play Pa) (nSig C k) (lenU αη Pa.ε u)
        (fun s => (((sys C k σ αη).play Pa).pfl tall s : ℝ)) (Pa.N - 1)
        (((sys C k σ αη).play Pa).cc c - 1) ≤ _
      rw [e2, v2]; exact le_rfl
  · -- the right triangle
    obtain ⟨v3, v4⟩ := triR_eq h hrp hε hF tall hu htv (hcl c)
    refine ⟨?_, ?_⟩
    · show Vp ((sys C k σ αη).play Pa) (nSig C k) (lenU αη Pa.ε u)
        (fun s => (((sys C k σ αη).play Pa).pfl tall s : ℝ)) (Pa.N - 1) (GSys.ctr c + 1) ≤ _
      rw [v3]; exact le_rfl
    · show Vp ((sys C k σ αη).play Pa) (nSig C k) (lenU αη Pa.ε u)
        (fun s => (((sys C k σ αη).play Pa).pfl tall s : ℝ)) (Pa.N - 1) (GSys.ctr c + 1 + 1) ≤ _
      rw [show GSys.ctr c + 1 + 1 = GSys.ctr c + 2 by omega, v4]; exact le_rfl
  · -- the left triangle moves left
    show -(8 * (Pa.ε : ℝ) * u (hX C k c k)) * (edc (cutT σ c) : ℝ) ≤ 0
    have := hX0 c (hcl c)
    have he := (cut_ed hrp (j := c) (hcl c).le).1
    nlinarith [mul_nonneg (mul_nonneg hε' this) he.le]
  · -- the right triangle moves right
    show 0 ≤ 8 * (Pa.ε : ℝ) * u (hY C k c k) * (edc (cutT σ ((c : ℕ) + 1)) : ℝ)
    have := hY0 c (hcl c)
    have he := (cut_ed hrp (j := (c : ℕ) + 1) (hcl c)).1
    have := mul_nonneg (mul_nonneg hε' this) he.le
    nlinarith
  · -- the bounds of the translations
    obtain ⟨-, l1, l2⟩ := cut_ed hrp (j := c) (hcl c).le
    obtain ⟨-, r1, r2⟩ := cut_ed hrp (j := (c : ℕ) + 1) (hcl c)
    exact ⟨(CSpec.abs_le16 hε' (hu _) l1).2, (CSpec.abs_le16 hε' (hu _) l2).2,
      (CSpec.abs_le16 hε' (hu _) r1).1, (CSpec.abs_le16 hε' (hu _) r2).1⟩
  · -- `ξ ≤ p`
    show (Pa.ε : ℝ) ≤ ((Pa.p : ℚ) : ℝ)
    exact_mod_cast (show Pa.ε ≤ Pa.p by linarith)
  · -- `ν ≤ 1/100`
    have : Pa.ε * (1024 * (Pa.F + 50)) ≤ 1 / 100 := by linarith
    have := (Rat.cast_le (K := ℝ)).2 this
    push_cast at this
    linarith
  · -- `τ ≤ 1/100`
    have : 16 * Pa.ε ≤ 1 / 100 := by linarith
    have := (Rat.cast_le (K := ℝ)).2 this
    push_cast at this
    linarith
  · -- the tips
    change (sys C k σ αη).tip Pa s = some t at hst
    rw [hN]
    obtain ⟨-, h0⟩ := hrp.h₀_bounds
    have hpN := hrp.pN
    unfold GSys.tip at hst
    split_ifs at hst with h1 h2 h3
    · cases hst
      show (Pa.N : ℚ) + (sys C k σ αη).h₀ Pa ≤ (Pa.N : ℚ) + 1 / 40
      linarith
    · cases hst
      have := (abs_le.1 hrp.abs_gPost_le).2
      show (Pa.N : ℚ) + (sys C k σ αη).h₀ Pa + (sys C k σ αη).gPost Pa ≤ (Pa.N : ℚ) + 1 / 40
      linarith
    · cases hst
      have := (abs_le.1 (hrp.abs_gC_le h3.2.2)).2
      show (Pa.N : ℚ) + (sys C k σ αη).h₀ Pa + (sys C k σ αη).gC Pa (s / 12) ≤
        (Pa.N : ℚ) + 1 / 40
      linarith
  · -- the cut corners
    obtain ⟨-, h0⟩ := hrp.h₀_bounds
    have hpN := hrp.pN
    have hcm : (c : ℕ) < Pa.m := by have := hcl c; have := hrp.cuts; rw [hcuts] at this; omega
    have := (abs_le.1 (hrp.abs_gC_le hcm)).2
    show (sys C k σ αη).h₀ Pa + (sys C k σ αη).gC Pa c ≤ 1 / 40
    linarith
  · -- the extra height of the tall plugs
    show Pa.ε * 16 ≤ Pa.pl / 4
    linarith

/-- **The conditions `CPar` from the output parameters** `OutPar`: `0 ≤ ε` and `64 ε ≤ pl` follow
from `OutPar`. -/
theorem cdat_cpar_out (h : SysPar C k σ αη Pa) (hrp : RoofPar (sys C k σ αη) Pa)
    (ho : OutPar Pa) (hF : 26 ≤ Pa.F)
    (hp : Pa.ε * (1024 * (Pa.F + 50)) + 2 ^ 14 * Pa.ε ≤ Pa.p) {wm : ℚ} (hwm : 2 * Pa.ε ≤ wm)
    (tall : Fin ((sys C k σ αη).play Pa).nB → Fin 2 → Bool) {u : ℕ → ℝ} (hu : ∀ a, |u a| ≤ 2)
    (hX0 : ∀ p < nO C, 0 ≤ u (hX C k p k)) (hY0 : ∀ p < nO C, 0 ≤ u (hY C k p k))
    (htv : ∀ i T, (tests C k)[i]? = some T →
      tv T (bonT ((sys C k σ αη).play Pa).nB tall i) u ≤ 0) :
    (cdat C k σ αη Pa tall u).CPar tall (Pa.ε : ℝ)
      ((Pa.ε : ℝ) * (1024 * ((Pa.F : ℝ) + 50))) (16 * (Pa.ε : ℝ)) wm := by
  have hpl : 64 * Pa.ε ≤ Pa.pl := by
    have := ho.pl
    have := ho.ε0
    nlinarith
  exact cdat_cpar h hrp ho.ε0 hF hp hpl hwm tall hu hX0 hY0 htv

end Sys

end

end Hull.Per
