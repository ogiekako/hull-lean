import Per.RigBase
import Per.Pocket
import Per.FrameFix
import Cham.PlaneBridge

/-!
# From perimeter to small gaps

The first half of `lem:perlock` ("From perimeter to small gaps"). The placed regions (`placed`) are
the two copies of the frame `frameK w N` at `f₁`, `f₂`, output pieces `O k` at `t k`, close
(`Close`, tolerance `δc`) to the template pieces `π.L0 k` of the upper pocket, and an output piece
`OB` at `tB`, close to the lower pocket triangle `pkBot w N`. They have pairwise disjoint interiors
and satisfy the perimeter budget `perK + 2 w + η` in the form given by `per_ge` (`Budget`,
`budget_of_per`). The main statement `lock` normalizes such a placement.

1. After a common translation and possibly exchanging the two copies, the frames are at `0` and at
   `(w + σ, q)` with `0 ≤ σ ≤ η / 2` and `q² ≤ w η + η² / 4` (`frame_core`, from `perK_le`,
   `norm_le_of_W`, `box_meet`, `frame_fix`).
2. Every placed point satisfies the relaxed hull constraints `Hull6` with slack `ξ`, `ξ² ≥ 16 D η`
   (`near_frames`, `hull_core`: `near_hull` in six directions, the diameter `D` from the budget).
3. The template pieces, shrunken by `s` about their inner centers and moved by the normalized
   translations, satisfy `Cfg.OK r`, the hypothesis of `pocket_rigid`, and the shrunken lower
   filler lies in the lower pocket (`box_sub`, `piece_pocket`, `pockets_core`: `pocket_of_box`,
   `pocket_assign`).

The perimeter of the frame is `perK w N = 22 w - 34 N / 15`; `perK_le` bounds it by the support
integral of the vertices with the calibration `cal`.
-/
open ConnLean Schoenflies Set MeasureTheory Hull.Cham Matrix

namespace Hull.Per

noncomputable section

/-! ## The perimeter of the frame -/

/-- The vertices of the frame `frameK w N`, clockwise from the upper end of the left side. -/
def kv (w N : ℝ) : Fin 6 → P :=
  ![![-w, N - 17 * N / 5], ![-w + 17 * N / 12, N], ![0, N], ![0, N - 10 * w],
    ![-w + 17 * N / 12, N - 10 * w], ![-w, N - 10 * w + 17 * N / 5]]

/-- The perimeter of the frame: `22 w - 8 A / 5` with `A = 17 N / 12`. -/
def perK (w N : ℝ) : ℝ := 22 * w - 34 * N / 15

section Angles

open Real

theorem sqrt_169 : √(1 + (12 / 5 : ℝ) ^ 2) = 13 / 5 := by
  rw [show (1 : ℝ) + (12 / 5) ^ 2 = (13 / 5) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

theorem cos_arc : cos (arctan (12 / 5)) = 5 / 13 := by
  rw [cos_arctan, sqrt_169]; norm_num

theorem sin_arc : sin (arctan (12 / 5)) = 12 / 13 := by
  rw [sin_arctan, sqrt_169]; norm_num

/-- The angles of the sides of the frame, turning clockwise. -/
def kα : Fin 6 → ℝ :=
  ![arctan (12 / 5), 0, -(π / 2), -π, -(arctan (12 / 5) + π), -(π / 2 + π)]

/-- The unit directions of the sides of the frame. -/
def kd : Fin 6 → ℝ × ℝ :=
  ![(5 / 13, 12 / 13), (1, 0), (0, -1), (-1, 0), (-5 / 13, 12 / 13), (0, 1)]

theorem kα_anti : Antitone kα := by
  have h1 := arctan_lt_pi_div_two (12 / 5)
  have h2 : 0 < arctan (12 / 5) := arctan_pos.2 (by norm_num)
  have h3 := pi_pos
  rw [Fin.antitone_iff_succ_le]
  intro i
  fin_cases i <;> simp [kα] <;> linarith

theorem kα_dir (i : Fin 6) (x : Plane) :
    dotp (direction (kα i)) x = (kd i).1 * x 0 + (kd i).2 * x 1 := by
  rw [dotp_dir]
  fin_cases i
  · simp [kα, kd, cos_arc, sin_arc]
  · simp [kα, kd]
  · simp [kα, kd]
  · simp [kα, kd]
  · show cos (-(arctan (12 / 5) + π)) * x 0 + sin (-(arctan (12 / 5) + π)) * x 1 = _
    rw [cos_neg, sin_neg, cos_add_pi, sin_add_pi, cos_arc, sin_arc]
    simp [kd]; ring
  · show cos (-(π / 2 + π)) * x 0 + sin (-(π / 2 + π)) * x 1 = _
    rw [cos_neg, sin_neg, cos_add_pi, sin_add_pi, cos_pi_div_two, sin_pi_div_two]
    simp [kd]

/-- **The perimeter of the frame** is at most the support integral of its vertices (`cal`). -/
theorem perK_le (w N : ℝ) : perK w N ≤ W (fun i => toP.symm (kv w N i)) := by
  have h1 := arctan_lt_pi_div_two (12 / 5)
  have := cal (k := 5) (fun i => toP.symm (kv w N i)) kα kα_anti (by
    simp [kα]; linarith [pi_pos])
  refine le_trans (le_of_eq ?_) this
  simp only [kα_dir]
  simp [Fin.sum_univ_six, kd, kv, perK]
  ring

/-! ## Six supporting directions -/

theorem dot_up (x : P) : dotp (nrm 0) (toP.symm x) = x 1 := by simp [dotp_nrm]

theorem dot_down (x : P) : dotp (nrm π) (toP.symm x) = -x 1 := by simp [dotp_nrm]

theorem dot_left (x : P) : dotp (nrm (π / 2)) (toP.symm x) = -x 0 := by simp [dotp_nrm]

theorem dot_right (x : P) : dotp (nrm (-(π / 2))) (toP.symm x) = x 0 := by simp [dotp_nrm]

theorem dot_s1 (x : P) :
    dotp (nrm (arctan (12 / 5))) (toP.symm x) = (-12 * x 0 + 5 * x 1) / 13 := by
  rw [dotp_nrm, sin_arc, cos_arc]; simp; ring

theorem dot_s2 (x : P) :
    dotp (nrm (π - arctan (12 / 5))) (toP.symm x) = (-12 * x 0 - 5 * x 1) / 13 := by
  rw [dotp_nrm, sin_pi_sub, cos_pi_sub, sin_arc, cos_arc]; simp; ring

end Angles

/-! ## Support integrals of a few points -/

theorem W_unit (a : Plane) : W (fun _ : Unit => a) = 0 := by
  have e : ∀ φ, supp (fun _ : Unit => a) φ = dotp (nrm φ) a := fun φ =>
    le_antisymm (supp_le fun _ => le_rfl) (le_supp (fun _ : Unit => a) φ ())
  simp only [W, e]
  exact integral_nrm_full a

/-- Two points: `W` is twice their distance. -/
theorem W_two (a b : Plane) :
    W (Sum.elim (fun _ : Unit => a) (fun _ : Unit => a + (b - a))) = 2 * ‖b - a‖ := by
  rw [W_pair (fun _ : Unit => a) (b - a), W_unit, zero_add]

theorem abs_add_abs_le (x y : Plane) : |x 0 - y 0| + |x 1 - y 1| ≤ 2 * ‖x - y‖ := by
  have h0 := PiLp.norm_apply_le (x - y) 0
  have h1 := PiLp.norm_apply_le (x - y) 1
  simp only [PiLp.sub_apply, Real.norm_eq_abs] at h0 h1
  linarith

theorem toP_add (x y : P) : toP (toP.symm x + toP.symm y) = x + y := by
  rw [← map_add, ContinuousLinearEquiv.apply_symm_apply]

theorem toP_add3 (x y z : P) : toP (toP.symm x + toP.symm y + toP.symm z) = x + y + z := by
  simp only [← map_add, ContinuousLinearEquiv.apply_symm_apply]

/-- The vertices of the frame and of its translate by `v`. -/
def kv2 (w N : ℝ) (v : P) : Fin 6 ⊕ Fin 6 → Plane :=
  Sum.elim (fun i => toP.symm (kv w N i)) (fun i => toP.symm (kv w N i) + toP.symm v)

theorem W_kv2 (w N : ℝ) (v : P) : perK w N + 2 * ‖toP.symm v‖ ≤ W (kv2 w N v) := by
  rw [kv2, W_pair]
  linarith [perK_le w N]

/-! ## The frame -/

theorem mem_frameK {w N : ℝ} {y : P} : y ∈ HSet (frameK w N) ↔
    y 0 ≤ 0 ∧ y 1 ≤ N ∧ N - 10 * w ≤ y 1 ∧ -w ≤ y 0 ∧ -12 * y 0 + 5 * y 1 ≤ 12 * w - 12 * N ∧
      -12 * y 0 - 5 * y 1 ≤ 62 * w - 22 * N := by
  simp only [HSet, frameK, mem_setOf_eq, List.forall_mem_cons, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, and_true, dot_vec]
  constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6⟩ <;>
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem kv_mem {w N : ℝ} (hN : 0 < N) (hw : 7 * N ≤ w) (i : Fin 6) :
    kv w N i ∈ HSet (frameK w N) := by
  rw [mem_frameK]
  fin_cases i <;> simp [kv] <;> (try constructorm* _ ∧ _) <;> linarith

theorem mem_shift_add {L : RRep} {t y : P} (hy : y ∈ HSet L) : y + t ∈ HSet (L.shift t) := by
  rw [hSet_shift]
  show y + t - t ∈ HSet L
  rwa [add_sub_cancel_right]

theorem mem_interior_hSet_shift {L : RRep} {t z : P} :
    z ∈ interior (HSet (L.shift t)) ↔ z - t ∈ interior (HSet L) := by
  rw [hSet_shift, interior_shift]; rfl

/-- The perimeter budget in the form given by `per_ge`: every finite family of points of the
placed regions `R a` has support integral at most `B`. -/
def Budget {ι : Type*} (R : ι → RRep) (B : ℝ) : Prop :=
  ∀ (κ : Type) [Fintype κ] [Nonempty κ] (p : κ → Plane), (∀ i, ∃ a, toP (p i) ∈ HSet (R a)) →
    W p ≤ B

/-- The budget follows from a bound on the perimeter of a polygonal hull of the placed regions. -/
theorem budget_of_per {ι : Type*} {R : ι → RRep} {V : Set Plane} (hv : V.Finite)
    (hn : (interior (convexHull ℝ V)).Nonempty) (hsub : ∀ a, planeSet (HSet (R a)) ⊆ convexHull ℝ V)
    {B : ℝ} (hB : 0 ≤ B) (hper : Cost.perimeter.measure (convexHull ℝ V) ≤ ENNReal.ofReal B) :
    Budget R B := by
  intro κ _ _ p hp
  have := per_ge hv hn p fun i => by
    obtain ⟨a, ha⟩ := hp i
    exact hsub a ha
  exact (ENNReal.ofReal_le_ofReal_iff hB).1 (this.trans hper)

variable {ι : Type*} {R : ι → RRep} {w N η : ℝ}

/-- The vertices of the two frames, moved by `f`, are placed points. -/
theorem kv2_mem {a₀ a₁ : ι} {f g : P} (hK0 : R a₀ = (frameK w N).shift f)
    (hK1 : R a₁ = (frameK w N).shift g) (hN : 0 < N) (hw : 7 * N ≤ w) (j : Fin 6 ⊕ Fin 6) :
    ∃ a, toP (kv2 w N (g - f) j + toP.symm f) ∈ HSet (R a) := by
  rcases j with i | i
  · refine ⟨a₀, ?_⟩
    rw [hK0]
    simp only [kv2, Sum.elim_inl, toP_add]
    exact mem_shift_add (kv_mem hN hw i)
  · refine ⟨a₁, ?_⟩
    rw [hK1]
    simp only [kv2, Sum.elim_inr, toP_add3, show kv w N i + (g - f) + f = kv w N i + g by abel]
    exact mem_shift_add (kv_mem hN hw i)

/-- The budget bounds `W` of the vertices of the two frames. -/
theorem W_kv2_le {a₀ a₁ : ι} {f g : P} (hK0 : R a₀ = (frameK w N).shift f)
    (hK1 : R a₁ = (frameK w N).shift g) (hN : 0 < N) (hw : 7 * N ≤ w) {B : ℝ} (hB : Budget R B) :
    W (kv2 w N (g - f)) ≤ B := by
  rw [← W_shift (kv2 w N (g - f)) (toP.symm f)]
  exact hB _ _ (kv2_mem hK0 hK1 hN hw)

/-- **Fixing the frame.** The second copy is shifted by `g - f` with `w ≤ |(g - f) 0| ≤ w + η / 2`
and `(g - f) 1 ^ 2 ≤ w η + η² / 4`. -/
theorem frame_core (hR : Disj R) {a₀ a₁ : ι} (h01 : a₀ ≠ a₁) {f g : P}
    (hK0 : R a₀ = (frameK w N).shift f) (hK1 : R a₁ = (frameK w N).shift g)
    (hN : 0 < N) (hw : 7 * N ≤ w) (hη : 0 ≤ η) (hH : w + η / 2 < 10 * w - 34 * N / 5)
    (hB : Budget R (perK w N + 2 * w + η)) :
    w ≤ |(g - f) 0| ∧ |(g - f) 0| ≤ w + η / 2 ∧ (g - f) 1 ^ 2 ≤ w * η + η ^ 2 / 4 := by
  have hn : ‖toP.symm (g - f)‖ ≤ w + η / 2 :=
    norm_le_of_W _ _ (perK_le w N) (W_kv2_le hK0 hK1 hN hw hB)
  have hbox : w ≤ |(g - f) 0| ∨ 10 * w - 34 * N / 5 ≤ |(g - f) 1| := by
    by_contra hc
    simp only [not_or, not_le] at hc
    obtain ⟨x0, x1, e1, e2, e3, e4, e5, e6, e7, e8⟩ := box_meet (a := -w) (b := 0)
      (c := N - 10 * w + 17 * N / 5) (d := N - 17 * N / 5) (v0 := (g - f) 0) (v1 := (g - f) 1)
      (by linarith [hc.1]) (by linarith [hc.2])
    simp only [Pi.sub_apply] at e5 e6 e7 e8
    have hu : ![x0, x1] + f - f ∈ interior (HSet (frameK w N)) := by
      rw [add_sub_cancel_right]
      apply mem_interior_frameK <;>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> linarith
    have hu' : ![x0, x1] + f - g ∈ interior (HSet (frameK w N)) := by
      apply mem_interior_frameK <;>
        simp only [Pi.add_apply, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
        linarith
    rw [← mem_interior_hSet_shift, ← hK0] at hu
    rw [← mem_interior_hSet_shift, ← hK1] at hu'
    exact Set.disjoint_left.1 (hR a₀ a₁ h01) hu hu'
  exact frame_fix (by linarith) hη hn hH hbox

/-! ## The hull -/

/-- The support function of the vertices of the two frames in a direction where it is a linear
form. -/
theorem supp_kv2_le (hN : 0 < N) (hw : 7 * N ≤ w) (v : P) {φ a b B : ℝ}
    (hφ : ∀ y : P, dotp (nrm φ) (toP.symm y) = a * y 0 + b * y 1)
    (h : ∀ y ∈ HSet (frameK w N), a * y 0 + b * y 1 ≤ B ∧ a * (y 0 + v 0) + b * (y 1 + v 1) ≤ B) :
    supp (kv2 w N v) φ ≤ B := by
  apply supp_le
  rintro (i | i)
  · simp only [kv2, Sum.elim_inl, hφ]
    exact (h _ (kv_mem hN hw i)).1
  · simp only [kv2, Sum.elim_inr, ← map_add, hφ, Pi.add_apply]
    exact (h _ (kv_mem hN hw i)).2

/-- **Near the frames.** Every placed point, moved by `-f`, is within `ξ` of each supporting line
of the vertices of the frames at `0` and `g - f` (`near_hull`; the diameter `D` comes from the
budget, since `W` of two points is twice their distance). -/
theorem near_frames {a₀ a₁ : ι} {f g : P} (hK0 : R a₀ = (frameK w N).shift f)
    (hK1 : R a₁ = (frameK w N).shift g) (hN : 0 < N) (hw : 7 * N ≤ w) (hη : 0 ≤ η)
    (hB : Budget R (perK w N + 2 * w + η)) (hv0 : w ≤ |(g - f) 0|) {D ξ : ℝ}
    (hD : perK w N + 2 * w + η ≤ D) (hξ : 16 * D * η ≤ ξ ^ 2) (hξ0 : 0 ≤ ξ) {a : ι} {z : P}
    (hz : z ∈ HSet (R a)) (φ : ℝ) :
    dotp (nrm φ) (toP.symm (z - f)) ≤ supp (kv2 w N (g - f)) φ + ξ := by
  set q := kv2 w N (g - f) with hq
  set X : Plane := toP.symm (z - f) with hX
  set q' : Option (Fin 6 ⊕ Fin 6) → Plane := fun o => o.elim X q with hq'
  have hW' : W q' ≤ perK w N + 2 * w + η := by
    rw [← W_shift q' (toP.symm f)]
    apply hB
    rintro (_ | j)
    · refine ⟨a, ?_⟩
      show toP (toP.symm (z - f) + toP.symm f) ∈ _
      rwa [toP_add, sub_add_cancel]
    · exact kv2_mem hK0 hK1 hN hw j
  have hWq : perK w N + 2 * w ≤ W q := by
    have h1 := W_kv2 w N (g - f)
    have h2 := PiLp.norm_apply_le (toP.symm (g - f)) 0
    have h3 : ‖(toP.symm (g - f)) 0‖ = |(g - f) 0| := Real.norm_eq_abs _
    linarith
  have hdiam : ∀ j, |X 0 - q j 0| + |X 1 - q j 1| ≤ D := by
    intro j
    have h1 := W_two (q j) X
    have h2 : W (Sum.elim (fun _ : Unit => q j) (fun _ : Unit => q j + (X - q j))) ≤ W q' := by
      apply W_mono
      rintro (_ | _)
      · exact ⟨some j, rfl⟩
      · refine ⟨none, ?_⟩
        show X = q j + (X - q j)
        abel
    have h3 := abs_add_abs_le X (q j)
    linarith
  have hD0 : 0 < D := by unfold perK at hD; linarith
  have hsq : √(16 * D * η) ≤ ξ := by
    rw [← Real.sqrt_sq hξ0]
    exact Real.sqrt_le_sqrt hξ
  have := near_hull q q' X none rfl (fun j => ⟨some j, rfl⟩) hD0 hdiam
    (show W q' ≤ W q + η by linarith) φ
  linarith

/-- **The hull.** Every placed point, moved by `-f`, satisfies the relaxed hull constraints of the
frames at `0` and `g - f`. -/
theorem hull_core {a₀ a₁ : ι} {f g : P} (hK0 : R a₀ = (frameK w N).shift f)
    (hK1 : R a₁ = (frameK w N).shift g) (hN : 0 < N) (hw : 7 * N ≤ w) (hη : 0 ≤ η)
    (hB : Budget R (perK w N + 2 * w + η)) (hv0 : w ≤ (g - f) 0) (hv1 : 5 * |(g - f) 1| ≤ 12 * w)
    {D ξ : ℝ} (hD : perK w N + 2 * w + η ≤ D) (hξ : 16 * D * η ≤ ξ ^ 2) (hξ0 : 0 ≤ ξ) {a : ι}
    {z : P} (hz : z ∈ HSet (R a)) : Hull6 w N ((g - f) 0 - w) ((g - f) 1) ξ (z - f) := by
  set q := kv2 w N (g - f) with hq
  have nh := near_frames hK0 hK1 hN hw hη hB (hv0.trans (le_abs_self _)) hD hξ hξ0 hz
  have hq1 := abs_le.1 (show |(g - f) 1| ≤ 12 * w / 5 by linarith)
  have hmax := le_max_left 0 ((g - f) 1)
  have hmax' := le_max_right 0 ((g - f) 1)
  have hmin := min_le_left 0 ((g - f) 1)
  have hmin' := min_le_right 0 ((g - f) 1)
  have n1 := nh 0
  rw [dot_up] at n1
  have s1 : supp q 0 ≤ N + max 0 ((g - f) 1) :=
    supp_kv2_le hN hw _ (a := 0) (b := 1) (fun y => by rw [dot_up]; ring) fun y hy => by
      obtain ⟨-, h2, -⟩ := mem_frameK.1 hy
      constructor <;> linarith
  have n2 := nh Real.pi
  rw [dot_down] at n2
  have s2 : supp q Real.pi ≤ -(N - 10 * w) - min 0 ((g - f) 1) :=
    supp_kv2_le hN hw _ (a := 0) (b := -1) (fun y => by rw [dot_down]; ring) fun y hy => by
      obtain ⟨-, -, h3, -⟩ := mem_frameK.1 hy
      constructor <;> linarith
  have n3 := nh (Real.pi / 2)
  rw [dot_left] at n3
  have s3 : supp q (Real.pi / 2) ≤ w :=
    supp_kv2_le hN hw _ (a := -1) (b := 0) (fun y => by rw [dot_left]; ring) fun y hy => by
      obtain ⟨-, -, -, h4, -⟩ := mem_frameK.1 hy
      constructor <;> linarith
  have n4 := nh (-(Real.pi / 2))
  rw [dot_right] at n4
  have s4 : supp q (-(Real.pi / 2)) ≤ (g - f) 0 :=
    supp_kv2_le hN hw _ (a := 1) (b := 0) (fun y => by rw [dot_right]; ring) fun y hy => by
      obtain ⟨h1, -⟩ := mem_frameK.1 hy
      constructor <;> linarith
  have n5 := nh (Real.arctan (12 / 5))
  rw [dot_s1] at n5
  have s5 : supp q (Real.arctan (12 / 5)) ≤ (12 * w - 12 * N) / 13 :=
    supp_kv2_le hN hw _ (a := -12 / 13) (b := 5 / 13) (fun y => by rw [dot_s1]; ring)
      fun y hy => by
        obtain ⟨-, -, -, -, h5, -⟩ := mem_frameK.1 hy
        constructor <;> linarith
  have n6 := nh (Real.pi - Real.arctan (12 / 5))
  rw [dot_s2] at n6
  have s6 : supp q (Real.pi - Real.arctan (12 / 5)) ≤ (62 * w - 22 * N) / 13 :=
    supp_kv2_le hN hw _ (a := -12 / 13) (b := -5 / 13) (fun y => by rw [dot_s2]; ring)
      fun y hy => by
        obtain ⟨-, -, -, -, -, h6⟩ := mem_frameK.1 hy
        constructor <;> linarith
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-! ## Boxes inside the shrunken pieces -/

theorem erode_mono {L : RRep} {δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂) :
    HSet (L.erode δ₂) ⊆ HSet (L.erode δ₁) := by
  intro x hx q' hq'
  obtain ⟨q, hq, rfl⟩ := mem_erode.1 hq'
  have h1 := hx _ (mem_erode.2 ⟨q, hq, rfl⟩)
  have := mul_le_mul_of_nonneg_right h (wt_nonneg q.1)
  simp only at h1 ⊢
  linarith

/-- Moving a point by at most `ρ` in each coordinate loses at most `ρ` of erosion. -/
theorem mem_erode_near {L : RRep} {δ ρ : ℝ} {y z : P} (hy : y ∈ HSet (L.erode δ))
    (hz : ∀ i, |z i - y i| ≤ ρ) : z ∈ HSet (L.erode (δ - ρ)) := by
  intro q' hq'
  obtain ⟨q, hq, rfl⟩ := mem_erode.1 hq'
  have h1 := hy _ (mem_erode.2 ⟨q, hq, rfl⟩)
  have b : ∀ i, q.1 i * (z i - y i) ≤ |q.1 i| * ρ := fun i =>
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hz i) (abs_nonneg _))
  have h2 : q.1 ⬝ᵥ z - q.1 ⬝ᵥ y ≤ wt q.1 * ρ := by
    rw [dot_two, dot_two, wt]
    linarith [b 0, b 1]
  simp only at h1 ⊢
  linarith

/-- **A box in the output piece.** Around a point of the shrunken template moved by `t`, the box
of radius `ρ` lies in the output piece moved by `t`, if `ρ + δ ≤ s r`. -/
theorem box_sub {L O : RRep} {c t : P} {r s δ ρ : ℝ} (hm : Margin L c r) (hs0 : 0 ≤ s)
    (hc : Close L O δ) (hδ : ρ + δ ≤ s * r) {y z : P} (hy : y ∈ HSet ((L.shrink c s).shift t))
    (hz : ∀ i, |z i - y i| ≤ ρ) : z ∈ HSet (O.shift t) := by
  rw [hSet_shift] at hy ⊢
  have h1 : y - t ∈ HSet (L.erode (s * r)) := shrink_sub_erode hm hs0 le_rfl hy
  have h2 := mem_erode_near h1 (z := z - t) fun i => by simpa using hz i
  exact hc (erode_mono (by linarith) h2)

variable {σ q ξ ρ : ℝ}

/-- **A shrunken piece lies in the pockets.** Every point of a shrunken template piece, moved by
`T - f`, where the output piece is placed at `T`, lies in one of the two reference pockets. -/
theorem piece_pocket (hR : Disj R) {a₀ a₁ a : ι} (h0 : a ≠ a₀) (h1 : a ≠ a₁) {f g : P}
    (hK0 : R a₀ = (frameK w N).shift f) (hK1 : R a₁ = (frameK w N).shift g) (hσ : 0 ≤ σ)
    (hξ : 0 ≤ ξ) (hρ : 4 * (σ + |q| + ξ) < ρ) (hv0 : (g - f) 0 = w + σ) (hv1 : (g - f) 1 = q)
    (hhull : ∀ z ∈ HSet (R a), Hull6 w N σ q ξ (z - f)) {L O : RRep} {c T : P} {r s δ : ℝ}
    (hm : Margin L c r) (hs0 : 0 ≤ s) (hc : Close L O δ) (hδ : ρ + δ ≤ s * r)
    (hRa : R a = O.shift T) :
    HSet ((L.shrink c s).shift (T - f)) ⊆ HSet (pkTop N) ∪ HSet (pkBot w N) := by
  intro y hy
  have hρ0 : 0 < ρ := by have := abs_nonneg q; linarith
  have hball : Metric.ball (y + f) ρ ⊆ HSet (R a) := by
    intro u hu
    rw [Metric.mem_ball, dist_pi_lt_iff hρ0] at hu
    have hu' := box_sub hm hs0 hc hδ hy (z := u - f) fun i => by
      have := hu i
      rw [Real.dist_eq] at this
      simp only [Pi.sub_apply, Pi.add_apply] at this ⊢
      rw [show u i - f i - y i = u i - (y i + f i) by ring]
      exact this.le
    rw [hRa, hSet_shift]
    rw [hSet_shift] at hu'
    show u - T ∈ HSet O
    rw [show u - T = u - f - (T - f) by abel]
    exact hu'
  have hint : ∀ z : P, (∀ i, |z i - y i| < ρ) → z + f ∈ interior (HSet (R a)) := by
    intro z hz
    refine interior_maximal hball Metric.isOpen_ball ?_
    rw [Metric.mem_ball, dist_add_right, dist_pi_lt_iff hρ0]
    intro i
    rw [Real.dist_eq]
    exact hz i
  refine pocket_of_box hσ hξ hρ hv0 hv1 fun z hz => ⟨fun hzK => ?_, fun hzK => ?_, ?_⟩
  · have : z + f ∈ interior (HSet (R a₀)) := by
      rw [hK0, mem_interior_hSet_shift, add_sub_cancel_right]
      exact hzK
    exact Set.disjoint_left.1 (hR a a₀ h0) (hint z hz) this
  · rw [interior_shift] at hzK
    have : z + f ∈ interior (HSet (R a₁)) := by
      rw [hK1, mem_interior_hSet_shift, show z + f - g = z - (g - f) by abel]
      exact hzK
    exact Set.disjoint_left.1 (hR a a₁ h1) (hint z hz) this
  · have := hhull _ (interior_subset (hint z hz))
    rwa [add_sub_cancel_right] at this

/-- Pieces inside output pieces with disjoint interiors, all moved by `-f`, have disjoint
interiors. -/
theorem disj_sub {κ : Type*} (hR : Disj R) {e : κ → ι} (he : Function.Injective e)
    {V O : κ → RRep} {T : κ → P} {f : P} (hRe : ∀ k, R (e k) = (O k).shift (T k))
    (hV : ∀ k, HSet (V k) ⊆ HSet ((O k).shift (T k - f))) : Disj V := by
  have m : ∀ k, ∀ z, z ∈ interior (HSet (V k)) → z + f ∈ interior (HSet (R (e k))) := by
    intro k z hz
    have := interior_mono (hV k) hz
    rw [mem_interior_hSet_shift] at this
    rw [hRe, mem_interior_hSet_shift, show z + f - T k = z - (T k - f) by abel]
    exact this
  intro k j hkj
  rw [Set.disjoint_left]
  intro z hk hj
  exact Set.disjoint_left.1 (hR _ _ (he.ne hkj)) (m k z hk) (m j z hj)

theorem shrink_shift_mem {L : RRep} {c t x : P} {s : ℝ} (hs : s < 1) (hx : x ∈ HSet L) :
    c + (1 - s) • (x - c) + t ∈ HSet ((L.shrink c s).shift t) := by
  rw [hSet_shift]
  show c + (1 - s) • (x - c) + t - t ∈ HSet (L.shrink c s)
  rw [add_sub_cancel_right, hSet_shrink hs]
  exact mem_image_of_mem _ hx

theorem volume_shrink_shift {L : RRep} {c t : P} {s : ℝ} (hs : s < 1) :
    volume (HSet ((L.shrink c s).shift t)) = ENNReal.ofReal ((1 - s) ^ 2) * volume (HSet L) := by
  rw [hSet_shift, shift_eq, measure_preimage_add_right, hSet_shrink hs]
  have e : (fun x : P => c + (1 - s) • (x - c)) = AffineMap.homothety c (1 - s) := by
    funext x
    rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, add_comm]
  rw [e, volume_homothety]

theorem disj_comp {κ : Type*} (hR : Disj R) {e : κ → ι} (he : Function.Injective e) :
    Disj fun k => R (e k) :=
  fun i j hij => hR (e i) (e j) (he.ne hij)

theorem budget_comp {κ : Type*} {B : ℝ} (hR : Budget R B) (e : κ → ι) :
    Budget (fun k => R (e k)) B := fun μ _ _ p hp =>
  hR μ p fun i => by
    obtain ⟨a, ha⟩ := hp i
    exact ⟨e a, ha⟩

end

/-! ## The placement -/

/-- The placed pieces of the perimeter instance: the two copies of the frame, the pieces of the
upper pocket and the lower filler. -/
inductive LPc (π : PT) where
  | fr1
  | fr2
  | pc (k : PPc π)
  | bot

namespace LPc

variable {π : PT}

/-- Exchanging the two copies of the frame. -/
def swap : LPc π → LPc π
  | fr1 => fr2
  | fr2 => fr1
  | pc k => pc k
  | bot => bot

theorem swap_swap (a : LPc π) : a.swap.swap = a := by cases a <;> rfl

theorem swap_injective : Function.Injective (swap (π := π)) :=
  Function.LeftInverse.injective swap_swap

end LPc

noncomputable section

variable {π : PT}

/-- The placed regions: the frame at `f₁` and at `f₂`, the output pieces `O k` at `t k` and the
lower filler `OB` at `tB`. -/
def placed (w N : ℝ) (O : PPc π → RRep) (OB : RRep) (f₁ f₂ : P) (t : PPc π → P) (tB : P) :
    LPc π → RRep
  | .fr1 => (frameK w N).shift f₁
  | .fr2 => (frameK w N).shift f₂
  | .pc k => (O k).shift (t k)
  | .bot => OB.shift tB

theorem placed_swap (w N : ℝ) (O : PPc π → RRep) (OB : RRep) (f₁ f₂ : P) (t : PPc π → P)
    (tB : P) : placed w N O OB f₂ f₁ t tB = fun a => placed w N O OB f₁ f₂ t tB a.swap := by
  funext a
  cases a <;> rfl

theorem placed_swap_apply (w N : ℝ) (O : PPc π → RRep) (OB : RRep) (f₁ f₂ : P) (t : PPc π → P)
    (tB : P) (a : LPc π) : placed w N O OB f₂ f₁ t tB a.swap = placed w N O OB f₁ f₂ t tB a := by
  cases a <;> rfl

theorem shrunk_bot_mem {w N s a b : ℝ} {cB t : P} (hs : s < 1)
    (h : ![a, N - 10 * w + b] ∈ HSet (pkBot w N)) :
    cB + (1 - s) • (![0, N - 10 * w] - cB) + t + ![(1 - s) * a, (1 - s) * b] ∈
      HSet (((pkBot w N).shrink cB s).shift t) := by
  have e : cB + (1 - s) • (![0, N - 10 * w] - cB) + t + ![(1 - s) * a, (1 - s) * b] =
      cB + (1 - s) • (![a, N - 10 * w + b] - cB) + t := by
    ext i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] <;> ring
  rw [e]
  exact shrink_shift_mem hs h

/-- The right-angled corner of the shrunken lower filler and its two legs, in the form used by
`pocket_assign`. -/
theorem shrunk_bot_corner {w N s : ℝ} (hN : 0 ≤ N) (hs : s < 1) (cB t : P) :
    ∃ P1 : P, P1 ∈ HSet (((pkBot w N).shrink cB s).shift t) ∧
      P1 + ![(1 - s) * (17 * N / 12), 0] ∈ HSet (((pkBot w N).shrink cB s).shift t) ∧
      P1 + ![0, (1 - s) * (12 / 5) * (17 * N / 12)] ∈
        HSet (((pkBot w N).shrink cB s).shift t) := by
  have hc0 := shrunk_bot_mem (w := w) (N := N) (cB := cB) (t := t) hs (a := 0) (b := 0)
    (mem_pkBot.2 ⟨by simp, by simp, by simp; linarith⟩)
  have hc1 := shrunk_bot_mem (w := w) (N := N) (cB := cB) (t := t) hs (a := 17 * N / 12) (b := 0)
    (mem_pkBot.2 ⟨by simp; linarith, by simp, by simp; linarith⟩)
  have hc2 := shrunk_bot_mem (w := w) (N := N) (cB := cB) (t := t) hs (a := 0)
    (b := 12 / 5 * (17 * N / 12)) (mem_pkBot.2 ⟨by simp, by simp; linarith, by simp; linarith⟩)
  simp only [mul_zero] at hc0 hc1 hc2
  rw [show ![(0 : ℝ), 0] = 0 by ext i; fin_cases i <;> rfl, add_zero] at hc0
  rw [show (1 - s) * (12 / 5 * (17 * N / 12)) = (1 - s) * (12 / 5) * (17 * N / 12) by ring] at hc2
  exact ⟨_, hc0, hc1, hc2⟩

variable {w N η D ξ ε ρ r s δc : ℝ} {O : PPc π → RRep} {OB : RRep} {c : PPc π → P}
  {cB f₁ f₂ : P} {t : PPc π → P} {tB : P}

/-- **The pockets.** If every shrunken piece, moved by the normalized translation, lies in the
union of the two pockets, then the configuration satisfies `Cfg.OK r` and the shrunken lower
filler lies in the lower pocket (`pocket_assign`). -/
theorem pockets_core (hN : 0 < N) (hw : 7 * N ≤ w) (hπ : π.N = N)
    (hdisj : Disj (placed w N O OB f₁ f₂ t tB)) (hnz : ∀ k, ∀ q ∈ π.L0 k, q.1 ≠ 0)
    (hm : ∀ k, Margin (π.L0 k) (c k) r) (hcl : ∀ k, Close (π.L0 k) (O k) δc)
    (hmB : Margin (pkBot w N) cB r) (hclB : Close (pkBot w N) OB δc) (hr : 0 < r) (hs0 : 0 ≤ s)
    (hs1 : s < 1 / 2) (hδc : δc ≤ s * r)
    (hvol : ∀ k, ENNReal.ofReal (3 * s) * volume (HSet (pkBot w N)) <
      ENNReal.ofReal ((1 - s) ^ 2) * volume (HSet (π.L0 k)))
    (hpp : ∀ a, a ≠ .fr1 → a ≠ .fr2 → ∀ (L O' : RRep) (c' T : P), Margin L c' r →
      Close L O' δc → placed w N O OB f₁ f₂ t tB a = O'.shift T →
      HSet ((L.shrink c' s).shift (T - f₁)) ⊆ HSet (pkTop N) ∪ HSet (pkBot w N)) :
    ({ t := fun k => t k - f₁, c := c, s := s } : Cfg π).OK r ∧
      HSet (((pkBot w N).shrink cB s).shift (tB - f₁)) ⊆ HSet (pkBot w N) := by
  have hs1' : s < 1 := by linarith
  set C : Cfg π := { t := fun k => t k - f₁, c := c, s := s } with hC
  have hVk : ∀ k, C.V k = ((π.L0 k).shrink (c k) s).shift (t k - f₁) := fun k =>
    (shift_shrink _ _ _ _).symm
  set V : Option (PPc π) → RRep :=
    fun o => o.elim (((pkBot w N).shrink cB s).shift (tB - f₁)) C.V with hV
  have hsub : ∀ o, HSet (V o) ⊆ HSet (pkTop N) ∪ HSet (pkBot w N) := by
    rintro (_ | k)
    · exact hpp .bot nofun nofun _ _ _ _ hmB hclB rfl
    · show HSet (C.V k) ⊆ _
      rw [hVk]
      exact hpp (.pc k) nofun nofun _ _ _ _ (hm k) (hcl k) rfl
  have hVd : Disj V := by
    refine disj_sub hdisj (e := fun o => o.elim .bot .pc) ?_ (O := fun o => o.elim OB O)
      (T := fun o => o.elim tB t) (f := f₁) ?_ ?_
    · rintro (_ | k) (_ | j) h <;> cases h <;> rfl
    · rintro (_ | k) <;> rfl
    · rintro (_ | k)
      · exact shrink_shift_sub hmB hs0 hδc hclB _
      · show HSet (C.V k) ⊆ _
        rw [hVk]
        exact shrink_shift_sub (hm k) hs0 hδc (hcl k) _
  obtain ⟨P1, hc0, hc1, hc2⟩ := shrunk_bot_corner (w := w) hN.le hs1' cB (tB - f₁)
  obtain ⟨hb, ht⟩ := pocket_assign hN hw V hVd hsub none hs0 hs1 hc0 hc1 hc2
    (volume_shrink_shift hs1').ge (by
      rintro (_ | k) h
      · exact absurd rfl h
      · show _ < volume (HSet (C.V k))
        rw [C.volume_V hs1']
        exact hvol k)
  refine ⟨⟨hs0, hs1', hr, fun k => ?_,
    fun k j hkj => hVd (some k) (some j) (by simpa using hkj), hnz, hm⟩, hb⟩
  rw [PT.pocket_eq, hπ]
  exact ht (some k) (Option.some_ne_none k)

/-- `lock` when the second copy of the frame lies to the right of the first. -/
theorem lock_pos (hN : 0 < N) (hw : 7 * N ≤ w) (hπ : π.N = N) (hη : 0 ≤ η)
    (hdisj : Disj (placed w N O OB f₁ f₂ t tB))
    (hbud : Budget (placed w N O OB f₁ f₂ t tB) (perK w N + 2 * w + η))
    (hv0 : w ≤ (f₂ - f₁) 0) (hv0' : (f₂ - f₁) 0 ≤ w + η / 2) (hv1 : |(f₂ - f₁) 1| ≤ ε)
    (hnz : ∀ k, ∀ q ∈ π.L0 k, q.1 ≠ 0) (hm : ∀ k, Margin (π.L0 k) (c k) r)
    (hcl : ∀ k, Close (π.L0 k) (O k) δc) (hmB : Margin (pkBot w N) cB r)
    (hclB : Close (pkBot w N) OB δc) (hr : 0 < r) (hs0 : 0 ≤ s) (hs1 : s < 1 / 2)
    (hD : 24 * w + η ≤ D) (hξ : 16 * D * η ≤ ξ ^ 2) (hξ0 : 0 ≤ ξ) (hεw : 5 * ε ≤ 12 * w)
    (hρ : 4 * (η / 2 + ε + ξ) < ρ) (hρδ : ρ + δc ≤ s * r)
    (hvol : ∀ k, ENNReal.ofReal (3 * s) * volume (HSet (pkBot w N)) <
      ENNReal.ofReal ((1 - s) ^ 2) * volume (HSet (π.L0 k))) :
    (∀ a, ∀ z ∈ HSet (placed w N O OB f₁ f₂ t tB a),
        Hull6 w N ((f₂ - f₁) 0 - w) ((f₂ - f₁) 1) ξ (z - f₁)) ∧
      ({ t := fun k => t k - f₁, c := c, s := s } : Cfg π).OK r ∧
      HSet (((pkBot w N).shrink cB s).shift (tB - f₁)) ⊆ HSet (pkBot w N) := by
  have hperK : perK w N + 2 * w + η ≤ D := by unfold perK; linarith
  have hhull : ∀ a, ∀ z ∈ HSet (placed w N O OB f₁ f₂ t tB a),
      Hull6 w N ((f₂ - f₁) 0 - w) ((f₂ - f₁) 1) ξ (z - f₁) := fun a z hz =>
    hull_core (R := placed w N O OB f₁ f₂ t tB) (a₀ := LPc.fr1) (a₁ := LPc.fr2) rfl rfl hN hw hη
      hbud hv0 (by linarith) hperK hξ hξ0 hz
  have hq0 := abs_nonneg ((f₂ - f₁) 1)
  have hρ' : 4 * (((f₂ - f₁) 0 - w) + |(f₂ - f₁) 1| + ξ) < ρ := by linarith
  exact ⟨hhull, pockets_core hN hw hπ hdisj hnz hm hcl hmB hclB hr hs0 hs1 (by linarith) hvol
    fun a h0 h1 _ _ _ _ hm' hc' hRa => piece_pocket hdisj h0 h1 rfl rfl (by linarith) hξ0 hρ'
      (by ring) rfl (hhull a) hm' hs0 hc' hρδ hRa⟩

/-- **From perimeter to small gaps** (first half of `lem:perlock`). Two copies of the frame at
`f₁`, `f₂`, output pieces `O k` at `t k` (close to the template pieces `π.L0 k` with tolerance `δc`)
and the lower filler `OB` at `tB` (close to the lower pocket) have pairwise disjoint interiors and
satisfy the perimeter budget `perK + 2 w + η`. Then, after the common translation by `-f` and
possibly exchanging the two copies, the frames are at `0` and `(w + σ, q)` with `0 ≤ σ ≤ η / 2` and
`q² ≤ w η + η² / 4`, every placed point satisfies the relaxed hull constraints with slack `ξ`, the
template pieces shrunken by `s` about the centers `c k` and moved by `t k - f` satisfy `Cfg.OK r`
(the hypothesis of `pocket_rigid`), and the shrunken lower filler lies in the lower pocket. -/
theorem lock (hN : 0 < N) (hw : 7 * N ≤ w) (hπ : π.N = N) (hη : 0 ≤ η)
    (hdisj : Disj (placed w N O OB f₁ f₂ t tB))
    (hbud : Budget (placed w N O OB f₁ f₂ t tB) (perK w N + 2 * w + η))
    (hnz : ∀ k, ∀ q ∈ π.L0 k, q.1 ≠ 0) (hm : ∀ k, Margin (π.L0 k) (c k) r)
    (hcl : ∀ k, Close (π.L0 k) (O k) δc) (hmB : Margin (pkBot w N) cB r)
    (hclB : Close (pkBot w N) OB δc) (hr : 0 < r) (hs0 : 0 ≤ s) (hs1 : s < 1 / 2)
    (hD : 24 * w + η ≤ D) (hξ : 16 * D * η ≤ ξ ^ 2) (hξ0 : 0 ≤ ξ)
    (hε : w * η + η ^ 2 / 4 ≤ ε ^ 2) (hε0 : 0 ≤ ε) (hεw : 5 * ε ≤ 12 * w)
    (hρ : 4 * (η / 2 + ε + ξ) < ρ) (hρδ : ρ + δc ≤ s * r)
    (hvol : ∀ k, ENNReal.ofReal (3 * s) * volume (HSet (pkBot w N)) <
      ENNReal.ofReal ((1 - s) ^ 2) * volume (HSet (π.L0 k))) :
    ∃ (f : P) (σ q : ℝ), ((f = f₁ ∧ f₂ = f + ![w + σ, q]) ∨ (f = f₂ ∧ f₁ = f + ![w + σ, q])) ∧
      0 ≤ σ ∧ σ ≤ η / 2 ∧ q ^ 2 ≤ w * η + η ^ 2 / 4 ∧
      (∀ a, ∀ z ∈ HSet (placed w N O OB f₁ f₂ t tB a), Hull6 w N σ q ξ (z - f)) ∧
      ({ t := fun k => t k - f, c := c, s := s } : Cfg π).OK r ∧
      HSet (((pkBot w N).shrink cB s).shift (tB - f)) ⊆ HSet (pkBot w N) := by
  have hw0 : 0 < w := by linarith
  have hε2 : ε ^ 2 ≤ (12 * w / 5) ^ 2 := pow_le_pow_left₀ hε0 (by linarith) 2
  have hηw : η ≤ 144 * w / 25 := by
    have : w * η ≤ w * (144 * w / 25) := by nlinarith [sq_nonneg η]
    exact le_of_mul_le_mul_left this hw0
  obtain ⟨h1, h2, h3⟩ := frame_core (R := placed w N O OB f₁ f₂ t tB) (a₀ := LPc.fr1)
    (a₁ := LPc.fr2) hdisj nofun rfl rfl hN hw hη (by linarith) hbud
  have hq : |(f₂ - f₁) 1| ≤ ε := by
    have := sq_le_sq.1 (h3.trans hε)
    rwa [abs_of_nonneg hε0] at this
  rcases le_or_gt 0 ((f₂ - f₁) 0) with hpos | hneg
  · rw [abs_of_nonneg hpos] at h1 h2
    obtain ⟨A, B, C⟩ := lock_pos hN hw hπ hη hdisj hbud h1 h2 hq hnz hm hcl hmB hclB hr hs0 hs1
      hD hξ hξ0 hεw hρ hρδ hvol
    refine ⟨f₁, (f₂ - f₁) 0 - w, (f₂ - f₁) 1, Or.inl ⟨rfl, ?_⟩, by linarith, by linarith, h3, A,
      B, C⟩
    ext i
    fin_cases i <;> simp
  · rw [abs_of_neg hneg] at h1 h2
    have e0 : (f₁ - f₂) 0 = -(f₂ - f₁) 0 := by simp
    have e1 : (f₁ - f₂) 1 = -(f₂ - f₁) 1 := by simp
    have hsw := placed_swap w N O OB f₁ f₂ t tB
    obtain ⟨A, B, C⟩ := lock_pos (f₁ := f₂) (f₂ := f₁) hN hw hπ hη
      (by rw [hsw]; exact disj_comp hdisj LPc.swap_injective)
      (by rw [hsw]; exact budget_comp hbud _) (by rw [e0]; linarith) (by rw [e0]; linarith)
      (by rw [e1, abs_neg]; exact hq) hnz hm hcl hmB hclB hr hs0 hs1 hD hξ hξ0 hεw hρ hρδ hvol
    refine ⟨f₂, (f₁ - f₂) 0 - w, (f₁ - f₂) 1, Or.inr ⟨rfl, ?_⟩, by linarith, by linarith,
      by rw [e1, neg_sq]; exact h3, fun a z hz => A a.swap z ?_, B, C⟩
    · ext i
      fin_cases i <;> simp
    · rwa [placed_swap_apply]

end

end Hull.Per
