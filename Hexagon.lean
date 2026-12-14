import SymmetricPair
import FrameSpace

open ConnLean Schoenflies Set MeasureTheory
noncomputable section
namespace Hull.Hex

def G := {x : Plane | |x 1| ≤ 25 ∧ |3*x 0+4*x 1| ≤ 139 ∧ |4*x 0-3*x 1| ≤ 127}
def bars : Fin 3 → Plane := ![Plane.mk 13 0,Plane.mk 12 (-9),Plane.mk 12 16]

lemma generators : HasGenerators G bars := by
  intro s hs
  have b (i) := abs_le.mp (hs i).le
  simp [Fin.sum_univ_succ,G,bars,abs_le]
  repeat' first | constructor | linarith [b 0,b 1,b 2]

lemma bars_length : ∑ i, ‖bars i‖ = 48 := by
  have a := Cuts.plane_sq (bars 0)
  have b := Cuts.plane_sq (bars 1)
  have c := Cuts.plane_sq (Plane.mk 12 16)
  norm_num [bars] at a b
  norm_num at c
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  norm_num [bars]
  have norm (x : Plane) (k : ℝ) (pos : 0 ≤ k) (e : ‖x‖^2 = k^2) : ‖x‖ = k := by
    nlinarith [norm_nonneg x]
  rw [norm _ 13 (by norm_num) (by norm_num; exact a),
    norm _ 15 (by norm_num) (by norm_num; exact b),
    norm _ 20 (by norm_num) (by norm_num; exact c)]
  norm_num

lemma convex : Convex ℝ G := by
  have band (l : Plane →L[ℝ] ℝ) (r : ℝ) : Convex ℝ {x | |l x| ≤ r} := by
    simp only [abs_le]
    exact (convex_halfSpace_ge l.isLinear _).inter (convex_halfSpace_le l.isLinear _)
  exact (band (Cuts.coord 1) 25).inter
    ((band ((3:ℝ) • Cuts.coord 0 + (4:ℝ) • Cuts.coord 1) 139).inter
      (band ((4:ℝ) • Cuts.coord 0 - (3:ℝ) • Cuts.coord 1) 127))

lemma disk {x : Plane} (h : ‖x‖ ≤ 25) :
    x ∈ G ∧ (x ∉ interior G → x 0 = 0 ∧ |x 1| = 25) := by
  have sq : x 0 ^ 2 + x 1 ^ 2 ≤ 625 := by nlinarith [Cuts.plane_sq x,norm_nonneg x]
  have a : |3*x 0 + 4*x 1| < 139 := by
    have hi : (3*x 0+4*x 1)^2 ≤ 15625 := by nlinarith [sq_nonneg (4*x 0-3*x 1)]
    nlinarith [sq_abs (3*x 0+4*x 1)]
  have b : |4*x 0 - 3*x 1| < 127 := by
    have hi : (4*x 0-3*x 1)^2 ≤ 15625 := by nlinarith [sq_nonneg (3*x 0+4*x 1)]
    nlinarith [sq_abs (4*x 0-3*x 1)]
  have c : |x 1| ≤ 25 := by nlinarith [sq_abs (x 1),sq_nonneg (x 0)]
  refine ⟨⟨c,a.le,b.le⟩,fun hn => ?_⟩
  have e : |x 1| = 25 := by
    refine c.eq_or_lt.resolve_right fun lt => hn ?_
    let S := {y : Plane | |y 1| < 25 ∧ |3*y 0+4*y 1| < 139 ∧ |4*y 0-3*y 1| < 127}
    have op : IsOpen S := by
      have f : Continuous (fun y : Plane => |y 1|) := by fun_prop
      have g : Continuous (fun y : Plane => |3*y 0+4*y 1|) := by fun_prop
      have k : Continuous (fun y : Plane => |4*y 0-3*y 1|) := by fun_prop
      exact (isOpen_lt f continuous_const).inter
        ((isOpen_lt g continuous_const).inter (isOpen_lt k continuous_const))
    have sub : S ⊆ G := fun _ hy => ⟨hy.1.le,hy.2.1.le,hy.2.2.le⟩
    exact interior_maximal sub op ⟨lt,a,b⟩
  exact ⟨by nlinarith [sq_abs (x 1)],e⟩

lemma solid : Cuts.Solid G := by
  apply Cuts.solid_of_convex convex
  exact ⟨0,by by_contra hn; simpa using ((disk (x := 0) (by simp)).2 hn).2⟩

lemma hex_lower {V : Set Plane} (hv : V.Finite) (hn : (interior (convexHull ℝ V)).Nonempty)
    {g : PlaneRigidMotion} (h : G ⊆ convexHull ℝ V) (k : g.apply '' G ⊆ convexHull ℝ V)
    (hb : Cost.perimeter.measure (convexHull ℝ V) ≤ ENNReal.ofReal 292) : ‖g.trans‖ ≤ 50 := by
  have hs : Cuts.still.apply '' G ⊆ convexHull ℝ V := by rw [Cuts.still_apply,image_id]; exact h
  have l := (pair_lower hv hn generators hs k).trans hb
  rw [ENNReal.ofReal_le_ofReal_iff (by norm_num),bars_length] at l
  change 2 * ‖g.trans - 0‖ + 4 * 48 ≤ 292 at l
  rw [sub_zero] at l
  linarith

end Hull.Hex
#print axioms Hull.Hex.hex_lower
