import CBPNorm
noncomputable section
namespace Hull.IntCBP
open Newton

def magnitude (n : ℕ) : ℝ := 4 * (radial n:ℝ) + (smoothing n)⁻¹

lemma bounds_of_small (p : IntCBP) {z : p.Data}
    (h : p.smooth (smoothing p.code.length) z ≤ p.cap + p.cols*smoothing p.code.length) :
    p.Bounds (smoothing p.code.length) z (magnitude p.code.length) := by
  let n := p.code.length
  have hr : 1 ≤ (radial n:ℝ) := by simp [radial]
  have hd := smoothing_pos n
  have hu : 4 * (radial n:ℝ) ≤ magnitude n :=
    le_add_of_nonneg_right (inv_nonneg.mpr hd.le)
  have hc : (p.cols:ℝ) ≤ radial n := by exact_mod_cast p.shape.1.trans (size_le_radial n)
  have ht : (p.rows:ℝ) ≤ radial n := by exact_mod_cast p.shape.2.1.trans (size_le_radial n)
  change p.Bounds (smoothing n) z (magnitude n)
  refine ⟨by linarith,le_add_of_nonneg_left (by positivity),by linarith,by linarith,
    fun i j => (p.entry_norm i j).trans ?_,fun j => ?_⟩
  · change 2*(radial n:ℝ) ≤ _; linarith
  have a : ‖z j‖ ≤ p.charge z :=
    Finset.single_le_sum (f:=fun i => ‖z i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ _)
  have t : p.charge z ≤ p.cap + tolerance n/8 := (p.smooth_bounds h).1
  have r : (p.cap:ℝ) + 1 ≤ radial n := by exact_mod_cast p.radius_le
  rw [lift_norm]
  linarith [(rho_bounds hd.le (z j)).2,small_smoothing n,tolerance_le n]

namespace Bounds
variable {p : IntCBP} {δ M : ℝ} {d : Fin p.cols → ℝ} {z : p.Data}
    (b : p.Bounds δ z M) (s : p.Scaling δ z d)
include b

lemma inverse {x : Vec p.Axes} (hx : ‖x‖ ≤ 1/8) (h : Vec p.Axes) :
    ‖h‖ ≤ 2*M^4*‖s.model.J x h‖ := by
  have mp := zero_lt_one.trans_le b.one
  have hd := s.pos
  have a := s.lower b.one x (b.block_le s hx) h
  have c : 1 ≤ M*δ := (inv_le_iff_one_le_mul₀ hd).mp b.inv
  have e : (1:ℝ)^2 ≤ (M*δ)^2 := pow_le_pow_left₀ zero_le_one c 2
  apply le_trans _ (mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ 2*M^4))
  rw [← mul_assoc]
  apply le_mul_of_one_le_left (norm_nonneg _)
  rw [show 2*M^4*(δ^2/(2*M^2)) = (M*δ)^2 by field_simp]
  simpa using e

lemma positive {x : Vec p.Axes} (hx : ‖x‖ ≤ 1/8) (h : Vec p.Axes) (hn : h ≠ 0) :
    0 < ‖s.model.J x h‖ := by
  have hd := s.pos
  have mp := zero_lt_one.trans_le b.one
  have := norm_pos_iff.mpr hn
  exact lt_of_lt_of_le (by positivity) (s.lower b.one x (b.block_le s hx) h)

lemma local_bound {x : Vec p.Axes} (hx : ‖x‖ ≤ 1/8) : s.model.LocalBound x (4*M^8) := by
  have mp := b.nonneg
  have u : 2*M^4 ≤ 4*M^8 := by
    linarith [pow_le_pow_right₀ b.one (by decide : 4 ≤ 8),one_le_pow₀ b.one (n:=4)]
  have small (h : Vec p.Axes) : ‖s.model.R h‖ ≤ ‖s.model.A h‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Model.norm_eq]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have move (t y : Vec p.Axes) (hy : ‖y‖ ≤ 1/8) :
      2*M^4*‖t‖ ≤ 4*M^8*‖s.model.J y t‖ :=
    (mul_le_mul_of_nonneg_left (b.inverse s hy t) (by positivity : 0 ≤ 2*M^4)).trans_eq
      (by ring)
  refine ⟨hx,(small x).trans ((b.upper s 0 x).trans ?_),fun h => ?_,fun h =>
    (b.upper s x h).trans (move h 0 (by norm_num))⟩
  · exact (mul_le_of_le_one_right (by positivity) (by linarith)).trans u
  apply (sum_bound b.cols (by positivity : 0 ≤ M*‖h‖) (b.motion_le s h)).trans
  rw [← mul_assoc]
  apply le_trans _ (move h x hx)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  nlinarith [pow_le_pow_right₀ b.one (by decide : 2 ≤ 4)]

end Bounds
end Hull.IntCBP
#print axioms Hull.IntCBP.Bounds.local_bound
#print axioms Hull.IntCBP.bounds_of_small
