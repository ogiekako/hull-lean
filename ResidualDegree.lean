import Residual
open ConnLean
noncomputable section
namespace Hull.IntCBP
open Gap

def radial (n : ℕ) := 2^n+1
def side (n : ℕ) := 2*radial n + radial n
def line (n : ℕ) :=
  n * (radial n * side n + radial n * side n) + radial n
def lengthWeight (n : ℕ) :=
  side n * side n + (side n * side n + side n * side n)
def costWeight (n : ℕ) := n * side n + side n + side n
def weight (n : ℕ) :=
  n * (line n * line n + line n * line n) +
    n * (lengthWeight n * lengthWeight n) + costWeight n * costWeight n

variable (p : IntCBP)
local notation "N" => p.code.length

lemma radius_le : p.radius ≤ radial N := Nat.add_le_add_right p.shape.2.2 1

lemma coord_form (j : Fin p.cols) (s : Bool) :
    Form 1 (side N) (fun x => p.coord x j s) := by
  have a := Form.linear (some (j,some s) : p.Vars) ((2*p.radius : ℕ):ℤ)
    (show _ ≤ 2*radial N by rw [Int.natAbs_natCast]; exact Nat.mul_le_mul_left _ p.radius_le)
  have b : Form (ι:=p.Vars) 1 (radial N) (fun _ => ((p.radius:ℤ):ℝ)) :=
    Form.constant _ (by rw [Int.natAbs_natCast]; exact p.radius_le)
  exact (a.sub b).changeFun fun x => by simp [coord]

lemma len_form (j : Fin p.cols) : Form 1 (side N) (fun x => p.len x j) := by
  apply (Form.linear (some (j,none) : p.Vars) (p.radius:ℤ)
    (by rw [Int.natAbs_natCast]; unfold side; have := p.radius_le; omega)).changeFun
  simp [len]

lemma error_form (i : Fin p.rows) :
    Form 2 (line N * line N + line N * line N) (fun x => ‖p.error (p.point x) i‖ ^ 2) := by
  have hr (j) := (p.mat_size i j).1.trans (Nat.le_succ _)
  have hi (j) := (p.mat_size i j).2.trans (Nat.le_succ _)
  have r : Form 1 (line N) (fun x => (p.error (p.point x) i).re) := by
    have t := Form.sum (fun j => ((p.coord_form j false).scale _ (hr j)).sub
      ((p.coord_form j true).scale _ (hi j)))
    have u := t.sub (Form.constant _ ((p.rhs_size i).1.trans (Nat.le_succ _)))
    apply (u.mono le_rfl (Nat.add_le_add_right (Nat.mul_le_mul_right _
      (show Fintype.card (Fin p.cols) ≤ N by simpa using p.shape.1)) _)).changeFun
    intro x; simp [error,point,Complex.re_sum,Complex.mul_re]
  have im : Form 1 (line N) (fun x => (p.error (p.point x) i).im) := by
    have t := Form.sum (fun j => ((p.coord_form j true).scale _ (hr j)).plus
      ((p.coord_form j false).scale _ (hi j)))
    have u := t.sub (Form.constant _ ((p.rhs_size i).2.trans (Nat.le_succ _)))
    apply (u.mono le_rfl (Nat.add_le_add_right (Nat.mul_le_mul_right _
      (show Fintype.card (Fin p.cols) ≤ N by simpa using p.shape.1)) _)).changeFun
    intro x; simp [error,point,Complex.im_sum,Complex.mul_im]
  apply (r.sq.plus im.sq).changeFun
  intro x; rw [Complex.sq_norm,Complex.normSq_apply,pow_two,pow_two]

lemma length_form (j : Fin p.cols) :
    Form 4 (lengthWeight N * lengthWeight N) (fun x => (p.len x j ^ 2 - ‖p.point x j‖^2)^2) := by
  apply ((p.len_form j).sq.sub ((p.coord_form j false).sq.plus (p.coord_form j true).sq)).sq.changeFun
  intro x; rw [Complex.sq_norm,Complex.normSq_apply]; simp [point,pow_two]

lemma cost_form :
    Form 2 (costWeight N * costWeight N)
      (fun x => ((∑ i, p.len x i) + p.slack x - p.cap)^2) := by
  have a : Form 1 (N*side N) (fun x => ∑ i, p.len x i) :=
    (Form.sum p.len_form).mono le_rfl
      (Nat.mul_le_mul_right _ (by simpa using p.shape.1))
  have t := Form.linear (none : p.Vars) (p.radius:ℤ)
    (show _ ≤ side N by rw [Int.natAbs_natCast]; unfold side; have := p.radius_le; omega)
  have h := (a.plus t).sub (Form.constant (p.cap:ℤ)
    (show _ ≤ side N by rw [Int.natAbs_natCast]; unfold side radial; have := p.shape.2.2; omega))
  exact h.sq.changeFun fun x => by simp [slack]

theorem residual_form : Form 4 (weight N) p.residual := by
  have a := (Form.sum p.error_form).mono (show 2 ≤ 4 by decide)
    (Nat.mul_le_mul_right _ (show Fintype.card (Fin p.rows) ≤ N by simpa using p.shape.2.1))
  have c := (Form.sum p.length_form).mono le_rfl
    (Nat.mul_le_mul_right _ (show Fintype.card (Fin p.cols) ≤ N by simpa using p.shape.1))
  exact (a.plus c).plus (p.cost_form.mono (by decide) le_rfl)

end Hull.IntCBP
#print axioms Hull.IntCBP.residual_form
