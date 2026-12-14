import LiftedBlock
open scoped RealInnerProductSpace
noncomputable section
namespace Hull.IntCBP
open Newton

variable (p : IntCBP)

abbrev Axes := Fin p.cols × Bool
abbrev Data := Fin p.cols → ℂ
abbrev Residues := EuclideanSpace ℂ (Fin p.rows)

def pair (j : Fin p.cols) : Vec p.Axes →ₗ[ℝ] ℂ where
  toFun x := ⟨x (j,false),x (j,true)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := by apply Complex.ext <;> simp

lemma pair_upper (j : Fin p.cols) (x : Vec p.Axes) : ‖p.pair j x‖ ≤ 2 * ‖x‖ := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [two_mul]
  have t (b) : |x (j,b)| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x (j,b)
  exact add_le_add (t false) (t true)

lemma pair_lower (j : Fin p.cols) (x : Vec p.Axes) (b : Bool) :
    ‖x (j,b)‖ ≤ ‖p.pair j x‖ := by
  rw [Real.norm_eq_abs]
  cases b
  · exact Complex.abs_re_le_norm (p.pair j x)
  · exact Complex.abs_im_le_norm (p.pair j x)

variable (d : Fin p.cols → ℝ)
def dir (j : Fin p.cols) := d j • p.pair j

def motion (j : Fin p.cols) : Vec p.Axes →ₗ[ℝ] Block :=
  (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.comp ((p.dir d j).prod 0)

def rowMap (i : Fin p.rows) : Vec p.Axes →ₗ[ℝ] ℂ :=
  ∑ j, (p.mat i j).toComplex • p.dir d j

def penalty (δ : ℝ) : Vec p.Axes →ₗ[ℝ] p.Residues :=
  Real.sqrt (2/δ) • ((WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.comp
    (LinearMap.pi (p.rowMap d)))

structure Scaling (δ : ℝ) (z : p.Data) (d : Fin p.cols → ℝ) : Prop where
  pos : 0 < δ
  lo : ∀ i, δ ≤ 2*d i
  hi : ∀ i, d i ≤ ‖lift (z i) δ‖

variable {p d} {δ : ℝ} {z : p.Data} (s : p.Scaling δ z d)

lemma Scaling.nonneg (s : p.Scaling δ z d) (j) : 0 ≤ d j := by linarith [s.lo j,s.pos]

def Scaling.model (s : p.Scaling δ z d) :=
  assemble (fun j => lift (z j) δ) (p.motion d) (p.penalty d δ)
    (fun j => s.pos.trans_le (lift_lower _ s.pos)) (by
      intro i x
      change ‖lift (d i • p.pair i x) 0‖ ≤ _
      rw [lift_zero,norm_smul,Real.norm_eq_abs,abs_of_nonneg (s.nonneg i),mul_comm]
      exact mul_le_mul (p.pair_upper i x) (s.hi i) (s.nonneg i) (by positivity))

def trial (p : IntCBP) (d : Fin p.cols → ℝ) (z : p.Data) (x : Vec p.Axes) : p.Data :=
  fun j => z j + p.dir d j x

lemma Scaling.block (s : p.Scaling δ z d) (x) (j) :
    s.model.v x j = lift (p.trial d z x j) δ := by
  change lift (z j + p.dir d j x) (δ+0) = _
  rw [add_zero]; rfl

lemma Scaling.lower (s : p.Scaling δ z d) {M : ℝ} (hm : 1 ≤ M)
    (x : Vec p.Axes) (bound : ∀ j, ‖s.model.v x j‖ ≤ M) (h : Vec p.Axes) :
    δ^2 / (2*M^2) * ‖h‖ ≤ ‖s.model.J x h‖ := by
  have hd := s.pos
  have mp : 0 < M := by linarith
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm (δ^2),
    ← le_div_iff₀ (by positivity)]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  rintro ⟨j,b⟩
  rw [le_div_iff₀ (by positivity)]
  have t := lift_size (p.trial d z x j) (p.dir d j h) hd
  rw [← s.block] at t
  have l : ‖p.dir d j h‖ = d j * ‖p.pair j h‖ := by
    rw [dir,LinearMap.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg (s.nonneg j)]
  rw [l] at t
  have v : Real.sqrt ‖s.model.v x j‖ ≤ M :=
    Real.sqrt_le_iff.mpr ⟨mp.le,(bound j).trans (by nlinarith)⟩
  have u : δ * (d j * ‖p.pair j h‖) ≤ M^2 * ‖s.model.J x h‖ := by
    rw [pow_two]
    exact t.trans (mul_le_mul (mul_le_mul (bound j) v (Real.sqrt_nonneg _) mp.le)
      (s.model.q_le x h j) (size_nonneg ..) (by positivity))
  have w := mul_le_mul (s.lo j) (p.pair_lower j h b) (norm_nonneg _)
    (by have := s.nonneg j; positivity)
  linarith only [u,mul_le_mul_of_nonneg_left w hd.le]

end Hull.IntCBP
#print axioms Hull.IntCBP.Scaling.lower
