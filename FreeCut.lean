import CutArea
open ConnLean Schoenflies Schoenflies.Plane Set MeasureTheory
noncomputable section
namespace Hull.Cuts

def T := {x : Plane | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 4*x 0+3*x 1 ≤ 12}
def P (e : ℝ) := {x ∈ T | x 1 ≤ x 0 ∧ x 1 ≤ (1-e)*12/7}
def Q (e : ℝ) := {x ∈ T | x 0 ≤ x 1 ∧ x 0 ≤ (1-e)*12/7}

def Near (g : PlaneRigidMotion) := 0 ≤ g.rot 0 ∧ |g.rot 1| ≤ 1/1000 ∧
  |g.trans 0| ≤ 1/1000 ∧ |g.trans 1| ≤ 1/1000

lemma inv_near {g : PlaneRigidMotion} (h : Near g) :
    let y := g.inv.apply (Plane.mk (1/2) (1/2))
    0 < y 0 ∧ y 0 < 3/4 ∧ 0 < y 1 ∧ y 1 < 3/4 := by
  obtain ⟨hc,hs,hu,hv⟩ := h
  have cb : |g.rot 0| ≤ 1 := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num,by nlinarith [g.rot_unit,sq_nonneg (g.rot 1)]⟩
  have sb : |g.rot 1| ≤ 1 := by linarith
  have prod {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1/1000) :
      -(1/1000) ≤ x*y ∧ x*y ≤ 1/1000 := by
    apply abs_le.mp
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hx |>.trans hy
  have near : 9/10 ≤ g.rot 0 := by nlinarith [g.rot_unit,sq_abs (g.rot 1),abs_nonneg (g.rot 1)]
  simp only [PlaneRigidMotion.apply,PlaneRigidMotion.inv,PiLp.add_apply,
    PlaneRigidMotion.rotApply_zero,PlaneRigidMotion.rotApply_one,PiLp.neg_apply]
  simp
  constructor <;> [skip; constructor <;> [skip; constructor]] <;>
    linarith [prod cb hu,prod cb hv,prod sb hu,prod sb hv,abs_le.mp hs,abs_le.mp cb]

lemma seam {e : ℝ} (he : e ≤ 1/2) {g : PlaneRigidMotion} (h : Near g)
    (hd : Disjoint (P e) (g.apply '' interior (Q e))) :
    g.rot 0*(g.trans 0-g.trans 1) ≤ g.rot 1*(1-g.trans 0-g.trans 1) := by
  let x := Plane.mk (1/2) (1/2)
  let y := g.inv.apply x
  by_contra! bad
  have hy : y 0 < y 1 := by
    simp [y,x,PlaneRigidMotion.apply,PlaneRigidMotion.inv]
    linarith
  have hx : x ∈ P e := by norm_num [x,P,T]; linarith
  refine disjoint_left.mp hd hx ⟨y,?_,g.right_inv x⟩
  let S := {z : Plane | 0 < z 0 ∧ z 0 < z 1 ∧ z 1 < 3/4}
  have ho : IsOpen S := by
    unfold S
    have f (i : Fin 2) : Continuous (fun z : Plane => z i) := by fun_prop
    exact (isOpen_lt continuous_const (f 0)).inter
      ((isOpen_lt (f 0) (f 1)).inter (isOpen_lt (f 1) continuous_const))
  have inc : S ⊆ Q e := by
    rintro z ⟨h₁,h₂,h₃⟩
    exact ⟨⟨h₁.le,by linarith,by linarith⟩,h₂.le,by linarith⟩
  exact interior_maximal inc ho ⟨(inv_near h).1,hy,(inv_near h).2.2.2⟩

theorem free_local {e : ℝ} (he : e ≤ 1/2) {g : PlaneRigidMotion} (h : Near g)
    (hd : Disjoint (P e) (g.apply '' interior (Q e)))
    (hv : volume (convexHull ℝ (P e ∪ g.apply '' Q e)) ≤ ENNReal.ofReal 6) :
    ∀ x, g.apply x = x := by
  let A := Plane.mk 3 0
  let B := Plane.mk 0 4
  let Z := Plane.mk (33/14) (6/7)
  let H := convexHull ℝ (P e ∪ g.apply '' Q e)
  have hc := convex_convexHull ℝ (P e ∪ g.apply '' Q e)
  have hp : P e ⊆ H := subset_union_left.trans (subset_convexHull ℝ _)
  have hq (x) (hx : x ∈ Q e) : g.apply x ∈ H :=
    subset_convexHull ℝ _ (Or.inr ⟨x,hx,rfl⟩)
  have ho := hp (show 0 ∈ P e by norm_num [P,T]; linarith)
  have ha := hp (show A ∈ P e by norm_num [A,P,T]; linarith)
  have hz := hp (show Z ∈ P e by norm_num [Z,P,T]; linarith)
  have ht := hq 0 (by norm_num [Q,T]; linarith)
  have hb := hq B (by norm_num [B,Q,T]; linarith)
  have h₁ := area_bound hc hv ho ha hb
  have h₂ := area_bound hc hv ht ha hb
  have h₃ := split_bound hc hv ho ha hz hb (by norm_num [A,Z,det])
  have test := seam he h hd
  obtain ⟨c,s,u,v⟩ := h
  simp [A,B,Z,det,PlaneRigidMotion.apply] at h₁ h₂ h₃
  obtain ⟨hc',hs',hu',hv'⟩ := free_zero g.rot_unit c s u v
    (by linarith) (by linarith) (by
      have pos : 9/10 ≤ g.rot 0 := by nlinarith [g.rot_unit,sq_abs (g.rot 1),abs_nonneg (g.rot 1)]
      specialize h₃ (by linarith [abs_le.mp s,abs_le.mp u,abs_le.mp v])
      linarith) test
  intro x
  ext i; fin_cases i <;> simp [PlaneRigidMotion.apply,hc',hs',hu',hv']

end Hull.Cuts
#print axioms Hull.Cuts.free_local
