import Persistence
open ConnLean Schoenflies Schoenflies.Plane Set MeasureTheory Filter Topology
noncomputable section
namespace Hull.Cuts

def still : PlaneRigidMotion := ⟨Plane.mk 1 0,by norm_num,0⟩

@[simp] lemma still_apply : still.apply = id := by
  funext x
  ext i; fin_cases i <;> simp [still,PlaneRigidMotion.apply]

lemma plane_sq (x : Plane) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq,Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two,Real.norm_eq_abs]

lemma plane_bound {x : Plane} {a : ℝ} (h₀ : |x 0| ≤ a) (h₁ : |x 1| ≤ a) : ‖x‖ ≤ 2*a := by
  nlinarith [plane_sq x,abs_nonneg (x 0),abs_nonneg (x 1),sq_abs (x 0),sq_abs (x 1)]

lemma free_bound {e : ℝ} (he : e ≤ 1/2) {g : PlaneRigidMotion}
    {H : Set Plane} (hc : Convex ℝ H) (hb : volume H ≤ ENNReal.ofReal 6)
    (hp : P e ⊆ H) (hq : g.apply '' Q e ⊆ H) : ‖g.trans‖ ≤ 100 := by
  have ht : g.trans ∈ H := hq ⟨0,by norm_num [Q,T]; linarith,by
    ext i; fin_cases i <;> simp [PlaneRigidMotion.apply]⟩
  have ho := hp (show 0 ∈ P e by norm_num [P,T]; linarith)
  have ha := hp (show A ∈ P e by norm_num [P,T,A]; linarith)
  have hz := hp (show Plane.mk 1 (1/2) ∈ P e by norm_num [P,T]; linarith)
  have a := area_bound hc hb ho ha ht
  have b := area_bound hc hb ho ht ha
  have c := area_bound hc hb ho hz ht
  have d := area_bound hc hb ho ht hz
  norm_num [det,A] at a b c d
  have h (i : Fin 2) : |g.trans i| ≤ 50 := by
    have h₀ : |g.trans 0| ≤ 50 := abs_le.mpr ⟨by linarith,by linarith⟩
    have h₁ : |g.trans 1| ≤ 50 := abs_le.mpr ⟨by linarith,by linarith⟩
    fin_cases i; exact h₀; exact h₁
  exact (plane_bound (h 0) (h 1)).trans (by norm_num)

lemma anchor {x : Plane} {f : PlaneRigidMotion} (hx : ‖x‖ ≤ 10) (h : f.apply x ∈ T) :
    ‖f.trans‖ ≤ 100 := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  have bd : ‖f.apply x‖ ≤ 2*4 := plane_bound (by rw [abs_of_nonneg h₁]; linarith)
    (by rw [abs_of_nonneg h₂]; linarith)
  have ht : f.apply x - f.rotApply x = f.trans := by rw [PlaneRigidMotion.apply]; abel
  have hm := norm_sub_le (f.apply x) (f.rotApply x)
  rw [ht,f.norm_rotApply] at hm
  linarith

variable {F : ℕ → PlaneRigidMotion} {f : PlaneRigidMotion}

lemma motion_subseq (hb : ∀ n, ‖(F n).trans‖ ≤ 100) :
    ∃ f : PlaneRigidMotion, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Converges (F ∘ φ) f := by
  have mem (n) : params (F n) ∈ Metric.closedBall (0 : Plane) 1 ×ˢ Metric.closedBall (0 : Plane) 100 := by
    have h : ‖(F n).rot‖ ≤ 1 := by nlinarith [plane_sq (F n).rot,(F n).rot_unit]
    simpa [params,Metric.mem_closedBall] using And.intro h (hb n)
  obtain ⟨p,_,φ,hm,ht⟩ := ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).tendsto_subseq mem
  let k (x : Plane × Plane) := x.1 0 ^ 2 + x.1 1 ^ 2
  have hc : Continuous k := by unfold k; fun_prop
  have h : k p = 1 := tendsto_nhds_unique ((hc.tendsto p).comp ht)
    (by simp only [Function.comp_def,k,params,PlaneRigidMotion.rot_unit]; exact tendsto_const_nhds)
  exact ⟨⟨p.1,h,p.2⟩,φ,hm,ht⟩

lemma small_eventually (hf : Converges F f) (hi : f.apply = id) :
    ∀ᶠ n in atTop, 0 ≤ (F n).rot 0 ∧ err (F n) ≤ 1/100000 := by
  have z := congrFun hi 0
  have d := congrFun hi D
  have t (i : Fin 2) : f.trans i = 0 := by
    have w := congrArg (fun p : Plane => p i) z
    fin_cases i <;> simpa [PlaneRigidMotion.apply] using w
  have l := congrArg (fun p : Plane => p 0) d
  have r := congrArg (fun p : Plane => p 1) d
  simp [PlaneRigidMotion.apply,D,t] at l r
  have c : f.rot 0 = 1 := by linarith
  have s : f.rot 1 = 0 := by linarith
  let U := {p : Plane × Plane | 0 < p.1 0 ∧ |p.2 0| + |p.2 1| + |p.1 1| < 1/100000}
  have ho : IsOpen U := by
    have h₀ : Continuous (fun p : Plane × Plane => p.1 0) := by fun_prop
    have h₁ : Continuous (fun p : Plane × Plane => |p.2 0| + |p.2 1| + |p.1 1|) := by fun_prop
    exact (isOpen_lt continuous_const h₀).inter (isOpen_lt h₁ continuous_const)
  have hm : params f ∈ U := by norm_num [params,U,t,c,s]
  unfold Converges at hf
  exact (hf.eventually (ho.eventually_mem hm)).mono fun n h => ⟨h.1.le,h.2.le⟩

end Hull.Cuts
