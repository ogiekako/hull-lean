import Hexagon
open ConnLean Schoenflies Set MeasureTheory
noncomputable section
namespace Hull.Hex

variable {g : PlaneRigidMotion}

lemma contact (hd : Disjoint (interior G) (interior (g.apply '' G))) (bd : ‖g.trans‖ ≤ 50) :
    g.trans 0 = 0 ∧ |g.trans 1| = 50 ∧ g.rot 1 = 0 := by
  let x := (1/2:ℝ) • g.trans
  let y := g.inv.apply x
  have h : g.apply y = x := g.right_inv _
  have e : g.rotApply y = -x := by
    rw [PlaneRigidMotion.apply] at h
    have z : x+x = g.trans := by unfold x; rw [← add_smul]; norm_num
    exact (eq_sub_of_add_eq h).trans (by rw [← z]; abel)
  have bx : ‖x‖ ≤ 25 := by
    unfold x; rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
    linarith
  have by' : ‖y‖ ≤ 25 := by rw [← g.norm_rotApply,e,norm_neg]; exact bx
  have nx : x ∉ interior G := fun hx =>
    disjoint_left.mp ((solid.move g).separate hd.symm) ⟨_,(disk by').1,h⟩ hx
  have ny : y ∉ interior G := by
    intro hy
    have hv : x ∈ interior (g.apply '' G) := by
      rw [← show g.apply '' interior G = interior (g.apply '' G) from g.toHomeomorph.image_interior _]
      exact ⟨_,hy,h⟩
    exact disjoint_left.mp (solid.separate hd) (disk bx).1 hv
  obtain ⟨x₀,x₁⟩ := (disk bx).2 nx
  obtain ⟨y₀,y₁⟩ := (disk by').2 ny
  have eq := congrArg (fun z : Plane => z 0) e
  simp [x₀,y₀] at eq
  have zero : g.rot 1 = 0 := by
    have yn : y 1 ≠ 0 := by intro u; simp [u] at y₁
    rcases eq with h|h
    · exact h
    exact (yn h).elim
  simp only [x,PiLp.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at x₀ x₁
  exact ⟨by linarith,by linarith,zero⟩

lemma neg_mem {x : Plane} (h : x ∈ G) : -x ∈ G := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  simp only [G,mem_setOf_eq,PiLp.neg_apply,abs_neg]
  rw [show 3 * -x 0 + 4 * -x 1 = -(3*x 0+4*x 1) by ring,
      show 4 * -x 0 - 3 * -x 1 = -(4*x 0-3*x 1) by ring,abs_neg,abs_neg]
  exact ⟨h₁,h₂,h₃⟩

lemma aligned (h : g.rot 1 = 0) :
    g.apply '' G = (fun x => x + g.trans) '' G := by
  have cases : g.rot 0 = 1 ∨ g.rot 0 = -1 := by
    have e := g.rot_unit
    rw [h] at e
    have m : (g.rot 0-1)*(g.rot 0+1) = 0 := by nlinarith
    exact (mul_eq_zero.mp m).imp (fun l => by linarith) (fun l => by linarith)
  rcases cases with c|c
  · have id (x : Plane) : g.rotApply x = x := by
      ext i; fin_cases i <;> simp [c,h]
    simp only [PlaneRigidMotion.apply,id]
  · have flip (x : Plane) : g.rotApply x = -x := by
      ext i; fin_cases i <;> simp [c,h]
    apply subset_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨-x,neg_mem hx,by simp [PlaneRigidMotion.apply,flip]⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨-x,neg_mem hx,by simp [PlaneRigidMotion.apply,flip]⟩

def up := Plane.mk 0 50

theorem lock {V : Set Plane} (hv : V.Finite) (hn : (interior (convexHull ℝ V)).Nonempty)
    (h : G ⊆ convexHull ℝ V) (k : g.apply '' G ⊆ convexHull ℝ V)
    (hd : Disjoint (interior G) (interior (g.apply '' G)))
    (hb : Cost.perimeter.measure (convexHull ℝ V) ≤ ENNReal.ofReal 292) :
    g.apply '' G = (fun x => x + up) '' G ∨ g.apply '' G = (fun x => x - up) '' G := by
  obtain ⟨hx,hy,s⟩ := contact hd (hex_lower hv hn h k hb)
  rw [aligned s]
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 50)).mp hy with y|y
  · left; rw [show g.trans = up by ext i; fin_cases i <;> simp [up,hx,y]]
  · right; rw [show g.trans = -up by ext i; fin_cases i <;> simp [up,hx,y]]
    simp only [sub_eq_add_neg]

end Hull.Hex
#print axioms Hull.Hex.lock
