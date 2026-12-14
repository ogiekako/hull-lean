import Difference
open ConnLean Schoenflies
noncomputable section
namespace Hull.Difference

def origin (d : ConnInstance) (i : Fin d.n) := (d.pieces i).verts 0

def delta (d : ConnInstance) (j : Index d) :=
  (d.pieces j.1).verts j.2 - origin d j.1

def between (d : ConnInstance) (j : Index d) (i : ℕ) :=
  below (bot i) (anchor j.1.val) 0 (delta d j) ++
  below (anchor j.1.val) (top i) (delta d j) 0

def cover (d : ConnInstance) : List Clause :=
  QF.Listed.elems.map fun j => (List.range (count d+1)).map (between d j)

def links (n : ℕ) :=
  ((List.range n).map fun i => (top i,top (i+1))) ++
  ((List.range n).map fun i => (bot i,bot (i+1))) ++
  [(top n,bot n),(top 0,bot 0)]

variable (d : ConnInstance) (w : ℕ → Plane)

lemma vertex_eq (j : Index d) :
    complexToPlane (shift 1 (w (anchor j.1.val)) (delta d j)) =
      points d (Walk.anchored d (T d w)) j := by
  unfold points Walk.anchored Walk.origin
  simp only [RatSimplePolygon.verts_eq]
  ext i
  fin_cases i <;> simp [shift,delta,origin,complexToPlane,PlaneRigidMotion.apply,
    PlaneRigidMotion.rotApply,T] <;> ring

lemma shift_zero (x : Plane) : complexToPlane (shift 1 x 0) = x := by
  ext i; fin_cases i <;> simp [complexToPlane,shift]

lemma sat_map {α : Type} (l : List α) (g : α → List Row) :
    sat w (l.map g) ↔ ∃ i ∈ l, ∀ r ∈ g i, holds w r := by
  constructor
  · rintro ⟨a,ha,t⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact ⟨i,hi,t⟩
  rintro ⟨i,hi,t⟩
  exact ⟨g i,List.mem_map_of_mem hi,t⟩

lemma cover_iff :
    all w (cover d) ↔ ∀ j, ∃ i, Walk.Below (Q d w i) (points d (Walk.anchored d (T d w)) j) ∧
      Walk.Below (points d (Walk.anchored d (T d w)) j) (P d w i) := by
  simp only [all,cover,List.forall_mem_map,QF.Listed.complete,forall_const,sat_map,
    List.mem_range,between,List.forall_mem_append,below_iff,vertex_eq,shift_zero]
  exact forall_congr' fun _ =>
    ⟨fun ⟨i,h,t⟩ => ⟨⟨i,h⟩,t⟩,fun ⟨i,t⟩ => ⟨i.val,i.isLt,t⟩⟩

lemma links_eq :
    ((links (count d)).map (price w)).sum = Walk.length (P d w) (Q d w) := by
  simp only [links,List.map_append,List.sum_append,List.map_map,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,add_zero,Walk.length,Fintype.sum_sum_type,Fintype.sum_bool]
  have e (g : ℕ → ℝ) (n : ℕ) :
      ((List.range n).map g).sum = ∑ i : Fin n, g i.val := by
    rw [← List.sum_ofFn,List.ofFn_eq_map,← finRange_map_val,List.map_map]
    rfl
  rw [e,e]
  rfl

end Hull.Difference
#print axioms Hull.Difference.cover_iff
#print axioms Hull.Difference.links_eq
