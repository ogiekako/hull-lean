import WalkBox
open ConnLean Schoenflies Set
noncomputable section
namespace Hull.Walk

variable {d : ConnInstance} {f : Family}

abbrev ChainOf (d : ConnInstance) := Chain (Fintype.card (Index d))

def origin (d : ConnInstance) (i : Fin d.n) := (d.pieces i).poly.vertex 0

def anchored (d : ConnInstance) (t : Fin d.n → Plane) : Moves d :=
  fun i => ⟨Plane.mk 1 0,by norm_num,t i - origin d i⟩

lemma shift_motion (m : Moves d) (h : ∀ i, Motion.translation.allows (m i)) (o : Plane)
    (i : Fin d.n) (x : Plane) :
    (anchored d (fun j => points d m ⟨j,0⟩ - o) i).apply x = (m i).apply x - o := by
  have ⟨a,b⟩ := h i
  ext k
  fin_cases k <;> simp [anchored,points,origin,PlaneRigidMotion.apply,PlaneRigidMotion.rotApply,a,b] <;> ring

lemma shift_packing (m : Moves d) (h : ∀ i, Motion.translation.allows (m i)) (o : Plane)
    (pk : Packing d m) :
    Packing d (anchored d (fun j => points d m ⟨j,0⟩ - o)) := by
  intro i j ne
  rw [Set.disjoint_left]
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
  rw [shift_motion m h,shift_motion m h,sub_left_inj] at eq
  exact Set.disjoint_left.mp (pk i j ne) ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩

def Bounded (d : ConnInstance) (L : ℝ) :=
  ∃ (t : Fin d.n → Plane) (p q : ChainOf d),
    (∀ i, Box L (t i)) ∧ (∀ i, Box L (p i) ∧ Box L (q i)) ∧
    Separated (normalizeConn d) (rigidMotionsToPlacement (scaled d (anchored d t))) ∧
    (∀ j, ∃ i, Below (q i) (points d (anchored d t) j) ∧ Below (points d (anchored d t) j) (p i)) ∧
    length p q ≤ L

theorem bounded_iff (x : Input f) :
    Yes .translation .perimeter x ↔ 0 ≤ x.budget ∧ Bounded x.data x.budget := by
  rw [perimeter_witness]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨m,hm,hs,p,q,h,l⟩
    let o := p 0
    let t := fun j => points x.data m ⟨j,0⟩ - o
    refine ⟨t,recenter p o,recenter q o,?_,box_pair l,?_,?_,by rwa [length_shift]⟩
    · intro j
      obtain ⟨i,a,b⟩ := h ⟨j,0⟩
      exact bracket_box (a.shift o) (b.shift o) (box_pair l i).2 (box_pair l i).1
    · rw [← separated_iff,← packing_triangles] at hs ⊢
      exact shift_packing m hm o hs
    intro j
    obtain ⟨i,a,b⟩ := h j
    have e : points x.data (anchored x.data t) j = points x.data m j - o :=
      shift_motion m hm o j.1 _
    rw [e]
    exact ⟨i,a.shift o,b.shift o⟩
  rintro ⟨t,p,q,_,_,s,h,l⟩
  exact ⟨anchored x.data t,fun _ => ⟨rfl,rfl⟩,s,p,q,h,l⟩

end Hull.Walk
#print axioms Hull.Walk.bounded_iff
