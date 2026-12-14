import FrameSpace
open ConnLean Schoenflies Set MeasureTheory
noncomputable section
namespace Hull.Cuts

/-- X is exactly the union of occupied regions. -/
inductive Layout : List (Set Plane) → Set Plane → Prop
  | nil : Layout [] ∅
  | cons {L X S} (f : PlaneRigidMotion) (tail : Layout L X)
      (dis : Disjoint (interior (f.apply '' S)) X) :
      Layout (S :: L) (f.apply '' S ∪ X)

def Fits (L : List (Set Plane)) (K : Set Plane) := ∃ X, Layout L X ∧ X ⊆ K
def AreaSix (L : List (Set Plane)) := ∃ X, Layout L X ∧ volume (convexHull ℝ X) ≤ ENNReal.ofReal 6
def Regular (L : List (Set Plane)) := ∀ S ∈ L, Solid S

variable {L : List (Set Plane)} {X S R : Set Plane} {e : ℝ}

lemma Layout.solid (h : Layout L X) (hr : Regular L) : Solid X := by
  induction h with
  | nil => exact empty_subset _
  | @cons l x s f tail dis ih =>
    have a := (hr s List.mem_cons_self).move f
    have b := ih (fun _ hs => hr _ (List.mem_cons_of_mem _ hs))
    exact union_subset (a.trans (closure_mono (interior_mono subset_union_left)))
      (b.trans (closure_mono (interior_mono subset_union_right)))

lemma Layout.map (h : Layout L X) (k : Plane ≃ₜ Plane) (u : Set Plane → Set Plane)
    (lift : ∀ (f : PlaneRigidMotion) (S : Set Plane), ∃ g : PlaneRigidMotion,
      k '' (f.apply '' S) = g.apply '' u S) :
    Layout (L.map u) (k '' X) := by
  induction h with
  | nil => simp only [List.map_nil,image_empty]; exact .nil
  | @cons l x s f tail dis ih =>
    obtain ⟨g,hg⟩ := lift f s
    rw [List.map_cons,image_union,hg]
    refine .cons g ih ?_
    rw [← hg,← k.image_interior,disjoint_image_iff k.injective]
    exact dis

lemma Layout.move (h : Layout L X) (f : PlaneRigidMotion) : Layout L (f.apply '' X) := by
  have a := h.map f.toHomeomorph id (fun g S => ⟨f.comp g,by
    rw [image_image]; exact congrArg (· '' S) (funext fun x => (f.comp_apply g x).symm)⟩)
  rw [List.map_id] at a
  exact a

def scale (e : ℝ) (S : Set Plane) := (fun x => e • x) '' S

def shift (he : e ≠ 0) (z : Plane) :=
  (Homeomorph.smulOfNeZero e he).trans (Homeomorph.addLeft z : Plane ≃ₜ Plane)

lemma scale_regular (he : e ≠ 0) (hr : Regular L) : Regular (L.map (scale e)) := by
  intro S h
  obtain ⟨U,hu,rfl⟩ := List.mem_map.mp h
  let k : Plane ≃ₜ Plane := Homeomorph.smulOfNeZero e he
  have a := image_mono (f := k) (hr _ hu)
  rw [k.image_closure,k.image_interior] at a
  exact a

lemma fits_scale (he : e ≠ 0) (z : Plane) (K : Set Plane) :
    Fits (L.map (scale e)) (shift he z '' K) ↔ Fits L K := by
  constructor
  · rintro ⟨X,h,hx⟩
    let k := shift he z
    have h' := h.map k.symm (scale e⁻¹) (fun f S => by
      let g : PlaneRigidMotion := ⟨f.rot,f.rot_unit,e⁻¹ • (f.trans-z)⟩
      refine ⟨g,?_⟩
      rw [scale,image_image,image_image]
      apply congrArg (· '' S)
      funext x
      change e⁻¹ • (-z + f.apply x) = f.rotApply (e⁻¹ • x) + e⁻¹ • (f.trans-z)
      rw [f.rotApply_smul,← smul_add,PlaneRigidMotion.apply]
      congr 1
      abel)
    have eq : scale e⁻¹ ∘ scale e = id := by
      funext S
      simp [scale,image_image,inv_smul_smul₀ he]
    rw [List.map_map,eq,List.map_id] at h'
    refine ⟨_,h',?_⟩
    rintro _ ⟨x,hx',rfl⟩
    obtain ⟨y,hy,rfl⟩ := hx hx'
    exact (k.symm_apply_apply y).symm ▸ hy
  · rintro ⟨X,h,hx⟩
    refine ⟨_,h.map (shift he z) (scale e) ?_,image_mono hx⟩
    intro f S
    let g : PlaneRigidMotion := ⟨f.rot,f.rot_unit,z + e • f.trans⟩
    refine ⟨g,?_⟩
    rw [scale,image_image,image_image]
    apply congrArg (· '' S)
    funext x
    change z + e • f.apply x = f.rotApply (e • x) + (z + e • f.trans)
    rw [PlaneRigidMotion.apply,f.rotApply_smul,smul_add]
    abel

end Hull.Cuts
