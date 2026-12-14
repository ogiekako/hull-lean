import Layout
open ConnLean Schoenflies Set MeasureTheory
noncomputable section
namespace Hull.Cuts

variable {L : List (Set Plane)} {X S R : Set Plane} {e : ℝ}

lemma add_frames (hr : Regular L) (hs : Solid R) (f g : PlaneRigidMotion)
    (h : Layout L X) (d : Apart (f.apply '' S) (g.apply '' R) X) :
    Layout (S :: R :: L) (f.apply '' S ∪ (g.apply '' R ∪ X)) := by
  have u := h.solid hr
  exact .cons f (.cons g h (u.separate (d.2.mono_right subset_union_right)).symm)
    (disjoint_union_right.mpr ⟨((hs.move g).separate d.1.symm).symm,
      (u.separate (d.2.mono_right subset_union_left)).symm⟩)

lemma split_frames (h : Layout (S :: R :: L) X) :
    ∃ (f g : PlaneRigidMotion) (Y : Set Plane), Layout L Y ∧ Apart (f.apply '' S) (g.apply '' R) Y ∧
      X = f.apply '' S ∪ g.apply '' R ∪ Y := by
  cases h with
  | cons f tail d =>
    cases tail with
    | cons g rest k =>
      obtain ⟨l,r⟩ := disjoint_union_right.mp d
      exact ⟨f,g,_,rest,⟨l.mono_right interior_subset,disjoint_union_right.mpr
        ⟨r.symm.mono_left interior_subset,k.symm.mono_left interior_subset⟩⟩,
        (union_assoc ..).symm⟩

lemma normalize_area (f : PlaneRigidMotion) (X : Set Plane) :
    volume (convexHull ℝ (f.apply '' X)) ≤ volume (convexHull ℝ X) := by
  apply le_trans (full_area (convex_convexHull _ _))
  rw [piece_interior f X,motion_volume _ _ isOpen_interior]
  exact measure_mono interior_subset

lemma Apart.move (h : Apart S R X) (f : PlaneRigidMotion) :
    Apart (f.apply '' S) (f.apply '' R) (f.apply '' X) := by
  let k := f.toHomeomorph
  change Apart (k '' S) (k '' R) (k '' X)
  unfold Apart
  rw [← k.image_interior,← k.image_interior,← k.image_interior,← image_union,
    disjoint_image_iff k.injective,disjoint_image_iff k.injective]
  exact h

theorem square_frame (he : 0 < e) (hu : e ≤ 1/4) (lock : Fixed e) (hr : Regular L) :
    Fits (Ps e :: Qs e :: L) T ↔ Fits L (square e) := by
  constructor
  · rintro ⟨X,h,hx⟩
    obtain ⟨f,g,Y,k,d,rfl⟩ := split_frames h
    rw [union_subset_iff,union_subset_iff] at hx
    exact ⟨Y,k,(square_space he hu lock (k.solid hr)).mp ⟨f,g,d,hx.1.1,hx.1.2,hx.2⟩⟩
  · rintro ⟨Y,h,hy⟩
    obtain ⟨f,g,d,p,q,u⟩ := (square_space he hu lock (h.solid hr)).mpr hy
    exact ⟨_,add_frames hr (solid_cut hu 1 0 (by decide)).1 f g h d,
      union_subset p (union_subset q u)⟩

theorem area_frame (he : 0 < e) (hu : e ≤ 1/4) (lock : Free e) (hr : Regular L) :
    AreaSix (P e :: Q e :: L) ↔ Fits L (corner e) := by
  constructor
  · rintro ⟨X,h,hx⟩
    obtain ⟨f,g,Y,k,d,rfl⟩ := split_frames h
    have t := k.move f.inv
    refine ⟨_,t,(triangle_space he hu lock (t.solid hr)).mp ⟨f.inv.comp g,?_⟩⟩
    have a := d.move f.inv
    have b := (normalize_area f.inv _).trans hx
    have l : f.inv.apply '' (f.apply '' P e) = P e := by
      rw [image_image,show (fun x => f.inv.apply (f.apply x)) = id from funext f.left_inv,image_id]
    have r : f.inv.apply '' (g.apply '' Q e) = (f.inv.comp g).apply '' Q e := by
      rw [image_image]; exact congrArg (· '' Q e) (funext fun x => (f.inv.comp_apply g x).symm)
    rw [l,r] at a
    rw [image_union,image_union,l,r] at b
    exact ⟨a,b⟩
  · rintro ⟨Y,h,hy⟩
    obtain ⟨g,d,hv⟩ := (triangle_space he hu lock (h.solid hr)).mpr hy
    have a : Apart (still.apply '' P e) (g.apply '' Q e) Y := by rw [still_apply,image_id]; exact d
    refine ⟨_,add_frames hr (solid_cut hu 1 0 (by decide)).2 still g h a,?_⟩
    rw [still_apply,image_id,← union_assoc]
    exact hv

end Hull.Cuts
#print axioms Hull.Cuts.area_frame
#print axioms Hull.Cuts.square_frame
