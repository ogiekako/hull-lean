import CapLayout
import FrameLayouts

open ConnLean Schoenflies Set MeasureTheory Hull.Cuts
noncomputable section
namespace Hull.Hex

def Enclosed (X : Set Plane) :=
  ∃ V : Set Plane, V.Finite ∧ X ⊆ convexHull ℝ V ∧
    Cost.perimeter.measure (convexHull ℝ V) ≤ ENNReal.ofReal 292

def Budget (L : List (Set Plane)) := ∃ X, Layout L X ∧ Enclosed X

variable {X Y : Set Plane} {L : List (Set Plane)}

lemma Enclosed.move (h : Enclosed X) (f : PlaneRigidMotion) : Enclosed (f.apply '' X) := by
  obtain ⟨V,hv,sub,hb⟩ := h
  refine ⟨_,hv.image f.apply,?_,?_⟩
  · rw [moved_hull]; exact image_mono sub
  · rw [moved_hull]
    change μH[1] (frontier (f.toHomeomorph '' _)) ≤ _
    rw [← f.toHomeomorph.image_frontier]
    exact (f.isometry.hausdorffMeasure_image (Or.inl (by norm_num : (0:ℝ) ≤ 1)) _).trans_le hb

lemma oct_hull : H = convexHull ℝ (range (ratPointToPlane ∘ oct)) := by
  have h := polyRegion_subset_convexHull_vertices (⟨5,oct_border.poly⟩ : SimplePolygon)
  rw [region oct_border] at h
  refine subset_antisymm h (convexHull_min ?_ convex_H)
  rintro _ ⟨i,rfl⟩
  exact oct_border.mem i

lemma nonempty_G : (interior G).Nonempty := by
  rw [← region hex_border,SimplePolygon.interior_polyRegion_eq]
  exact SimplePolygon.nonempty_polyInt _

lemma only_caps (h : Enclosed (G ∪ upper ∪ X)) (hx : Solid X) (d : Apart G upper X) :
    X ⊆ right ∪ left := by
  obtain ⟨V,hv,sub,hb⟩ := h
  have frame : H ⊆ convexHull ℝ V := by
    rw [← H_hull]
    exact convexHull_min (subset_union_left.trans sub) (convex_convexHull _ _)
  have hk : IsCompact H := by rw [oct_hull]; exact Finite.isCompact_convexHull (𝕜 := ℝ) (finite_range _)
  have hn := nonempty_G.mono (interior_mono (subset_union_left.trans frame_sub))
  have eq := perimeter_rigid hk convex_H hn hv frame (hb.trans per_H.ge)
  have inc : X ⊆ H := (subset_union_right.trans sub).trans eq.symm.subset
  have hu : Solid upper := by
    let f := Homeomorph.addRight up
    have k := image_mono (f := f) solid
    rw [f.image_closure,f.image_interior] at k
    exact k
  have a := solid.separate (d.2.mono_right subset_union_left).symm
  have b := hu.separate (d.2.mono_right subset_union_right).symm
  apply hx.trans
  apply closure_minimal _ (right_closed.union left_closed)
  exact fun x hx => outside ⟨inc (interior_subset hx),fun h => h.elim
    (fun l => disjoint_left.mp a l hx) (fun r => disjoint_left.mp b r hx)⟩

def liftUp : PlaneRigidMotion := ⟨Plane.mk 1 0,by norm_num,up⟩

lemma lift_eq (x : Plane) : liftUp.apply x = x + up := by
  ext i; fin_cases i <;> simp [liftUp,PlaneRigidMotion.apply]

lemma normalize_pair (hr : Regular L) (h : Layout L X) {g : PlaneRigidMotion}
    (d : Apart G (g.apply '' G) X) (hb : Enclosed (G ∪ g.apply '' G ∪ X)) :
    Fits L (right ∪ left) := by
  have eq : g.apply '' G = upper ∨ g.apply '' G = (fun x => x-up) '' G := by
    obtain ⟨V,hv,sub,bd⟩ := hb
    have hg : G ⊆ convexHull ℝ V := subset_union_left.trans (subset_union_left.trans sub)
    exact lock hv (nonempty_G.mono (interior_mono hg)) hg
      (subset_union_right.trans (subset_union_left.trans sub)) d.1 bd
  rcases eq with e|e
  · rw [e] at d hb
    exact ⟨_,h,only_caps hb (h.solid hr) d⟩
  · have a := d.move liftUp
    have b := hb.move liftUp
    have u : liftUp.apply '' G = upper := by rw [funext lift_eq]; rfl
    have l : liftUp.apply '' (g.apply '' G) = G := by
      rw [e,image_image,show (fun x => liftUp.apply (x-up)) = id from
        funext fun x => by simp [lift_eq],image_id]
    rw [u,l] at a
    rw [image_union,image_union,u,l,union_comm upper G] at b
    have h' := h.move liftUp
    exact ⟨_,h',only_caps b (h'.solid hr) ⟨a.1.symm,by rw [union_comm]; exact a.2⟩⟩

theorem budget_iff (hr : Regular L) : Budget (G :: G :: L) ↔ Fits L (right ∪ left) := by
  constructor
  · rintro ⟨X,h,hb⟩
    obtain ⟨f,g,Y,k,d,rfl⟩ := split_frames h
    have a := d.move f.inv
    have b := hb.move f.inv
    have l : f.inv.apply '' (f.apply '' G) = G := by
      rw [image_image,show (fun x => f.inv.apply (f.apply x)) = id from funext f.left_inv,image_id]
    have r : f.inv.apply '' (g.apply '' G) = (f.inv.comp g).apply '' G := by
      rw [image_image]; exact congrArg (· '' G) (funext fun x => (f.inv.comp_apply g x).symm)
    rw [l,r] at a
    rw [image_union,image_union,l,r] at b
    exact normalize_pair hr (k.move f.inv) a b
  · rintro ⟨X,h,hx⟩
    have low := lower_sep.mono_right (union_subset_union (Subset.refl _) hx)
    have hi := upper_sep.mono_right hx
    have a : Disjoint (interior (liftUp.apply '' G)) X := by rw [funext lift_eq]; exact hi
    have b : Disjoint (interior (still.apply '' G)) (liftUp.apply '' G ∪ X) := by
      rw [still_apply,image_id,funext lift_eq]; exact low
    refine ⟨_,.cons still (.cons liftUp h a) b,_,finite_range (ratPointToPlane ∘ oct),?_⟩
    rw [← oct_hull,still_apply,image_id,funext lift_eq,← union_assoc]
    exact ⟨union_subset frame_sub (hx.trans caps_sub),per_H.le⟩

end Hull.Hex
#print axioms Hull.Hex.budget_iff
