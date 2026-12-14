import Blocker

open ConnLean Schoenflies Set MeasureTheory Hull.Cuts
noncomputable section
namespace Hull.Hex

lemma move_fits (f : PlaneRigidMotion) {L : List (Set Plane)} {K : Set Plane} :
    Fits L (f.apply '' K) ↔ Fits L K := by
  constructor
  · rintro ⟨X,h,hx⟩
    refine ⟨_,h.move f.inv,?_⟩
    rintro _ ⟨x,inc,rfl⟩
    obtain ⟨z,hz,rfl⟩ := hx inc
    rwa [f.left_inv]
  · rintro ⟨X,h,hx⟩
    exact ⟨_,h.move f,image_mono hx⟩

lemma right_closed : IsClosed right := by
  rw [right_eq]; exact (block_compact.image east.isometry.continuous).isClosed

lemma left_closed : IsClosed left := by
  rw [left_eq]; exact (block_compact.image west.isometry.continuous).isClosed

lemma fills_cap {g : PlaneRigidMotion} (h : g.apply '' block ⊆ right ∪ left) :
    g.apply '' block = right ∨ g.apply '' block = left := by
  let p : SimplePolygon := ⟨0,block_border.poly⟩
  have eq : (g.mapSimplePolygon p).polyRegion = g.apply '' block := by
    rw [PlaneRigidMotion.polyRegion_mapSimplePolygon,show p.polyRegion = block from region block_border]
  have fin : (right ∩ left).Finite := by rw [caps_disjoint.inter_eq]; exact finite_empty
  have a := two_pockets _ right_closed left_closed fin (eq.subset.trans h)
  rw [eq] at a
  rw [right_eq,left_eq] at a ⊢
  exact a.imp block_fills block_fills

lemma exclude_cap {X K U : Set Plane} (h : X ⊆ K ∪ U) (hx : Solid X)
    (hk : Solid K) (hu : IsClosed U) (d : Disjoint (interior K) X) : X ⊆ U := by
  have dis := hk.separate (d.mono_right interior_subset)
  exact hx.trans (closure_minimal (fun _ hi => (h (interior_subset hi)).resolve_left
    (disjoint_left.mp dis.symm hi)) hu)

theorem cap_layout {L : List (Set Plane)} (hr : Regular L) :
    Fits (block :: L) (right ∪ left) ↔ Fits L block := by
  have hs := solid_of_convex block_convex block_nonempty
  constructor
  · rintro ⟨_,h,inc⟩
    cases h with
    | cons g k dis =>
      obtain ⟨a,b⟩ := union_subset_iff.mp inc
      rcases fills_cap a with e|e
      · rw [e] at dis
        have sub := exclude_cap b (k.solid hr) (by rw [right_eq]; exact hs.move _) left_closed dis
        rw [left_eq] at sub
        exact (move_fits west).mp ⟨_,k,sub⟩
      · rw [e] at dis
        rw [union_comm] at b
        have sub := exclude_cap b (k.solid hr) (by rw [left_eq]; exact hs.move _) right_closed dis
        rw [right_eq] at sub
        exact (move_fits east).mp ⟨_,k,sub⟩
  · intro h
    obtain ⟨X,hx,sub⟩ := (move_fits east).mpr h
    rw [← right_eq] at sub
    have dis : Disjoint (interior (west.apply '' block)) X := by
      rw [← left_eq]
      exact caps_disjoint.symm.mono interior_subset sub
    exact ⟨_,.cons west hx dis,union_subset (by rw [← left_eq]; exact subset_union_right)
      (sub.trans subset_union_left)⟩

end Hull.Hex
#print axioms Hull.Hex.cap_layout
