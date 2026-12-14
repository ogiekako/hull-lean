import Scalene

open ConnLean Schoenflies Set MeasureTheory Filter
noncomputable section
namespace Hull.Cuts

def eventualBody (H : ℕ → Set Plane) := {x | ∀ᶠ n in atTop, x ∈ H n}

lemma eventual_convex {H : ℕ → Set Plane} (hc : ∀ n, Convex ℝ (H n)) :
    Convex ℝ (eventualBody H) := by
  intro x hx y hy a b ha hb hab
  exact (Eventually.and hx hy).mono fun n h => hc n h.1 h.2 ha hb hab

lemma eventual_area {H : ℕ → Set Plane} (hc : ∀ n, Convex ℝ (H n))
    (hb : ∀ n, volume (H n) ≤ ENNReal.ofReal 6) :
    volume (closure (eventualBody H)) ≤ ENNReal.ofReal 6 := by
  let K (i : ℕ) := {x | ∀ n ≥ i, x ∈ H n}
  have m : Monotone K := fun _ _ h _ hx n hn => hx n (h.trans hn)
  have e : eventualBody H = ⋃ i, K i := by
    ext x
    simp only [eventualBody,K,mem_setOf_eq,mem_iUnion,eventually_atTop]
  rw [closure_eq_self_union_frontier]
  refine (measure_union_le _ _).trans ?_
  rw [(eventual_convex hc).addHaar_frontier volume,add_zero,e,m.measure_iUnion]
  exact iSup_le fun i => (measure_mono (show K i ⊆ H i from fun _ h => h i le_rfl)).trans (hb i)

lemma full_area {S : Set Plane} (hc : Convex ℝ S) :
    volume S ≤ volume (interior S) := by
  have h := measure_mono (μ := volume) (subset_closure (s := S))
  rw [closure_eq_interior_union_frontier] at h
  exact h.trans ((measure_union_le _ _).trans (by rw [hc.addHaar_frontier volume,add_zero]))

lemma moved_hull (f : PlaneRigidMotion) (U : Set Plane) :
    convexHull ℝ (f.apply '' U) = f.apply '' convexHull ℝ U := by
  have aux (g : PlaneRigidMotion) (S : Set Plane) :
      convexHull ℝ (g.apply '' S) ⊆ g.apply '' convexHull ℝ S := by
    apply convexHull_min (image_mono (subset_convexHull ℝ _))
    rw [convex_iff_segment_subset]
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [← g.image_segment]
    exact image_mono ((convex_convexHull ℝ _).segment_subset hx hy)
  refine (aux _ _).antisymm ?_
  have h := aux f.inv (f.apply '' U)
  rw [image_image,show (fun x => f.inv.apply (f.apply x)) = id from funext f.left_inv,image_id] at h
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,rfl⟩ := h hx
  rwa [f.right_inv]

abbrev piece (f : PlaneRigidMotion) (U : Set Plane) := convexHull ℝ (f.apply '' U)

lemma piece_interior (f : PlaneRigidMotion) (U : Set Plane) :
    interior (piece f U) = f.apply '' interior (convexHull ℝ U) := by
  rw [piece,moved_hull]
  exact (f.toHomeomorph.image_interior _).symm

lemma piece_area (f : PlaneRigidMotion) (U : Set Plane) :
    volume (convexHull ℝ U) ≤ volume (interior (piece f U)) := by
  rw [piece_interior,motion_volume _ _ isOpen_interior]
  exact full_area (convex_convexHull _ _)

lemma triangle_lower (a b : Plane) :
    ENNReal.ofReal (|Plane.det a b| / 2) ≤ volume (convexHull ℝ ({0,a,b} : Set Plane)) := by
  let U : Set Plane := {0,a,b}
  have h := contains_fan (convex_convexHull ℝ U)
    (subset_convexHull ℝ U (show (0 : Plane) ∈ U by simp [U]))
    (subset_convexHull ℝ U (show a ∈ U by simp [U]))
    (subset_convexHull ℝ U (show b ∈ U by simp [U]))
  have m := measure_mono (μ := volume) h
  rw [fan_volume,sub_zero,sub_zero] at m
  exact m

lemma lower_left (f : PlaneRigidMotion) :
    ENNReal.ofReal (18/7) ≤ volume (interior (piece f V)) := by
  apply le_trans _ (piece_area f V)
  rw [show (18:ℝ)/7 = |Plane.det A D| / 2 by norm_num [A,D,Plane.det]]
  exact triangle_lower A D

lemma lower_right (f : PlaneRigidMotion) :
    ENNReal.ofReal (24/7) ≤ volume (interior (piece f W)) := by
  apply le_trans _ (piece_area f W)
  rw [show (24:ℝ)/7 = |Plane.det D B| / 2 by norm_num [D,B,Plane.det]]
  exact triangle_lower D B

lemma nonempty_left (f : PlaneRigidMotion) : (interior (piece f V)).Nonempty := by
  by_contra! h
  have m := lower_left f
  rw [h,measure_empty] at m
  norm_num at m

lemma nonempty_right (g : PlaneRigidMotion) : (interior (piece g W)).Nonempty := by
  by_contra! h
  have m := lower_right g
  rw [h,measure_empty] at m
  norm_num at m

theorem tile_of_area {f g : PlaneRigidMotion} {H : Set Plane} (hc : Convex ℝ H)
    (hb : volume H ≤ ENNReal.ofReal 6)
    (hp : piece f V ⊆ H) (hq : piece g W ⊆ H)
    (hd : Disjoint (interior (piece f V)) (interior (piece g W))) :
    piece f V ∪ piece g W = H := by
  have comp (k : PlaneRigidMotion) {U : Set Plane} (hu : U.Finite) : IsCompact (piece k U) :=
    Finite.isCompact_convexHull (𝕜 := ℝ) (hu.image k.apply)
  apply area_rigid ((comp f (by simp [V])).union (comp g (by simp [W]))) hc
    ((nonempty_left f).mono (interior_mono subset_union_left)) (union_subset hp hq)
  apply le_trans _ (measure_mono (union_subset_union
    (interior_subset (s := piece f V)) (interior_subset (s := piece g W))))
  rw [measure_union hd isOpen_interior.measurableSet]
  refine hb.trans (le_trans ?_ (add_le_add (lower_left f) (lower_right g)))
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

end Hull.Cuts
#print axioms Hull.Cuts.tile_of_area
