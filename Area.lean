import Hull
import Mathlib.Analysis.Convex.Measure

open ConnLean Schoenflies MeasureTheory Set
noncomputable section
namespace Hull

lemma motion_volume (m : PlaneRigidMotion) (s : Set Plane) (hs : IsOpen s) :
    volume (m.apply '' s) = volume s := by
  let l : Plane →ₗᵢ[ℝ] Plane :=
    { toFun := m.rotApply
      map_add' := m.rotApply_add
      map_smul' := m.rotApply_smul
      norm_map' := m.norm_rotApply }
  have h : MeasurePreserving m.apply volume volume :=
    (measurePreserving_add_right volume m.trans).comp (l.toLinearIsometryEquiv rfl).measurePreserving
  have ho : IsOpen (m.apply '' s) := m.toHomeomorph.isOpenMap _ hs
  simpa only [preimage_image_eq _ m.isometry.injective] using
    (h.measure_preimage ho.measurableSet.nullMeasurableSet).symm

def totalArea (d : ConnInstance) := ∑ i, volume (d.pieces i).interior

def occupied (d : ConnInstance) (m : Moves d) := ⋃ i, (m i).apply '' (d.pieces i).interior

theorem occupied_volume {d : ConnInstance} {m : Moves d} (h : Packing d m) :
    volume (occupied d m) = totalArea d := by
  have ho (i : Fin d.n) : IsOpen (d.pieces i).interior :=
    (d.pieces i).toSimplePolygon.isOpen_polyInt
  unfold occupied totalArea
  rw [measure_iUnion (fun i j hij => h i j hij)
    (fun i => ((m i).toHomeomorph.isOpenMap _ (ho i)).measurableSet), tsum_fintype]
  exact Finset.sum_congr rfl fun i _ => motion_volume _ _ (ho i)

def unionRegion (d : ConnInstance) (m : Moves d) := ⋃ i, (m i).apply '' (d.pieces i).region

lemma occupied_subset (d : ConnInstance) (m : Moves d) :
    occupied d m ⊆ unionRegion d m :=
  iUnion_mono fun _ => image_mono subset_closure

lemma compact_union (d : ConnInstance) (m : Moves d) : IsCompact (unionRegion d m) :=
  isCompact_iUnion fun i =>
    (d.pieces i).toSimplePolygon.isCompact_polyRegion.image (m i).isometry.continuous

theorem area_lower {d : ConnInstance} {m : Moves d} (h : Packing d m) :
    totalArea d ≤ volume (body d m) := by
  rw [← occupied_volume h]
  exact measure_mono ((occupied_subset d m).trans (subset_convexHull ℝ _))

theorem contains_interior (d : ConnInstance) (m : Moves d) {K : Set Plane}
    (hs : unionRegion d m ⊆ K) : (interior K).Nonempty := by
  let i : Fin d.n := ⟨0, d.hn⟩
  have ho : IsOpen ((m i).apply '' (d.pieces i).interior) :=
    (m i).toHomeomorph.isOpenMap _ (d.pieces i).toSimplePolygon.isOpen_polyInt
  have sub : (m i).apply '' (d.pieces i).interior ⊆ occupied d m :=
    subset_iUnion (fun j => (m j).apply '' (d.pieces j).interior) i
  exact
    ((d.pieces i).toSimplePolygon.nonempty_polyInt.image (m i).apply).mono
      (interior_maximal (sub.trans ((occupied_subset d m).trans hs)) ho)

theorem area_rigid {K H : Set Plane} (hk : IsCompact K) (hc : Convex ℝ H) (hn : (interior K).Nonempty)
    (hs : K ⊆ H) (hb : volume H ≤ volume K) : K = H := by
  have he : volume (H \ K) = 0 := by
    rw [measure_sdiff hs hk.measurableSet.nullMeasurableSet hk.measure_lt_top.ne]
    exact tsub_eq_zero_of_le hb
  have hi : interior H ⊆ K := by
    apply sdiff_eq_empty.mp
    apply (isOpen_interior.sdiff hk.isClosed).measure_eq_zero_iff volume |>.mp
    refine measure_mono_null ?_ he
    exact fun _ hx => ⟨interior_subset hx.1,hx.2⟩
  have ht := closure_minimal hi hk.isClosed
  rw [hc.closure_interior_eq_closure_of_nonempty_interior (hn.mono (interior_mono hs))] at ht
  exact hs.antisymm (subset_closure.trans ht)

theorem zero_waste {d : ConnInstance} {m : Moves d} (h : Packing d m)
    {K : Set Plane} (hc : Convex ℝ K) (hs : unionRegion d m ⊆ K)
    (hb : volume K ≤ totalArea d) : unionRegion d m = K := by
  apply area_rigid (compact_union d m) hc (contains_interior d m (Subset.refl _)) hs
  rw [← occupied_volume h] at hb
  exact hb.trans (measure_mono (occupied_subset d m))

end Hull
#print axioms Hull.zero_waste
