import Projection
import Pockets
import Certificate

open ConnLean Schoenflies Set MeasureTheory
noncomputable section
namespace Hull
variable {K V : Set Plane}

lemma perimeter_finite (hv : V.Finite) (hn : (interior (convexHull ℝ V)).Nonempty) :
    μH[1] (frontier (convexHull ℝ V)) ≠ ⊤ := by
  obtain ⟨inst,p,q,_,ends,_⟩ := enumerate_faces hv hn
  rw [face_union hv hn]
  apply ne_top_of_le_ne_top _ (measure_iUnion_le _)
  rw [tsum_fintype]
  exact (ENNReal.sum_ne_top.mpr fun i _ => by
    rw [(ends i).2.2,hausdorffMeasure_segment,edist_dist]
    exact ENNReal.ofReal_ne_top)

lemma perimeter_rigid (hk : IsCompact K) (hc : Convex ℝ K) (hn : (interior K).Nonempty)
    (hv : V.Finite) (sub : K ⊆ convexHull ℝ V)
    (hb : Cost.perimeter.measure (convexHull ℝ V) ≤ Cost.perimeter.measure K) :
    K = convexHull ℝ V := by
  refine sub.antisymm ?_
  intro x hx
  by_contra h
  have hK := hn.mono interior_subset
  have hH := hn.mono (interior_mono sub)
  obtain ⟨v,hu,p,hp,cut,lt⟩ := separating_direction hk hc hK h
  obtain ⟨a,b,ne,inc⟩ := crossing_edge hv hH hx (sub hp) hu lt
  have comp := Finite.isCompact_convexHull (𝕜 := ℝ) hv
  have strict := cut_shorter comp (perimeter_finite hv hH) hu _ ne inc
  have weak := perimeter_mono hk hc hK
    (comp.inter_right (isClosed_le (height_cont v) continuous_const)) (subset_inter sub cut)
  exact strict.not_ge (hb.trans weak)

/-- Either objective forces an enclosing polygon to coincide with its tight frame. -/
theorem rigid (c : Cost) (hk : IsCompact K) (hc : Convex ℝ K) (hn : (interior K).Nonempty)
    (hv : V.Finite) (sub : K ⊆ convexHull ℝ V)
    (hb : c.measure (convexHull ℝ V) ≤ c.measure K) : K = convexHull ℝ V := by
  cases c
  · exact area_rigid hk (convex_convexHull ℝ V) hn sub hb
  · exact perimeter_rigid hk hc hn hv sub hb

/-- Once the frame is fixed, all remaining pieces lie in the closed pocket. -/
theorem frame_pocket (c : Cost) (d : ConnInstance) (m : Moves d) (pack : Packing d m)
    (frame : Set (Fin d.n)) (hk : IsCompact K) (hc : Convex ℝ K)
    (hn : (interior K).Nonempty)
    (he : K = convexHull ℝ (⋃ i : frame, (placed d m i.val).polyRegion))
    (hb : c.measure (body d m) ≤ c.measure K) :
    body d m = K ∧ ∀ i ∉ frame, (placed d m i).polyRegion ⊆
      closure (K \ ⋃ j : frame, (placed d m j.val).polyRegion) := by
  have inc (i : Fin d.n) : (placed d m i).polyRegion ⊆ body d m := by
    rw [placed,PlaneRigidMotion.polyRegion_mapSimplePolygon]
    exact (subset_iUnion (fun j => (m j).apply '' (d.pieces j).region) i).trans
      (subset_convexHull ℝ _)
  have hsub : K ⊆ body d m := by
    rw [he]
    exact convexHull_min (iUnion_subset fun i => inc i.val) (convex_convexHull _ _)
  have eq : body d m = K := by
    rw [body_vertices,← points_range] at hsub hb ⊢
    exact (rigid c hk hc hn (finite_range _) hsub hb).symm
  refine ⟨eq,fun i hi => pocket _ (fun j : frame => placed d m j.val)
    ((inc i).trans eq.subset) (fun j => ?_)⟩
  rw [placed,placed,PlaneRigidMotion.polyInt_mapSimplePolygon,PlaneRigidMotion.polyInt_mapSimplePolygon]
  exact pack i j.val (by intro hij; exact hi (hij.symm ▸ j.property))

end Hull
#print axioms Hull.frame_pocket
