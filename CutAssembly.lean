import CutPockets

open ConnLean Schoenflies Schoenflies.Plane Set MeasureTheory
noncomputable section
namespace Hull.Cuts

lemma T_tri : T = tri (Plane.mk 3 0) (Plane.mk 0 4) := by
  ext x
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨x 0/3,x 1/4,by positivity,by positivity,by linarith,
      by ext i; fin_cases i <;> simp⟩
  · rintro ⟨s,t,hs,ht,hst,rfl⟩
    simp [T]; exact ⟨by linarith,by linarith,by linarith⟩

lemma volume_T : volume T = ENNReal.ofReal 6 := by
  rw [T_tri,tri_volume]; norm_num [det]

lemma T_interior : (interior T).Nonempty := by
  let S := {x : Plane | 0 < x 0 ∧ 0 < x 1 ∧ 4*x 0+3*x 1 < 12}
  have k (i : Fin 2) : Continuous (fun z : Plane => z i) := by fun_prop
  have ho : IsOpen S := (isOpen_lt continuous_const (k 0)).inter
    ((isOpen_lt continuous_const (k 1)).inter
      (isOpen_lt (((k 0).const_mul 4).add ((k 1).const_mul 3)) continuous_const))
  have inc : S ⊆ T := fun _ h => ⟨h.1.le,h.2.1.le,h.2.2.le⟩
  exact ⟨Plane.mk 1 1,interior_maximal inc ho (by norm_num [S])⟩

lemma closed_frame {H : Set Plane} (hc : Convex ℝ H) (hv : volume H ≤ ENNReal.ofReal 6)
    {e : ℝ} (he : e ≤ 1) (hp : P e ⊆ H) (hq : Q e ⊆ H) : H = T := by
  have ho := hp (show 0 ∈ P e by norm_num [P,T]; linarith)
  have ha := hp (show Plane.mk 3 0 ∈ P e by norm_num [P,T]; linarith)
  have hb := hq (show Plane.mk 0 4 ∈ Q e by norm_num [Q,T]; linarith)
  have sub := contains_fan hc ho ha hb
  simp only [fan_segment,sub_zero,add_zero,image_id',← T_tri] at sub
  rw [← volume_T] at hv
  exact (area_rigid (by rw [T_tri]; apply compact_tri) hc T_interior sub hv).symm

lemma into_pocket {H F G : Set Plane} (W : SimplePolygon)
    (hw : W.polyRegion ⊆ H) (hd : Disjoint W.polyInt (F ∪ G)) :
    W.polyRegion ⊆ closure (H \ (F ∪ G)) :=
  closure_mono (show W.polyInt ⊆ H \ (F ∪ G) from fun _ h =>
    ⟨hw (W.polyInt_subset_polyRegion h),disjoint_left.mp hd h⟩)

theorem free_assembly {H : Set Plane} (hc : Convex ℝ H) (hv : volume H ≤ ENNReal.ofReal 6)
    {e : ℝ} (he : 0 < e) (hu : e ≤ 1/2) {g : PlaneRigidMotion} (h : Near g)
    (hp : P e ⊆ H) (hq : g.apply '' Q e ⊆ H)
    (hd : Disjoint (P e) (g.apply '' interior (Q e))) :
    H = T ∧ ∀ W : SimplePolygon, W.polyRegion ⊆ H →
      Disjoint W.polyInt (P e ∪ g.apply '' Q e) → W.polyRegion ⊆ corner e := by
  have eq := free_local hu h hd ((measure_mono (convexHull_min (union_subset hp hq) hc)).trans hv)
  have idg : g.apply = id := funext eq
  rw [idg,image_id] at hq ⊢
  have ht := closed_frame hc hv (by linarith : e ≤ 1) hp hq
  refine ⟨ht,fun W hw dis => ?_⟩
  rw [← corner_eq he (by linarith)]
  exact into_pocket W (hw.trans ht.subset) dis

theorem fixed_assembly {e : ℝ} (he : 0 < e) (hu : e ≤ 1/4) {f g : PlaneRigidMotion}
    (hf : Small f (max (err f) (err g))) (hg : Small g (max (err f) (err g)))
    (hd : Disjoint (f.apply '' Ps e) (g.apply '' interior (Qs e)))
    (hp : f.apply '' Ps e ⊆ T) (hq : g.apply '' Qs e ⊆ T)
    (W : SimplePolygon) (hw : W.polyRegion ⊆ T)
    (dis : Disjoint W.polyInt (f.apply '' Ps e ∪ g.apply '' Qs e)) :
    W.polyRegion ⊆ square e := by
  obtain ⟨a,b⟩ := fixed_local hu hf hg hd hp hq
  rw [show f.apply = id from funext a,show g.apply = id from funext b,image_id,image_id] at dis
  rw [← square_eq he (by linarith)]
  exact into_pocket W hw dis

end Hull.Cuts
#print axioms Hull.Cuts.free_assembly
#print axioms Hull.Cuts.fixed_assembly
