import Rigidity

open ConnLean Schoenflies Set MeasureTheory
noncomputable section
namespace Hull

variable {V : Set Plane} {a b v : Plane} {l : Plane →L[ℝ] ℝ}

lemma proj_length (l : Plane →L[ℝ] ℝ) (a b : Plane) :
    volume (l '' segment ℝ a b) ≤ ENNReal.ofReal |l a - l b| := by
  have inc : l '' segment ℝ a b ⊆ Icc (min (l a) (l b)) (max (l a) (l b)) := by
    rintro _ ⟨_,⟨s,t,hs,ht,hst,rfl⟩,rfl⟩
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    rcases le_total (l a) (l b) with h|h
    · rw [min_eq_left h,max_eq_right h]
      constructor <;> nlinarith [congrArg (· * l a) hst,congrArg (· * l b) hst]
    · rw [min_eq_right h,max_eq_left h]
      constructor <;> nlinarith [congrArg (· * l a) hst,congrArg (· * l b) hst]
  refine (measure_mono inc).trans ?_
  rw [Real.volume_Icc]
  apply ENNReal.ofReal_le_ofReal
  rcases le_total (l a) (l b) with h|h
  · rw [min_eq_left h,max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]; linarith
  · rw [min_eq_right h,max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]

variable [Fintype (Faces V)] {p q : Faces V → Plane} {f : Faces V → Plane →L[ℝ] ℝ}
  {r : Faces V → ℝ}

lemma side_cover (hv : V.Finite) (hn : (interior (convexHull ℝ V)).Nonempty)
    (ends : ∀ i : Faces V, i.val = segment ℝ (p i) (q i))
    (strict : ∀ i, ∀ x ∈ interior (convexHull ℝ V), ∀ y ∈ i.val, f i x < f i y)
    (ha : a ∈ convexHull ℝ V) (hb : b ∈ convexHull ℝ V)
    (ne : v ≠ 0) (ker : l v = 0) :
    Icc (l b) (l a) ⊆ ⋃ i, if 0 < f i v then l '' i.val else ∅ := by
  let U (i : Faces V) := if 0 < f i v then l '' i.val else ∅
  have closed : IsClosed (⋃ i, U i) := by
    apply isClosed_iUnion_of_finite
    intro i
    unfold U
    split
    · rw [ends]; exact ((isCompact_segment _ _).image l.continuous).isClosed
    · exact isClosed_empty
  have inside : interior (convexHull ℝ V) ⊆ l ⁻¹' ⋃ i, U i := by
    intro x hx
    obtain ⟨s,hs,hy⟩ := ray_frontier (Finite.isCompact_convexHull (𝕜 := ℝ) hv) (interior_subset hx) ne
    rw [face_union hv hn] at hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    have eq := strict i x hx _ hi
    rw [map_add,map_smul,smul_eq_mul] at eq
    have pos : 0 < f i v := by
      by_contra! h
      linarith [mul_nonpos_of_nonneg_of_nonpos hs h]
    apply mem_iUnion.mpr
    refine ⟨i,?_⟩
    unfold U
    rw [if_pos pos]
    exact ⟨_,hi,by simp [ker]⟩
  have h := closure_minimal inside (closed.preimage l.continuous)
  have cv := convex_convexHull ℝ V
  rw [cv.closure_interior_eq_closure_of_nonempty_interior hn] at h
  have sub : Icc (l b) (l a) ⊆ ⋃ i, U i := by
    intro y hy
    obtain ⟨x,hx,e⟩ := cv.isPreconnected.intermediate_value hb ha l.continuous.continuousOn hy
    exact e ▸ (show l x ∈ ⋃ i, U i from h (subset_closure hx))
  exact sub

lemma side_width (hv : V.Finite) (hn : (interior (convexHull ℝ V)).Nonempty)
    (ends : ∀ i : Faces V, i.val = segment ℝ (p i) (q i))
    (bound : ∀ i, ∀ x ∈ interior (convexHull ℝ V), f i x < r i)
    (edge : ∀ i : Faces V, ∀ x ∈ i.val, f i x = r i)
    (ha : a ∈ convexHull ℝ V) (hb : b ∈ convexHull ℝ V)
    (ne : v ≠ 0) (ker : l v = 0) :
    l a - l b ≤ ∑ i : Faces V, if 0 < f i v then |l (p i) - l (q i)| else 0 := by
  classical
  let U (i : Faces V) := if 0 < f i v then l '' i.val else ∅
  have sub := side_cover (f:=f) hv hn ends
    (fun i x hx y hy => (bound i x hx).trans_eq (edge i y hy).symm) ha hb ne ker
  change Icc (l b) (l a) ⊆ ⋃ i, U i at sub
  have m := (measure_mono (μ := volume) sub).trans (measure_iUnion_le _)
  rw [Real.volume_Icc,tsum_fintype] at m
  have pos (i : Faces V) : 0 ≤ if 0 < f i v then |l (p i)-l (q i)| else 0 := by
    split <;> positivity
  apply (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg (fun i _ => pos i))).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => pos i)]
  refine m.trans (Finset.sum_le_sum fun i _ => ?_)
  unfold U
  split
  · rw [ends]; exact proj_length _ _ _
  · simp

lemma width_lower (hv : V.Finite) (hn : (interior (convexHull ℝ V)).Nonempty)
    (ends : ∀ i : Faces V, i.val = segment ℝ (p i) (q i))
    (ha : a ∈ convexHull ℝ V) (hb : b ∈ convexHull ℝ V)
    (ne : v ≠ 0) (ker : l v = 0) :
    2 * (l a - l b) ≤ ∑ i : Faces V, |l (p i) - l (q i)| := by
  classical
  choose f r _ hi e _ using fun i : Faces V => i.property
  have edge (i : Faces V) : ∀ x ∈ i.val, f i x = r i := fun _ h => ((e i).subset h).2
  have h := side_width hv hn ends hi edge ha hb ne ker
  have k := side_width hv hn ends hi edge ha hb (neg_ne_zero.mpr ne)
    (show l (-v) = 0 by simp [ker])
  rw [two_mul]
  refine (add_le_add h k).trans ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [map_neg]
  split <;> split <;> linarith [abs_nonneg (l (p i)-l (q i))]

lemma perimeter_faces (hv : V.Finite) (hn : (interior (convexHull ℝ V)).Nonempty)
    (ends : ∀ i : Faces V, i.val = segment ℝ (p i) (q i))
    (sub : ∀ i j : Faces V, i ≠ j → i.val ∩ j.val ⊆ V) :
    Cost.perimeter.measure (convexHull ℝ V) = ENNReal.ofReal (∑ i, ‖p i-q i‖) := by
  have dis : Pairwise (Function.onFun (AEDisjoint μH[1]) (fun e : Faces V => e.val)) :=
    fun i j h => Cost.disjoint .perimeter _ hv hn.choose_spec i j (sub i j h)
  have ms (i : Faces V) : MeasurableSet i.val := by
    rw [ends i]; exact (isCompact_segment _ _).measurableSet
  simp only [Cost.measure]
  rw [face_union hv hn,measure_iUnion₀ dis (fun i => (ms i).nullMeasurableSet),
    tsum_fintype,ENNReal.ofReal_sum_of_nonneg (fun i _ => norm_nonneg _)]
  exact Finset.sum_congr rfl fun i _ => by
    rw [ends i,hausdorffMeasure_segment,edist_dist,dist_eq_norm]

omit [Fintype (Faces V)] in
/-- The same list of vectors works simultaneously for every projection. -/
theorem perimeter_vectors (hv : V.Finite) (hn : (interior (convexHull ℝ V)).Nonempty) :
    ∃ (_ : Fintype (Faces V)) (w : Faces V → Plane),
      Cost.perimeter.measure (convexHull ℝ V) = ENNReal.ofReal (∑ i, ‖w i‖) ∧
      ∀ (l : Plane →L[ℝ] ℝ) (v : Plane), v ≠ 0 → l v = 0 →
      ∀ a ∈ convexHull ℝ V, ∀ b ∈ convexHull ℝ V,
        2 * (l a - l b) ≤ ∑ i, |l (w i)| := by
  classical
  obtain ⟨inst,p,q,_,ends,sub⟩ := enumerate_faces hv hn
  refine ⟨inst,fun i => p i-q i,?_,?_⟩
  · exact perimeter_faces hv hn (fun i => (ends i).2.2) sub
  · intro l v h k a ha b hb
    simp only [map_sub]
    exact width_lower hv hn (fun i => (ends i).2.2) ha hb h k

end Hull
#print axioms Hull.perimeter_vectors
