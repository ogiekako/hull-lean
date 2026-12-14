import Fan

open ConnLean Schoenflies Set MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Hull

variable {v a b : Plane}
def height (v x : Plane) := ⟪v,x⟫
def proj (v x : Plane) := x - height v x • v

lemma height_cont (v : Plane) : Continuous (height v) := by unfold height; fun_prop

lemma height_step (hv : ‖v‖ = 1) (a : Plane) (t : ℝ) :
    height v (a + t • v) = height v a + t := by
  simp [height,inner_add_right,real_inner_smul_right,hv]

lemma proj_sq (hv : ‖v‖ = 1) (a b : Plane) :
    dist (proj v a) (proj v b) ^ 2 = dist a b ^ 2 - (height v a - height v b)^2 := by
  rw [dist_eq_norm,dist_eq_norm,proj,proj,sub_sub_sub_comm,← sub_smul,
    norm_sub_sq_real,real_inner_smul_right,real_inner_comm v,inner_sub_right,norm_smul,hv,
    Real.norm_eq_abs,mul_one,sq_abs]
  unfold height
  ring

lemma proj_lip (hv : ‖v‖ = 1) : LipschitzWith 1 (proj v) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  simp only [NNReal.coe_one,one_mul]
  nlinarith [proj_sq hv x y, sq_nonneg (height v x - height v y),dist_nonneg (x := x) (y := y)]

lemma proj_short (hv : ‖v‖ = 1) (h : height v a ≠ height v b) :
    μH[1] (proj v '' segment ℝ a b) < μH[1] (segment ℝ a b) := by
  let f : Plane →ₗ[ℝ] Plane :=
    { toFun := proj v
      map_add' := by intros; simp only [proj,height,inner_add_right,add_smul]; abel
      map_smul' := by intros; simp [proj,height,real_inner_smul_right,smul_sub,mul_smul] }
  have eq : proj v '' segment ℝ a b = segment ℝ (proj v a) (proj v b) := by
    rw [← convexHull_pair, ← convexHull_pair]
    change f '' _ = _
    rw [LinearMap.image_convexHull,image_pair]
    rfl
  rw [eq,hausdorffMeasure_segment,hausdorffMeasure_segment,edist_dist,edist_dist]
  apply ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg |>.mpr
  nlinarith [proj_sq hv a b,sq_pos_of_ne_zero (sub_ne_zero.mpr h),
    dist_nonneg (x := proj v a) (y := proj v b),dist_nonneg (x := a) (y := b)]

variable {H : Set Plane}

lemma strict_image {S : Set Plane} (hv : ‖v‖ = 1) (h : height v a ≠ height v b)
    (inc : segment ℝ a b ⊆ S) (fin : μH[1] S ≠ ⊤) :
    μH[1] (proj v '' S) < μH[1] S := by
  let T := segment ℝ a b
  have hp : μH[1] (proj v '' (S \ T)) ≤ μH[1] (S \ T) := by
    simpa using (proj_lip hv).hausdorffMeasure_image_le (by norm_num : (0:ℝ) ≤ 1) (S \ T)
  have he : S = (S \ T) ∪ T := (sdiff_union_of_subset inc).symm
  have hf : μH[1] (S \ T) ≠ ⊤ := ne_top_of_le_ne_top fin (measure_mono sdiff_subset)
  conv_lhs => rw [he,image_union]
  conv_rhs => rw [he,measure_union disjoint_sdiff_left (isCompact_segment a b).measurableSet]
  exact (measure_union_le _ _).trans_lt ((add_le_add hp (le_refl _)).trans_lt
    (ENNReal.add_lt_add_left hf (proj_short hv h)))

lemma cut_shorter (hk : IsCompact H) (hf : μH[1] (frontier H) ≠ ⊤) (hv : ‖v‖ = 1)
    (r : ℝ) (h : height v a ≠ height v b)
    (inc : segment ℝ a b ⊆ frontier H ∩ {x | r < height v x}) :
    μH[1] (frontier (H ∩ {x | height v x ≤ r})) < μH[1] (frontier H) := by
  let A := frontier H ∩ {x | height v x ≤ r}
  let B := frontier H ∩ {x | r < height v x}
  let g : Plane → Plane := fun x => x + r • v
  have hg : Isometry g := isometry_add_right _
  have hcl := isClosed_le (height_cont v) (continuous_const (y := r))
  have cover : frontier (H ∩ {x | height v x ≤ r}) ⊆ A ∪ g '' (proj v '' B) := by
    intro x hx
    have hx' := (hk.isClosed.inter hcl).closure_eq.subset hx.1
    by_cases hxf : x ∈ frontier H
    · exact Or.inl ⟨hxf,hx'.2⟩
    have hi : x ∈ interior H := by
      by_contra h0
      exact hxf ⟨subset_closure hx'.1,h0⟩
    have eq : height v x = r := by
      apply le_antisymm hx'.2
      by_contra! lt
      apply hx.2
      rw [interior_inter]
      exact ⟨hi,interior_maximal (fun _ ht => le_of_lt ht)
        (isOpen_lt (height_cont v) continuous_const) lt⟩
    obtain ⟨s,hs,hy⟩ := ray_frontier hk hx'.1 (show v ≠ 0 by intro h; simp [h] at hv)
    have sp : 0 < s := hs.lt_of_ne (by rintro he; rw [← he,zero_smul,add_zero] at hy; contradiction)
    right
    refine ⟨_,⟨_,⟨hy,show r < height v (x+s • v) by rw [height_step hv,eq];linarith⟩,rfl⟩,?_⟩
    simp only [g,proj,height_step hv,eq,add_smul]
    abel
  have hA : μH[1] A ≠ ⊤ := ne_top_of_le_ne_top hf (measure_mono inter_subset_left)
  have hB : μH[1] B ≠ ⊤ := ne_top_of_le_ne_top hf (measure_mono inter_subset_left)
  have eq : μH[1] (frontier H) = μH[1] A + μH[1] B := by
    have he : frontier H = A ∪ B := by
      ext x; simp only [A,B,mem_inter_iff,mem_setOf_eq,mem_union]
      grind
    rw [he,measure_union]
    · exact disjoint_left.mpr fun x hx hy => not_lt_of_ge (show height v x ≤ r from hx.2) hy.2
    · exact isClosed_frontier.measurableSet.inter
        (isOpen_lt continuous_const (height_cont v)).measurableSet
  rw [eq]
  refine (measure_mono cover).trans_lt ((measure_union_le _ _).trans_lt ?_)
  rw [hg.hausdorffMeasure_image (Or.inl (by norm_num))]
  exact ENNReal.add_lt_add_left hA (strict_image hv h inc hB)

lemma separating_direction {K : Set Plane} (hk : IsCompact K) (hc : Convex ℝ K)
    (hn : K.Nonempty) {x : Plane} (hx : x ∉ K) :
    ∃ v : Plane, ‖v‖ = 1 ∧ ∃ p ∈ K, K ⊆ {y | height v y ≤ height v p} ∧
      height v p < height v x := by
  obtain ⟨p,hp,hmin⟩ := exists_norm_eq_iInf_of_complete_convex hn hk.isComplete hc x
  have ht := (norm_eq_iInf_iff_real_inner_le_zero hc hp).mp hmin
  have hpos : 0 < ‖x-p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by rintro rfl; contradiction))
  refine ⟨‖x-p‖⁻¹ • (x-p),by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
    inv_mul_cancel₀ hpos.ne'],p,hp,?_,?_⟩
  · intro z hz
    change height _ z ≤ _
    unfold height
    rw [← sub_nonpos,← inner_sub_right,real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (ht z hz)
  · unfold height
    rw [← sub_pos,← inner_sub_right,real_inner_smul_left,real_inner_self_eq_norm_sq]
    positivity

lemma crossing_edge {V : Set Plane} (hv : V.Finite)
    (hn : (interior (convexHull ℝ V)).Nonempty) {x p : Plane} (hx : x ∈ convexHull ℝ V)
    (hp : p ∈ convexHull ℝ V) (hu : ‖v‖ = 1) (h : height v p < height v x) :
    ∃ a b, height v a ≠ height v b ∧ segment ℝ a b ⊆
      frontier (convexHull ℝ V) ∩ {z | height v p < height v z} := by
  obtain ⟨s,hs,avoid⟩ := (Ioo_infinite h).exists_notMem_finite (hv.image (height v))
  obtain ⟨w,hw,hw'⟩ := (convex_convexHull ℝ V).isPreconnected.intermediate_value hp hx
    (height_cont v).continuousOn (Ioo_subset_Icc_self hs)
  have hnz : v.perp ≠ 0 := by intro hh; have := Plane.norm_perp v; simp [hh,hu] at this
  obtain ⟨t,_,ht⟩ := ray_frontier (Finite.isCompact_convexHull (𝕜 := ℝ) hv) hw hnz
  let z := w + t • v.perp
  have hz : height v z = s := by
    simp [z,height,inner_add_right,real_inner_smul_right]
    exact hw'
  rw [face_union hv hn] at ht
  obtain ⟨e,he⟩ := mem_iUnion.mp ht
  obtain ⟨a,ha,b,hb,eq⟩ := e.property.endpoints hv hn
  have hi : z ∈ segment ℝ a b := eq.subset he
  have top : ∃ y ∈ e.val, s < height v y := by
    by_contra! bad
    have hlt {y} (hy : y ∈ V) (hy' : y ∈ e.val) : height v y < s :=
      (bad y hy').lt_of_ne (fun h => avoid ⟨y,hy,h⟩)
    have h₁ := hlt ha (eq.symm.subset (left_mem_segment _ _ _))
    have h₂ := hlt hb (eq.symm.subset (right_mem_segment _ _ _))
    have sub : Convex ℝ {y | height v y < s} := convex_halfSpace_lt
      (show IsLinearMap ℝ (height v) from
        ⟨fun _ _ => inner_add_right _ _ _,fun r y => real_inner_smul_right _ _ _⟩) s
    exact hz.not_lt (sub.segment_subset h₁ h₂ hi)
  obtain ⟨y,hy,hys⟩ := top
  refine ⟨z,y,by rw [hz];exact hys.ne,subset_inter ?_ ?_⟩
  · rw [face_union hv hn]
    have hce : Convex ℝ e.val := by rw [eq]; exact convex_segment _ _
    exact (hce.segment_subset he hy).trans (subset_iUnion (fun j : Faces V => j.val) e)
  · have sub : Convex ℝ {y | height v p < height v y} := convex_halfSpace_gt
      (show IsLinearMap ℝ (height v) from
        ⟨fun _ _ => inner_add_right _ _ _,fun r y => real_inner_smul_right _ _ _⟩) _
    exact sub.segment_subset (hs.1.trans_eq hz.symm) (hs.1.trans hys)

end Hull
