import ProjectedBudget
open ConnLean Schoenflies Set MeasureTheory
noncomputable section
namespace Hull

lemma projection_length (l : Plane →L[ℝ] ℝ) (a b : Plane) :
    volume (l '' segment ℝ a b) = ENNReal.ofReal |l a - l b| := by
  have h : l '' segment ℝ a b = segment ℝ (l a) (l b) :=
    image_segment ℝ l.toLinearMap.toAffineMap a b
  rw [h,segment_eq_uIcc,uIcc,Real.volume_Icc]
  rcases le_total (l a) (l b) with u|u
  · rw [min_eq_left u,max_eq_right u,abs_of_nonpos (sub_nonpos.mpr u),neg_sub]
  rw [min_eq_right u,max_eq_left u,abs_of_nonneg (sub_nonneg.mpr u)]

namespace Side
variable {V : Set Plane} {p q : Faces V → Plane} {f : Faces V → Plane →L[ℝ] ℝ}
  {v : Plane} {l : Plane →L[ℝ] ℝ}

def Maximal (V : Set Plane) (f : Faces V → Plane →L[ℝ] ℝ) :=
  ∀ i : Faces V, ∀ x ∈ i.val, x ∈ convexHull ℝ V ∧
    (∀ y ∈ convexHull ℝ V, f i y ≤ f i x) ∧ (∀ y ∈ interior (convexHull ℝ V), f i y < f i x)

def Kernel (l : Plane →L[ℝ] ℝ) (v : Plane) := ∀ x, l x = 0 → ∃ t : ℝ, x = t • v

lemma same (h : Maximal V f) (ker : Kernel l v) {i j : Faces V}
    (hi : 0 < f i v) (hj : 0 < f j v) {x y : Plane}
    (hx : x ∈ i.val) (hy : y ∈ j.val) (e : l x = l y) : x = y := by
  obtain ⟨t,ht⟩ := ker (x-y) (by rw [map_sub,e,sub_self])
  have a := congrArg (f i) ht
  have b := congrArg (f j) ht
  rw [map_sub,map_smul,smul_eq_mul] at a b
  have u := (h i x hx).2.1 y (h j y hy).1
  have w := (h j y hy).2.1 x (h i x hx).1
  have z : t = 0 := le_antisymm (nonpos_of_mul_nonpos_left (by linarith : t*f j v ≤ 0) hj)
    (nonneg_of_mul_nonneg_left (by linarith : 0 ≤ t*f i v) hi)
  exact sub_eq_zero.mp (ht.trans (by rw [z,zero_smul]))

lemma flat (hn : (interior (convexHull ℝ V)).Nonempty) (h : Maximal V f)
    (ker : Kernel l v) {i : Faces V} (hi : f i v = 0) {a b : Plane}
    (ha : a ∈ i.val) (hb : b ∈ i.val) : l a = l b := by
  by_contra e
  obtain ⟨x,hx⟩ := hn
  let t := l (x-a) / l (a-b)
  have nz : l (a-b) ≠ 0 := by rw [map_sub]; exact sub_ne_zero.mpr e
  obtain ⟨u,hu⟩ := ker (x-a-t • (a-b)) (by
    rw [map_sub,map_smul,smul_eq_mul,show t * l (a-b) = _ from div_mul_cancel₀ _ nz,sub_self])
  have eq := congrArg (f i) hu
  have ab := le_antisymm ((h i b hb).2.1 _ (h i a ha).1) ((h i a ha).2.1 _ (h i b hb).1)
  rw [map_sub,map_sub,map_smul,map_sub,ab,sub_self,smul_zero,sub_zero,map_smul,hi,smul_zero] at eq
  exact ((h i a ha).2.2 x hx).ne ((sub_eq_zero.mp eq).trans ab.symm)

variable [Fintype (Faces V)]

lemma upper (hv : V.Finite) (ends : ∀ i : Faces V, i.val = segment ℝ (p i) (q i))
    (sub : ∀ i j : Faces V, i ≠ j → i.val ∩ j.val ⊆ V)
    (h : Maximal V f) (ker : Kernel l v) {a b : ℝ} (ab : a ≤ b)
    (bd : ∀ x ∈ convexHull ℝ V, l x ∈ Icc a b) :
    (∑ i, if 0 < f i v then |l (p i) - l (q i)| else 0) ≤ b-a := by
  classical
  let U (i : Faces V) := if 0 < f i v then l '' i.val else ∅
  have dis : Pairwise (Function.onFun (AEDisjoint volume) U) := by
    intro i j ne
    refine measure_mono_null ?_ ((hv.image l).measure_zero volume)
    intro z hz
    change z ∈ U i ∩ U j at hz
    have ⟨xi,xj⟩ := hz
    unfold U at xi xj
    split at xi
    · next hi =>
        split at xj
        · next hj =>
            obtain ⟨x,hx,rfl⟩ := xi
            obtain ⟨y,hy,e⟩ := xj
            obtain rfl := same h ker hj hi hy hx e
            exact mem_image_of_mem _ (sub i j ne ⟨hx,hy⟩)
        exact xj.elim
    exact xi.elim
  have ms (i : Faces V) : MeasurableSet (U i) := by
    unfold U
    split
    · rw [ends]; exact ((isCompact_segment _ _).image l.continuous).measurableSet
    exact MeasurableSet.empty
  have inc : (⋃ i, U i) ⊆ Icc a b := by
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    unfold U at hi
    split at hi
    · obtain ⟨x,hx,rfl⟩ := hi
      exact bd x (h i x hx).1
    exact hi.elim
  have val (i : Faces V) : volume (U i) =
      ENNReal.ofReal (if 0 < f i v then |l (p i)-l (q i)| else 0) := by
    unfold U; split
    · rw [ends,projection_length]
    simp
  have m := measure_mono (μ:=volume) inc
  rw [measure_iUnion₀ dis (fun i => (ms i).nullMeasurableSet),tsum_fintype,Real.volume_Icc] at m
  simp_rw [val] at m
  rw [← ENNReal.ofReal_sum_of_nonneg (by intros; split <;> positivity)] at m
  exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr ab)).mp m

end Side
end Hull
#print axioms Hull.Side.upper
