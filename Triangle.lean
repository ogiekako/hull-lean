import Faces
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open ConnLean Schoenflies Schoenflies.Plane Set MeasureTheory
noncomputable section
namespace Hull

def tri (a b : Plane) := {z | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s+t ≤ 1 ∧ s • a + t • b = z}

def box (a b : Plane) := parallelepiped ![a,b]

lemma box_iff (a b z : Plane) :
    z ∈ box a b ↔ ∃ s ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (0:ℝ) 1, s • a + t • b = z := by
  simp only [box, parallelepiped, mem_image, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply]
  constructor
  · rintro ⟨v,⟨h,g⟩,eq⟩
    exact ⟨v 0,⟨h 0,g 0⟩,v 1,⟨h 1,g 1⟩,eq⟩
  · rintro ⟨s,⟨hs,hs'⟩,t,⟨ht,ht'⟩,eq⟩
    refine ⟨![s,t],⟨?_,?_⟩,eq⟩ <;> intro i <;> fin_cases i <;> simp [hs,ht,hs',ht']

lemma box_volume (a b : Plane) : volume (box a b) = ENNReal.ofReal |det a b| := by
  rw [box, ← (EuclideanSpace.basisFun (Fin 2) ℝ).addHaar_eq_volume,
    Measure.addHaar_parallelepiped, Module.Basis.det_apply, Matrix.det_fin_two]
  simp [Module.Basis.toMatrix_apply,det,mul_comm]

lemma seg_zero (a b : Plane) : volume (segment ℝ a b) = 0 := by
  have h : segment ℝ a b ⊆ (fun x => x + a) '' box (b-a) 0 := by
    rw [segment_eq_image' ℝ]
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨t • (b-a), (box_iff _ _ _).mpr ⟨t,ht,0,⟨le_rfl,zero_le_one⟩,by simp⟩, add_comm _ _⟩
  refine measure_mono_null h ?_
  rw [image_add_right, measure_preimage_add_right, box_volume]
  simp [det]

lemma compact_tri (a b : Plane) : IsCompact (tri a b) := by
  let S := (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) ∩ {p : ℝ × ℝ | p.1 + p.2 ≤ 1}
  have h : IsCompact S := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le (by fun_prop) continuous_const)
  have eq : tri a b = (fun p : ℝ × ℝ => p.1 • a + p.2 • b) '' S := by
    ext x
    constructor
    · rintro ⟨s,t,hs,ht,hst,rfl⟩
      exact ⟨(s,t),⟨⟨⟨hs,by change s ≤ 1; linarith⟩, ⟨ht,by change t ≤ 1; linarith⟩⟩,hst⟩,rfl⟩
    · rintro ⟨⟨s,t⟩,⟨⟨hs,ht⟩,hst⟩,rfl⟩
      exact ⟨s,t,hs.1,ht.1,hst,rfl⟩
  rw [eq]
  exact h.image (by fun_prop)

lemma box_split (a b : Plane) :
    box a b = tri a b ∪ (fun x => a+b-x) '' tri a b := by
  ext z
  rw [box_iff]
  constructor
  · rintro ⟨s,⟨hs,hs'⟩,t,⟨ht,ht'⟩,rfl⟩
    rcases le_total (s+t) 1 with h|h
    · exact Or.inl ⟨s,t,hs,ht,h,rfl⟩
    · exact Or.inr ⟨_,⟨1-s,1-t,by linarith,by linarith,by linarith,rfl⟩,
        by simp only [sub_smul,one_smul]; abel⟩
  · rintro (⟨s,t,hs,ht,h,rfl⟩|⟨_,⟨s,t,hs,ht,h,rfl⟩,rfl⟩)
    · exact ⟨s,⟨hs,by linarith⟩,t,⟨ht,by linarith⟩,rfl⟩
    · exact ⟨1-s,⟨by linarith,by linarith⟩,1-t,⟨by linarith,by linarith⟩,
        by simp only [sub_smul,one_smul]; abel⟩

theorem tri_volume (a b : Plane) : volume (tri a b) = ENNReal.ofReal (|det a b| / 2) := by
  by_cases h : det a b = 0
  · rw [h]
    simp only [abs_zero,zero_div, ENNReal.ofReal_zero]
    apply measure_mono_null (t := box a b)
    · rw [box_split]; exact subset_union_left
    · simp [box_volume,h]
  let g := fun x : Plane => a+b-x
  have hg : volume (g '' tri a b) = volume (tri a b) := by
    have mp : MeasurePreserving g volume volume := by
      simpa [g, Function.comp_def, sub_eq_add_neg, add_comm] using
        (measurePreserving_add_right volume (a+b)).comp (LinearIsometryEquiv.neg ℝ (E := Plane)).measurePreserving
    have eq : g '' tri a b = g ⁻¹' tri a b := by
      ext z; constructor
      · rintro ⟨x,hx,rfl⟩; simpa [g] using hx
      · exact fun hz => ⟨g z,hz,by simp [g]⟩
    rw [eq, mp.measure_preimage (compact_tri a b).measurableSet.nullMeasurableSet]
  have hd : AEDisjoint volume (tri a b) (g '' tri a b) := by
    refine measure_mono_null ?_ (seg_zero a b)
    rintro x ⟨⟨s,t,hs,ht,hst,rfl⟩,y,⟨u,v,hu,hv,huv,rfl⟩,he⟩
    change a+b-(u • a+v • b) = _ at he
    have hc := congrArg (fun x => det (b-a) x) he
    simp only [det, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hc
    have zero : (2-s-t-u-v)*det a b = 0 := by
      unfold det; linear_combination -hc
    have := (mul_eq_zero.mp zero).resolve_right h
    exact ⟨s,t,hs,ht,by linarith,rfl⟩
  have hm : MeasurableSet (g '' tri a b) :=
    ((compact_tri a b).image (by unfold g; fun_prop)).measurableSet
  have hh := box_volume a b
  rw [box_split, measure_union₀ hm.nullMeasurableSet hd, hg] at hh
  apply (ENNReal.mul_right_inj (by norm_num : (2:ENNReal) ≠ 0) (by simp)).mp
  rw [two_mul,two_mul,hh,← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end Hull
#print axioms Hull.tri_volume
