import Faces
import Mathlib.Analysis.Normed.Operator.Banach

open ConnLean Schoenflies Schoenflies.Plane Set MeasureTheory
noncomputable section
namespace Hull
variable {V : Set Plane} {a b : Plane}

def normalForm (u : Plane) : Plane →L[ℝ] ℝ :=
  { toFun := det u
    map_add' := det_add_right u
    map_smul' := fun r x => det_smul_right r u x
    cont := by unfold det; fun_prop }

def Supports (V : Set Plane) (a b : Plane) :=
  ∀ z ∈ V, det (b-a) (z-a) ≤ 0

lemma support_face (ha : a ∈ V) (hb : b ∈ V) (hne : a ≠ b) (hs : Supports V a b) :
    ∃ E : Faces V, a ∈ E.val ∧ b ∈ E.val := by
  let u := b - a
  let f := normalForm u
  have hu : u ≠ 0 := sub_ne_zero.mpr hne.symm
  have surj : Function.Surjective f := by
    intro t
    refine ⟨(t / ‖u‖ ^ 2) • perp u, ?_⟩
    change det u _ = _
    rw [det_smul_right, det_perp_self, div_mul_cancel₀ _ (by positivity)]
  have hl (z) (hz : z ∈ V) : f z ≤ f a := by
    apply sub_nonpos.mp
    rw [← map_sub]
    exact hs z hz
  have sub : convexHull ℝ V ⊆ f ⁻¹' Iic (f a) :=
    convexHull_min hl (convex_halfSpace_le f.isLinear _)
  have hint := interior_mono sub
  rw [f.interior_preimage surj, interior_Iic] at hint
  have eq : f b = f a := sub_eq_zero.mp (by rw [← map_sub]; exact det_self u)
  exact ⟨⟨_,f,f a,hl,fun _ h => hint h,rfl,a,subset_convexHull ℝ _ ha,rfl⟩,
    ⟨subset_convexHull ℝ _ ha,rfl⟩, ⟨subset_convexHull ℝ _ hb,eq⟩⟩

lemma face_support (hn : (interior (convexHull ℝ V)).Nonempty)
    (h : Face V (segment ℝ a b)) (ha : a ≠ b) :
    Supports V a b ∨ Supports V b a := by
  obtain ⟨f,r,hf,hi,eq,_⟩ := h
  have ha' : f a = r := (eq.subset (left_mem_segment ℝ a b)).2
  have hb' : f b = r := (eq.subset (right_mem_segment ℝ a b)).2
  let u := b-a
  have hu : u ≠ 0 := sub_ne_zero.mpr ha.symm
  have hz : f u = 0 := by simp [u,ha',hb']
  have prop (x : Plane) : f (perp u) * det u x = ‖u‖ ^ 2 * f x := by
    obtain ⟨t,ht⟩ := exists_smul_eq_of_det_eq_zero (v := ‖u‖^2 • x - det u x • perp u) hu
      (by change normalForm u _ = 0
          rw [map_sub, map_smul, map_smul,smul_eq_mul,smul_eq_mul]
          change ‖u‖^2 * det u x - det u x * det u (perp u) = 0
          rw [det_perp_self]; ring)
    have hh := congrArg f ht
    rw [map_sub,map_smul,map_smul,map_smul,hz,smul_zero,smul_eq_mul,smul_eq_mul] at hh
    linarith
  have nz : f (perp u) ≠ 0 := by
    intro he
    obtain ⟨x,hx⟩ := hn
    have bad := prop (x-a)
    rw [he,zero_mul,map_sub,ha'] at bad
    exact (mul_ne_zero (by positivity) (sub_ne_zero.mpr (hi x hx).ne)) bad.symm
  rcases lt_or_gt_of_ne nz with neg | pos
  · right
    intro z hz'
    rw [← neg_sub b a]
    have hp := prop (z-b)
    rw [map_sub,hb'] at hp
    have le : f (perp u) * det u (z-b) ≤ 0 :=
      hp.trans_le (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr (hf z hz')))
    rw [← neg_one_smul ℝ u,det_smul_left]
    nlinarith
  · left
    intro z hz'
    have hp := prop (z-a)
    rw [map_sub,ha'] at hp
    exact nonpos_of_mul_nonpos_right (hp.trans_le
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr (hf z hz')))) pos

end Hull
