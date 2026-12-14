import FrameLayouts
open ConnLean Schoenflies Set
noncomputable section
namespace Hull.Cuts

def toTriangle (e : ℝ) (L : List (Set Plane)) :=
  Ps e :: Qs e :: L.map (scale e)

def toArea (e : ℝ) (L : List (Set Plane)) :=
  P e :: Q e :: L.map (scale e)

variable {L : List (Set Plane)} {e : ℝ}

lemma square_scale (he : 0 < e) : shift he.ne' 0 '' square 1 = square e := by
  ext x
  constructor
  · rintro ⟨y,⟨h₁,h₂,h₃,h₄⟩,rfl⟩
    change 0 + e • y ∈ square e
    rw [zero_add]
    exact ⟨mul_nonneg he.le h₁,mul_le_of_le_one_right he.le h₂,
      mul_nonneg he.le h₃,mul_le_of_le_one_right he.le h₄⟩
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    refine ⟨e⁻¹ • x,?_,?_⟩
    · simp only [square,mem_setOf_eq,PiLp.smul_apply,smul_eq_mul,← div_eq_inv_mul]
      exact ⟨div_nonneg h₁ he.le,(div_le_one he).mpr h₂,
        div_nonneg h₃ he.le,(div_le_one he).mpr h₄⟩
    · change 0 + e • e⁻¹ • x = x
      rw [zero_add,smul_inv_smul₀ he.ne']

lemma Regular.cons {S : Set Plane} (h : Regular L) (hs : Solid S) : Regular (S :: L) := by
  intro X hx
  rcases List.mem_cons.mp hx with rfl | ht
  · exact hs
  exact h X ht

lemma triangle_regular (he : 0 < e) (hu : e ≤ 1/4) (hr : Regular L) :
    Regular (toTriangle e L) :=
  ((scale_regular he.ne' hr).cons (solid_cut hu 1 0 (by decide)).1).cons
    (solid_cut hu 0 1 (by decide)).1

theorem triangle_correct (he : 0 < e) (hu : e ≤ 1/4) (h : Fixed e) (hr : Regular L) :
    Fits (toTriangle e L) T ↔ Fits L (square 1) := by
  rw [toTriangle,square_frame he hu h (scale_regular he.ne' hr),← square_scale he]
  exact fits_scale _ _ _

theorem area_correct (he : 0 < e) (hu : e ≤ 1/4) (h : Free e) (hr : Regular L) :
    AreaSix (toArea e L) ↔ Fits L T := by
  rw [toArea,area_frame he hu h (scale_regular he.ne' hr)]
  exact fits_scale he.ne' (Plane.mk ((1-e)*12/7) ((1-e)*12/7)) T

/-- The constant is independent of the input list. Both pairs of frames may move freely. -/
theorem square_area : ∃ q : ℚ, 0 < q ∧ (q : ℝ) ≤ 1/4 ∧
    ∀ L : List (Set Plane), Regular L →
      (Fits (toTriangle q L) T ↔ Fits L (square 1)) ∧
      (AreaSix (toArea q (toTriangle q L)) ↔ Fits L (square 1)) := by
  obtain ⟨q,hq,hu,hf,hg⟩ := rational_cut
  have he : 0 < (q : ℝ) := by exact_mod_cast hq
  refine ⟨q,hq,hu,fun L hr => ?_⟩
  have h := triangle_correct he hu hf hr
  exact ⟨h,(area_correct he hu hg (triangle_regular he hu hr)).trans h⟩

end Hull.Cuts
#print axioms Hull.Cuts.square_area
