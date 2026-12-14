import FixedCut
import Pockets

open ConnLean Schoenflies Schoenflies.Plane Set
noncomputable section
namespace Hull.Cuts

def square (e : ℝ) := {x : Plane | 0 ≤ x 0 ∧ x 0 ≤ e ∧ 0 ≤ x 1 ∧ x 1 ≤ e}
def corner (e : ℝ) := {x : Plane | ∃ y ∈ T,
  Plane.mk ((1-e)*12/7) ((1-e)*12/7) + e • y = x}

lemma square_bound (e : ℝ) : closure (T \ (Ps e ∪ Qs e)) ⊆ square e := by
  have k (i : Fin 2) : Continuous (fun z : Plane => z i) := by fun_prop
  apply closure_minimal _ ((isClosed_le continuous_const (k 0)).inter
    ((isClosed_le (k 0) continuous_const).inter ((isClosed_le continuous_const (k 1)).inter
      (isClosed_le (k 1) continuous_const))))
  rintro x ⟨h,hn⟩
  rcases le_total (x 1) (x 0) with h₁|h₁
  · have lt := lt_of_not_ge (fun he => hn (Or.inl ⟨h,h₁,he⟩))
    exact ⟨h.1,lt.le,h.2.1,h₁.trans lt.le⟩
  · have lt := lt_of_not_ge (fun he => hn (Or.inr ⟨h,h₁,he⟩))
    exact ⟨h.1,h₁.trans lt.le,h.2.1,lt.le⟩

lemma corner_iff {e : ℝ} (he : 0 < e) (x : Plane) :
    x ∈ corner e ↔ (1-e)*12/7 ≤ x 0 ∧ (1-e)*12/7 ≤ x 1 ∧ 4*x 0+3*x 1 ≤ 12 := by
  constructor
  · rintro ⟨y,⟨h₁,h₂,h₃⟩,rfl⟩
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    simp
    exact ⟨by nlinarith,by nlinarith,by nlinarith⟩
  · rintro ⟨h₁,h₂,h₃⟩
    let c := Plane.mk ((1-e)*12/7) ((1-e)*12/7)
    refine ⟨e⁻¹ • (x-c),?_,by rw [smul_inv_smul₀ he.ne']; unfold c; abel⟩
    simp [T,c,← div_eq_inv_mul]
    constructor
    · exact div_nonneg (by linarith) he.le
    constructor
    · exact div_nonneg (by linarith) he.le
    rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_le_iff₀ he]
    linarith

lemma corner_bound {e : ℝ} (he : 0 < e) : closure (T \ (P e ∪ Q e)) ⊆ corner e := by
  have k (i : Fin 2) : Continuous (fun z : Plane => z i) := by fun_prop
  have closed : IsClosed (corner e) := by
    rw [show corner e = {x : Plane | (1-e)*12/7 ≤ x 0 ∧ (1-e)*12/7 ≤ x 1 ∧
      4*x 0+3*x 1 ≤ 12} from Set.ext (corner_iff he)]
    exact (isClosed_le continuous_const (k 0)).inter ((isClosed_le continuous_const (k 1)).inter
      (isClosed_le (((k 0).const_mul 4).add ((k 1).const_mul 3)) continuous_const))
  apply closure_minimal _ closed
  rintro x ⟨h,hn⟩
  rw [corner_iff he]
  rcases le_total (x 1) (x 0) with h₁|h₁
  · have lt := lt_of_not_ge (fun le => hn (Or.inl ⟨h,h₁,le⟩))
    exact ⟨lt.le.trans h₁,lt.le,h.2.2⟩
  · have lt := lt_of_not_ge (fun le => hn (Or.inr ⟨h,h₁,le⟩))
    exact ⟨lt.le,lt.le.trans h₁,h.2.2⟩

theorem square_eq {e : ℝ} (he : 0 < e) (hu : e ≤ 1) :
    closure (T \ (Ps e ∪ Qs e)) = square e := by
  refine (square_bound e).antisymm ?_
  rintro x ⟨hx,hx',hy,hy'⟩
  suffices openSegment ℝ 0 x ⊆ T \ (Ps e ∪ Qs e) from
    closure_mono this (segment_subset_closure_openSegment (right_mem_segment ℝ _ _))
  rintro _ ⟨a,b,ha,hb,hab,rfl⟩
  have h₁ : b*x 0 < e := by nlinarith
  have h₂ : b*x 1 < e := by nlinarith
  simp only [smul_zero,zero_add]
  exact ⟨⟨mul_nonneg hb.le hx,mul_nonneg hb.le hy,
    by simp only [PiLp.smul_apply,smul_eq_mul]; linarith⟩,
    fun h => h.elim (fun p => h₁.not_ge p.2.2) (fun q => h₂.not_ge q.2.2)⟩

theorem corner_eq {e : ℝ} (he : 0 < e) (hu : e ≤ 1) :
    closure (T \ (P e ∪ Q e)) = corner e := by
  refine (corner_bound he).antisymm ?_
  intro x hx
  obtain ⟨h₁,h₂,h₃⟩ := (corner_iff he _).mp hx
  let z := Plane.mk (12/7) (12/7)
  suffices openSegment ℝ z x ⊆ T \ (P e ∪ Q e) from
    closure_mono this (segment_subset_closure_openSegment (right_mem_segment ℝ _ _))
  rintro _ ⟨a,b,ha,hb,hab,rfl⟩
  have lo (t : ℝ) (ht : (1-e)*12/7 ≤ t) : (1-e)*12/7 < a*(12/7)+b*t := by
    nlinarith [mul_pos ha he,mul_le_mul_of_nonneg_left ht hb.le,
      congrArg (fun r => r*e) hab]
  have u := lo _ h₁
  have v := lo _ h₂
  refine ⟨?_,?_⟩
  · simp [T,z]
    exact ⟨by linarith,by linarith,by nlinarith [mul_le_mul_of_nonneg_left h₃ hb.le]⟩
  · rintro (p|q)
    · exact v.not_ge p.2.2
    · exact u.not_ge q.2.2

end Hull.Cuts
#print axioms Hull.Cuts.square_eq
#print axioms Hull.Cuts.corner_eq
