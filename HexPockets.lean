import Octagon

open ConnLean Schoenflies Set MeasureTheory Hull.Cuts
noncomputable section
namespace Hull.Hex

def right := {x : Plane | x 0 ≤ 37 ∧ 139 ≤ 3*x 0+4*x 1 ∧ -23 ≤ 4*x 0-3*x 1}
def left := {x : Plane | -37 ≤ x 0 ∧ 3*x 0+4*x 1 ≤ 61 ∧ 4*x 0-3*x 1 ≤ -127}

lemma caps_sub : right ∪ left ⊆ H := by
  intro x hx
  simp only [mem_union,right,left,H,mem_setOf_eq,abs_le] at hx ⊢
  rcases hx with h|h <;> repeat' first | constructor | linarith

lemma caps_disjoint : Disjoint right left := by
  apply disjoint_left.mpr
  rintro x h₁ h₂
  simp only [right,left,mem_setOf_eq] at h₁ h₂
  linarith

lemma outside : H \ (G ∪ upper) ⊆ right ∪ left := by
  rintro x ⟨h,d⟩
  rw [mem_union,up_iff] at d
  simp only [H,mem_setOf_eq,abs_le] at h
  rw [not_or] at d
  simp only [G,mem_setOf_eq,abs_le,up,PiLp.sub_apply,Matrix.cons_val_zero,Matrix.cons_val_one] at d
  simp only [mem_union,right,left,mem_setOf_eq]
  by_cases t : x 1 ≤ 25
  · have alt : 139 < 3*x 0+4*x 1 ∨ 4*x 0-3*x 1 < -127 := by
      by_contra! k
      apply d.1
      repeat' first | constructor | linarith
    rcases alt with a|a
    · left; exact ⟨by linarith,by linarith,by linarith⟩
    · right; exact ⟨by linarith,by linarith,by linarith⟩
  · have alt : 3*x 0+4*x 1 < 61 ∨ -23 < 4*x 0-3*x 1 := by
      by_contra! k
      apply d.2
      repeat' first | constructor | linarith
    rcases alt with a|a
    · right; exact ⟨by linarith,by linarith,by linarith⟩
    · left; exact ⟨by linarith,by linarith,by linarith⟩

lemma strict {K : Set Plane} (a b c : ℝ) (ne : b ≠ 0)
    (sub : ∀ x ∈ K, a*x 0+b*x 1 ≤ c) {x : Plane} (hx : x ∈ interior K) :
    a*x 0+b*x 1 < c := by
  have onto : Function.Surjective (slope a b) := by
    intro t
    exact ⟨Plane.mk 0 (t/b),by simp [mul_div_cancel₀ _ ne]⟩
  have h := interior_mono (show K ⊆ slope a b ⁻¹' Iic c from sub) hx
  rw [(slope a b).interior_preimage onto,interior_Iic] at h
  exact h

lemma lower_sep : Disjoint (interior G) (upper ∪ (right ∪ left)) := by
  apply disjoint_left.mpr
  intro x hx h
  have y := strict (K := G) 0 1 25 (by norm_num)
    (fun p hp => by simpa using (abs_le.mp hp.1).2) hx
  have r := strict (K := G) 3 4 139 (by norm_num) (fun p hp => (abs_le.mp hp.2.1).2) hx
  have l := strict (K := G) (-4) 3 127 (by norm_num)
    (fun p hp => by linarith [(abs_le.mp hp.2.2).1]) hx
  rw [mem_union,up_iff] at h
  simp [G,up,right,left,abs_le] at h
  rcases h with h|(h|h) <;> linarith

lemma upper_sep : Disjoint (interior upper) (right ∪ left) := by
  apply disjoint_left.mpr
  intro x hx h
  have r := strict (K := upper) 4 (-3) (-23) (by norm_num) (fun p hp => by
    rw [up_iff] at hp
    simp [G,up,abs_le] at hp; linarith) hx
  have l := strict (K := upper) (-3) (-4) (-61) (by norm_num) (fun p hp => by
    rw [up_iff] at hp
    simp [G,up,abs_le] at hp; linarith) hx
  simp only [mem_union,right,left,mem_setOf_eq] at h
  rcases h with h|h <;> linarith

end Hull.Hex
