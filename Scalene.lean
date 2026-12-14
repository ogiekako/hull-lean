import Match
open ConnLean Schoenflies Schoenflies.Plane Set
noncomputable section
namespace Hull.Cuts

lemma diameter {x y : Plane} (hx : x ∈ T) (hy : y ∈ T) (hd : dist x y = dist A B) :
    (x 0 = 3 ∧ x 1 = 0 ∧ y 0 = 0 ∧ y 1 = 4) ∨
    (x 0 = 0 ∧ x 1 = 4 ∧ y 0 = 3 ∧ y 1 = 0) := by
  have eq := ((lengthTest_iff x y _).mpr rfl).2.symm.trans
    ((lengthTest_iff A B _).mpr hd).2
  norm_num [A,B] at eq
  obtain ⟨hx₁,hx₂,hx₃⟩ := hx
  obtain ⟨hy₁,hy₂,hy₃⟩ := hy
  have sq : (x 1-y 1)^2 ≤ 16 := by
    nlinarith [mul_nonneg (show 0 ≤ 4-(x 1-y 1) by linarith) (show 0 ≤ 4+(x 1-y 1) by linarith)]
  have e : x 0-y 0 = 3 ∨ x 0-y 0 = -3 := by
    by_contra! bad
    have lo : -3 < x 0-y 0 := lt_of_le_of_ne (by linarith) bad.2.symm
    have hi : x 0-y 0 < 3 := lt_of_le_of_ne (by linarith) bad.1
    nlinarith [mul_pos (sub_pos.mpr lo) (sub_pos.mpr hi)]
  rcases e with h|h
  · have xx : x 1 = 0 := by linarith
    rw [h,xx] at eq
    exact Or.inl ⟨by linarith,xx,by linarith,by nlinarith⟩
  · have yy : y 1 = 0 := by linarith
    rw [h,yy] at eq
    exact Or.inr ⟨by linarith,by nlinarith,by linarith,yy⟩

lemma scalene {f : PlaneRigidMotion} (ho : f.apply 0 ∈ T)
    (ha : f.apply A ∈ T) (hb : f.apply B ∈ T) : f.apply = id := by
  have d := diameter ha hb (f.isometry.dist_eq A B)
  simp [PlaneRigidMotion.apply,A,B] at d
  rcases d with h|h
  · have hc : f.rot 0 = 1 := by linarith
    have hs : f.rot 1 = 0 := by linarith
    funext x
    ext i; fin_cases i <;> simp [PlaneRigidMotion.apply,hc,hs] <;> linarith
  · simp [T,PlaneRigidMotion.apply] at ho
    exfalso; linarith

lemma T_convex : Convex ℝ T := by
  intro x hx y hy a b ha hb hab
  obtain ⟨h₁,h₂,h₃⟩ := hx
  obtain ⟨k₁,k₂,k₃⟩ := hy
  simp only [T,mem_setOf_eq,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  have l := mul_le_mul_of_nonneg_left h₃ ha
  have m := mul_le_mul_of_nonneg_left k₃ hb
  exact ⟨by positivity,by positivity,by linarith⟩

theorem fixed_tile {f g : PlaneRigidMotion}
    (hp : (interior (convexHull ℝ (f.apply '' V))).Nonempty)
    (hq : (interior (convexHull ℝ (g.apply '' W))).Nonempty)
    (hd : Disjoint (interior (convexHull ℝ (f.apply '' V))) (interior (convexHull ℝ (g.apply '' W))))
    (ht : convexHull ℝ (f.apply '' V) ∪ convexHull ℝ (g.apply '' W) = T) :
    f.apply = id ∧ g.apply = id := by
  have hc := T_convex
  have eq := tile_match hp hq hd (ht.symm ▸ hc)
  rw [eq] at ht ⊢
  have p : f.apply '' V ⊆ T := (subset_convexHull ℝ _).trans (subset_union_left.trans ht.subset)
  have q : f.apply '' W ⊆ T := (subset_convexHull ℝ _).trans (subset_union_right.trans ht.subset)
  have h := scalene (f := f) (p ⟨0,by simp [V],rfl⟩) (p ⟨A,by simp [V],rfl⟩)
    (q ⟨B,by simp [W],rfl⟩)
  exact ⟨h,h⟩

end Hull.Cuts
#print axioms Hull.Cuts.fixed_tile
