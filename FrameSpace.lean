import TwoCuts

open ConnLean Schoenflies Set MeasureTheory
noncomputable section
namespace Hull.Cuts

def Solid (S : Set Plane) := S ⊆ closure (interior S)

lemma solid_of_convex {S : Set Plane} (hc : Convex ℝ S) (hn : (interior S).Nonempty) :
    Solid S := by
  unfold Solid
  rw [hc.closure_interior_eq_closure_of_nonempty_interior hn]
  exact subset_closure

lemma cut_convex (e : ℝ) (i j : Fin 2) :
    Convex ℝ {x ∈ T | x j ≤ x i ∧ e ≤ x i} ∧
    Convex ℝ {x ∈ T | x j ≤ x i ∧ x j ≤ (1-e)*12/7} := by
  have cv : Convex ℝ {x : Plane | x j ≤ x i} := by
    intro x hx y hy a b ha hb _
    exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
  exact ⟨T_convex.inter (cv.inter (convex_halfSpace_ge (coord i).isLinear _)),
    T_convex.inter (cv.inter (convex_halfSpace_le (coord j).isLinear _))⟩

lemma solid_cut {e : ℝ} (he : e ≤ 1/4) (i j : Fin 2) (ne : i ≠ j) :
    Solid {x ∈ T | x j ≤ x i ∧ e ≤ x i} ∧
    Solid {x ∈ T | x j ≤ x i ∧ x j ≤ (1-e)*12/7} := by
  let U := {x : Plane | 0 < x j ∧ x j < x i ∧ x i < 3/2 ∧ 1/4 < x i ∧ x j < 1}
  have k (i : Fin 2) : Continuous (fun z : Plane => z i) := by fun_prop
  have ho : IsOpen U := (isOpen_lt continuous_const (k j)).inter
    ((isOpen_lt (k j) (k i)).inter ((isOpen_lt (k i) continuous_const).inter
      ((isOpen_lt continuous_const (k i)).inter (isOpen_lt (k j) continuous_const))))
  have sub : U ⊆ {x ∈ T | x j ≤ x i ∧ e ≤ x i} ∩ {x ∈ T | x j ≤ x i ∧ x j ≤ (1-e)*12/7} := by
    rintro z ⟨h₁,h₂,h₃,h₄,h₅⟩
    have t : z ∈ T := by
      fin_cases i <;> fin_cases j <;> first | contradiction | simp_all [T]; exact ⟨by linarith,by linarith,by linarith⟩
    exact ⟨⟨t,h₂.le,by linarith⟩,t,h₂.le,by linarith⟩
  have hn : U.Nonempty := by
    fin_cases i <;> fin_cases j <;> try contradiction
    · exact ⟨Plane.mk 1 (1/2),by norm_num [U]⟩
    · exact ⟨Plane.mk (1/2) 1,by norm_num [U]⟩
  obtain ⟨p,hp⟩ := hn
  have hi := interior_maximal sub ho hp
  rw [interior_inter] at hi
  have c := cut_convex e i j
  exact ⟨solid_of_convex c.1 ⟨_,hi.1⟩,solid_of_convex c.2 ⟨_,hi.2⟩⟩

lemma Solid.move {U : Set Plane} (s : Solid U) (f : PlaneRigidMotion) :
    Solid (f.apply '' U) := by
  have h := image_mono (f := f.toHomeomorph) s
  rw [f.toHomeomorph.image_closure,f.toHomeomorph.image_interior] at h
  exact h

lemma Solid.separate {S R : Set Plane} (h : Solid S)
    (hd : Disjoint (interior S) (interior R)) : Disjoint S (interior R) :=
  (hd.closure_left isOpen_interior).mono_left h

/-- All regions occupied by other pieces are combined into X. -/
def Apart (S R X : Set Plane) :=
  Disjoint (interior S) (interior R) ∧ Disjoint (interior X) (interior S ∪ interior R)

lemma pocket_equiv {S R X : Set Plane} (hs : Solid S) (hr : Solid R)
    (hd : Disjoint (interior S) (interior R)) (hx : Solid X) :
    Apart S R X ∧ X ⊆ T ↔ X ⊆ closure (T \ (S ∪ R)) := by
  constructor
  · rintro ⟨⟨_,dis⟩,inc⟩
    have a : Disjoint (interior X) (interior S) := dis.mono_right subset_union_left
    have b : Disjoint (interior X) (interior R) := dis.mono_right subset_union_right
    exact hx.trans (closure_mono (fun _ h => ⟨inc (interior_subset h),fun he =>
      he.elim (fun l => disjoint_left.mp (hs.separate a.symm) l h)
        (fun r => disjoint_left.mp (hr.separate b.symm) r h)⟩))
  · intro sub
    have d : Disjoint (T \ (S ∪ R)) (interior S ∪ interior R) :=
      disjoint_left.mpr fun _ h h' => h.2 ((union_subset_union interior_subset interior_subset) h')
    have cl : IsClosed T := by rw [T_tri]; exact (compact_tri _ _).isClosed
    exact ⟨⟨hd,(d.closure_left (isOpen_interior.union isOpen_interior)).mono_left
      (interior_subset.trans sub)⟩,sub.trans (closure_minimal sdiff_subset cl)⟩


lemma seam_disjoint {S R : Set Plane} (hs : S ⊆ {x : Plane | x 1 ≤ x 0})
    (hr : R ⊆ {x : Plane | x 0 ≤ x 1}) : Disjoint (interior S) (interior R) := by
  let k := coord 1 - coord 0
  have surj : Function.Surjective k := fun t => ⟨Plane.mk 0 t,by simp [k,coord]⟩
  have sub : S ⊆ k ⁻¹' Iic 0 := fun x h => show x 1 - x 0 ≤ 0 from sub_nonpos.mpr (hs h)
  have hi := interior_mono sub
  rw [k.interior_preimage surj,interior_Iic] at hi
  exact disjoint_left.mpr fun x a b => (not_lt_of_ge (show x 0 ≤ x 1 from hr (interior_subset b)))
    (sub_neg.mp (hi a))

theorem square_space {e : ℝ} (he : 0 < e) (hu : e ≤ 1/4) (lock : Fixed e)
    {X : Set Plane} (hx : Solid X) :
    (∃ f g : PlaneRigidMotion, Apart (f.apply '' Ps e) (g.apply '' Qs e) X ∧
      f.apply '' Ps e ⊆ T ∧ g.apply '' Qs e ⊆ T ∧ X ⊆ T) ↔ X ⊆ square e := by
  have p : Solid (Ps e) := (solid_cut hu 0 1 (by decide)).1
  have q : Solid (Qs e) := (solid_cut hu 1 0 (by decide)).1
  have sep : Disjoint (interior (Ps e)) (interior (Qs e)) :=
    seam_disjoint (fun _ h => h.2.1) (fun _ h => h.2.1)
  rw [← square_eq he (by linarith),← pocket_equiv p q sep hx]
  constructor
  · rintro ⟨f,g,dis,hp,hq,inc⟩
    have hd := (p.move f).separate dis.1
    have eq : interior (g.apply '' Qs e) = g.apply '' interior (Qs e) :=
      (g.toHomeomorph.image_interior _).symm
    rw [eq] at hd
    obtain ⟨l,r⟩ := lock f g hd hp hq
    rw [l,r,image_id,image_id] at dis
    exact ⟨dis,inc⟩
  · rintro ⟨dis,inc⟩
    refine ⟨still,still,?_⟩
    rw [still_apply,image_id,image_id]
    exact ⟨dis,fun _ h => h.1,fun _ h => h.1,inc⟩

theorem triangle_space {e : ℝ} (he : 0 < e) (hu : e ≤ 1/4) (lock : Free e)
    {X : Set Plane} (hx : Solid X) :
    (∃ g : PlaneRigidMotion, Apart (P e) (g.apply '' Q e) X ∧
      volume (convexHull ℝ (P e ∪ g.apply '' Q e ∪ X)) ≤ ENNReal.ofReal 6) ↔ X ⊆ corner e := by
  have p : Solid (P e) := (solid_cut hu 0 1 (by decide)).2
  have q : Solid (Q e) := (solid_cut hu 1 0 (by decide)).2
  have sep : Disjoint (interior (P e)) (interior (Q e)) :=
    seam_disjoint (fun _ h => h.2.1) (fun _ h => h.2.1)
  rw [← corner_eq he (by linarith),← pocket_equiv p q sep hx]
  constructor
  · rintro ⟨g,dis,hv⟩
    have hd := p.separate dis.1
    have eq : interior (g.apply '' Q e) = g.apply '' interior (Q e) :=
      (g.toHomeomorph.image_interior _).symm
    rw [eq] at hd
    have h := lock g hd ((measure_mono (convexHull_mono subset_union_left)).trans hv)
    rw [h,image_id] at dis hv
    have sub := subset_convexHull ℝ (P e ∪ Q e ∪ X)
    have ht := closed_frame (convex_convexHull ℝ _) hv (by linarith : e ≤ 1)
      (fun _ l => sub (Or.inl (Or.inl l))) (fun _ l => sub (Or.inl (Or.inr l)))
    exact ⟨dis,subset_union_right.trans (sub.trans ht.subset)⟩
  · rintro ⟨dis,inc⟩
    refine ⟨still,?_⟩
    rw [still_apply,image_id]
    refine ⟨dis,le_trans (measure_mono (convexHull_min ?_ T_convex)) volume_T.le⟩
    exact union_subset (union_subset (fun _ h => h.1) (fun _ h => h.1)) inc

theorem rational_cut : ∃ q : ℚ, 0 < q ∧ (q : ℝ) ≤ 1/4 ∧ Fixed q ∧ Free q := by
  obtain ⟨δ,hd,h⟩ := two_cuts
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_min hd (by norm_num : (0:ℝ) < 1/4))
  obtain ⟨l,r⟩ := lt_min_iff.mp hq'
  exact ⟨q,by exact_mod_cast hq,r.le,h _ hq l.le⟩

end Hull.Cuts
#print axioms Hull.Cuts.rational_cut
#print axioms Hull.Cuts.square_space
#print axioms Hull.Cuts.triangle_space
