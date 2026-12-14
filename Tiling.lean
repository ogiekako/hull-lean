import CutAssembly

open ConnLean Schoenflies Set
noncomputable section
namespace Hull
variable {A B V W : Set Plane} {f : Plane →L[ℝ] ℝ} {r : ℝ}

lemma closed_side (h : Convex ℝ A) (hn : (interior A).Nonempty)
    (hs : ∀ x ∈ interior A, f x < r) : ∀ x ∈ A, f x ≤ r := by
  have sub := closure_minimal (fun x hx => (hs x hx).le : interior A ⊆ {x | f x ≤ r})
    (isClosed_le f.continuous continuous_const)
  rw [h.closure_interior_eq_closure_of_nonempty_interior hn] at sub
  exact fun _ hx => sub (subset_closure hx)

lemma seam_eq (ha : IsClosed A) (hc : Convex ℝ (A ∪ B))
    (hn : ∃ x ∈ A, f x < r) (hs : ∀ x ∈ A, f x ≤ r) (ht : ∀ x ∈ B, r ≤ f x) :
    A ∩ B = B ∩ {x | f x = r} := by
  obtain ⟨y,hy,hlt⟩ := hn
  refine subset_antisymm (fun x hx => ⟨hx.2,le_antisymm (hs x hx.1) (ht x hx.2)⟩) ?_
  rintro x ⟨hb,he⟩
  have inc : openSegment ℝ y x ⊆ A := by
    rintro _ ⟨s,t,h₁,h₂,h₃,rfl⟩
    refine (hc (Or.inl hy) (Or.inr hb) h₁.le h₂.le h₃).resolve_right ?_
    intro h
    have e := ht _ h
    change f x = r at he
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,he] at e
    nlinarith [mul_lt_mul_of_pos_left hlt h₁,congrArg (· * r) h₃]
  exact ⟨closure_minimal inc ha (segment_subset_closure_openSegment (right_mem_segment ℝ y x)),hb⟩

lemma infinite_seam (ha : IsClosed A) (hb : IsClosed B) (hc : Convex ℝ (A ∪ B))
    (hna : (interior A).Nonempty) (hnb : (interior B).Nonempty)
    (hd : Disjoint (interior A) (interior B)) : (A ∩ B).Infinite := by
  intro fin
  obtain ⟨x,hx⟩ := hna
  obtain ⟨y,hy⟩ := hnb
  have pick {U D : Set Plane} {p : Plane} (hp : p ∈ interior U)
      (dis : Disjoint (interior U) (interior D)) :
      ∃ z ∈ interior U, z ∉ D := by
    by_contra! bad
    exact disjoint_left.mp dis hp (interior_maximal bad isOpen_interior hp)
  obtain ⟨u,hu,nu⟩ := pick hx hd
  obtain ⟨v,hv,nv⟩ := pick hy hd.symm
  have iu := interior_mono (show A ⊆ A ∪ B from subset_union_left) hu
  have iv := interior_mono (show B ⊆ A ∪ B from subset_union_right) hv
  have conn := (isConnected_diff_finite isOpen_interior
    (hc.interior.isConnected ⟨u,iu⟩) fin).isPreconnected
  have sub : interior (A ∪ B) \ (A ∩ B) ⊆ Aᶜ ∪ Bᶜ :=
    fun _ h => or_iff_not_imp_left.mpr fun a b => h.2 ⟨not_not.mp a,b⟩
  obtain ⟨z,hz,na,nb⟩ := conn _ _ ha.isOpen_compl hb.isOpen_compl sub
    ⟨v,⟨iv,fun h => nv h.1⟩,nv⟩ ⟨u,⟨iu,fun h => nu h.2⟩,nu⟩
  exact (interior_subset hz.1).elim na nb

lemma end_in {a b : Plane} (he : segment ℝ a b = convexHull ℝ V)
    (hv : V.Finite) (ne : a ≠ b) : a ∈ V := by
  have hn : V.Nonempty := by
    by_contra! h
    have h₁ := he.subset (left_mem_segment ℝ a b)
    simp [h] at h₁
  let g := fun x : Plane => dist x b
  obtain ⟨x,hx,hm⟩ := hv.isCompact.exists_isMaxOn hn (show Continuous g by unfold g; fun_prop).continuousOn
  have inc : convexHull ℝ V ⊆ Metric.closedBall b (dist x b) :=
    convexHull_min (fun _ h => hm h) (convex_closedBall _ _)
  have le : dist a b ≤ dist x b := inc (he.subset (left_mem_segment ℝ a b))
  obtain ⟨s,t,hs,ht,sum,rfl⟩ := he.symm.subset (subset_convexHull ℝ V hx)
  rw [dist_eq_norm,dist_eq_norm,show s • a + t • b - b = s • (a-b) by
    rw [smul_sub,show t = 1-s by linarith,sub_smul,one_smul]; abel,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg hs] at le
  have pos := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  have h : s = 1 := by nlinarith
  simpa [h,show t = 0 by linarith] using hx

theorem shared_edge (hv : V.Finite) (hw : W.Finite)
    (hv' : (interior (convexHull ℝ V)).Nonempty) (hw' : (interior (convexHull ℝ W)).Nonempty)
    (hd : Disjoint (interior (convexHull ℝ V)) (interior (convexHull ℝ W)))
    (hc : Convex ℝ (convexHull ℝ V ∪ convexHull ℝ W)) :
    ∃ a ∈ V ∩ W, ∃ b ∈ V ∩ W, a ≠ b ∧
      convexHull ℝ V ∩ convexHull ℝ W = segment ℝ a b := by
  have hV := convex_convexHull ℝ V
  have hW := convex_convexHull ℝ W
  have cv := (Finite.isCompact_convexHull (𝕜 := ℝ) hv).isClosed
  have cw := (Finite.isCompact_convexHull (𝕜 := ℝ) hw).isClosed
  obtain ⟨f,r,hp,hq⟩ := geometric_hahn_banach_open_open hV.interior isOpen_interior
    hW.interior isOpen_interior hd
  have hq' : ∀ x ∈ interior (convexHull ℝ W), (-f) x < -r :=
    fun x h => neg_lt_neg (hq x h)
  have p := closed_side hV hv' hp
  have q := closed_side hW hw' hq'
  obtain ⟨x,hx⟩ := id hv'
  obtain ⟨y,hy⟩ := id hw'
  have vw := seam_eq cv hc ⟨x,interior_subset hx,hp x hx⟩ p
    (fun _ h => le_of_neg_le_neg (q _ h))
  rw [union_comm] at hc
  have wv := seam_eq cw hc ⟨y,interior_subset hy,hq' y hy⟩ q
    (fun _ h => neg_le_neg (p _ h))
  rw [inter_comm] at wv
  simp only [neg_apply,neg_inj] at wv
  rw [union_comm] at hc
  have hi := infinite_seam cv cw hc hv' hw' hd
  have lim (z) (hz : z ∈ V) := p z (subset_convexHull ℝ V hz)
  have face : Face V (convexHull ℝ V ∩ convexHull ℝ W) := ⟨f,r,lim,hp,wv,hi.nonempty⟩
  obtain ⟨a,ha,b,hb,e⟩ := face.endpoints hv hv'
  have ne : a ≠ b := by
    intro h
    rw [e,h,segment_same] at hi
    exact hi (finite_singleton _)
  have fw := face_hull (-f) (-r) (fun z (hz : z ∈ W) => q z (subset_convexHull ℝ W hz))
  simp only [neg_apply,neg_inj] at fw
  have eq := e.symm.trans (vw.trans fw)
  exact ⟨a,⟨ha,(end_in eq (hw.inter_of_left _) ne).1⟩,b,
    ⟨hb,(end_in ((segment_symm ℝ b a).trans eq) (hw.inter_of_left _) ne.symm).1⟩,ne,e⟩

end Hull
#print axioms Hull.shared_edge
