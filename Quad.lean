import LayoutInput
open ConnLean Schoenflies Set
noncomputable section
namespace Hull.Cuts

abbrev Four := ZMod 4
abbrev Quad := Four → ℚ × ℚ

variable {m : ℕ}

def EdgeOn (v : ZMod (m+3) → Plane) (K : Set Plane) (i : ZMod (m+3)) :=
  ∃ (l : Plane →L[ℝ] ℝ) (r : ℝ), (∀ x ∈ K, l x ≤ r) ∧
    l (v i) = r ∧ l (v (i+1)) = r ∧ ∀ j, j ≠ i → j ≠ i+1 → l (v j) < r

structure Border (v : ZMod (m+3) → Plane) (K : Set Plane) : Prop where
  stride : ∀ i : ZMod (m+3), i+1 ≠ i ∧ i+1 ≠ i-1
  convex : Convex ℝ K
  mem : ∀ i, v i ∈ K
  edge : ∀ i, EdgeOn v K i

variable {v : ZMod (m+3) → Plane} {K : Set Plane} (h : Border v K)
include h

lemma Border.strict (i j : ZMod (m+3)) (hne : j ≠ i) (hn : j ≠ i+1) :
    ∃ (l : Plane →L[ℝ] ℝ) (r : ℝ), (∀ x ∈ K, l x ≤ r) ∧
      l (v i) = r ∧ l (v (i+1)) = r ∧ l (v j) < r := by
  obtain ⟨l,r,a,b,c,d⟩ := h.edge i
  exact ⟨l,r,a,b,c,d j hne hn⟩

lemma Border.prev (i : ZMod (m+3)) :
    ∃ (l : Plane →L[ℝ] ℝ) (r : ℝ), l (v (i-1)) = r ∧ l (v i) = r ∧ l (v (i+1)) < r := by
  obtain ⟨l,r,_,a,b,c⟩ := h.strict (i-1) (i+1) (h.stride i).2
    (by rw [sub_add_cancel]; exact (h.stride i).1)
  rw [sub_add_cancel] at b
  exact ⟨l,r,a,b,c⟩

lemma Border.inj : Function.Injective v := by
  intro i j he
  by_contra hne
  by_cases h' : j = i+1
  · obtain ⟨l,r,_,b,c⟩ := h.prev i
    rw [← h',← he,b] at c
    exact lt_irrefl _ c
  obtain ⟨l,r,_,a,_,c⟩ := h.strict i j (Ne.symm hne) h'
  exact c.ne ((congrArg l he.symm).trans a)

lemma Border.meet (i j : ZMod (m+3)) (hne : i ≠ j) :
    segment ℝ (v i) (v (i+1)) ∩ segment ℝ (v j) (v (j+1)) ⊆ {v i,v (i+1)} := by
  rintro x ⟨hx,hy⟩
  by_contra bad
  obtain ⟨s,t,hs,ht,st,rfl⟩ := mem_openSegment_of_ne_left_right
    (fun e => bad (Or.inl e.symm)) (fun e => bad (Or.inr e.symm)) hx
  obtain ⟨l,r,a,b,c,d⟩ := h.edge j
  have w : l (s • v i + t • v (i+1)) = r :=
    (convex_hyperplane l.isLinear r).segment_subset b c hy
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at w
  have u := a _ (h.mem i)
  have z := a _ (h.mem (i+1))
  have eq := congrArg (· * r) st
  by_cases e : i = j+1
  · have ne : i+1 ≠ j := by
      intro hh
      exact (h.stride j).2 (e.symm.trans (eq_sub_of_add_eq hh))
    have lt := d (i+1) ne (fun he => hne (add_right_cancel he))
    nlinarith [mul_lt_mul_of_pos_left lt ht,mul_le_mul_of_nonneg_left u hs.le]
  · nlinarith [mul_lt_mul_of_pos_left (d i hne e) hs,mul_le_mul_of_nonneg_left z ht.le]

lemma Border.corner (i : ZMod (m+3)) :
    Plane.det (v (i-1)-v i) (v (i+1)-v i) ≠ 0 := by
  intro hd
  have ne : i-1 ≠ i := fun eq => (h.stride i).1 (by rw [← eq,sub_add_cancel,eq])
  obtain ⟨t,e⟩ := exists_smul_eq_of_det_eq_zero (sub_ne_zero.mpr (h.inj.ne ne)) hd
  obtain ⟨l,r,a,b,c⟩ := h.prev i
  have z := congrArg l e
  rw [map_smul,map_sub,map_sub,a,b,sub_self,smul_zero] at z
  exact c.ne (sub_eq_zero.mp z)

def Border.poly : ClosedPolygon m := ⟨v,h.inj,h.meet,h.corner⟩

lemma Border.avoids (i : ZMod (m+3)) :
    Disjoint (interior K) (segment ℝ (v i) (v (i+1))) := by
  obtain ⟨l,r,a,b,c,d⟩ := h.strict i (i-1)
    (fun eq => (h.stride i).1 (by rw [← eq,sub_add_cancel,eq])) (h.stride i).2.symm
  have ne : l.toLinearMap ≠ 0 := by
    intro eq
    have z (x) : l x = 0 := by change l.toLinearMap x = _; rw [eq]; rfl
    exact d.ne ((z _).trans ((z _).symm.trans b))
  have sub : K ⊆ l ⁻¹' Iic r := a
  have hi := interior_mono sub
  rw [l.interior_preimage (LinearMap.surjective_iff_ne_zero.mpr ne),interior_Iic] at hi
  exact disjoint_left.mpr fun x hx hy => (show l x < r from hi hx).ne
    ((convex_hyperplane l.isLinear r).segment_subset b c hy)

omit h in
lemma region_of_boundary (p : SimplePolygon) (hc : Convex ℝ K)
    (sub : p.vertices ⊆ K) (hd : Disjoint (interior K) p.carrier) :
    p.polyRegion = K := by
  have inc := (polyRegion_subset_convexHull_vertices p).trans (convexHull_min sub hc)
  have hin := interior_mono inc
  rw [p.interior_polyRegion_eq] at hin
  obtain ⟨x,hx⟩ := p.nonempty_polyInt
  have cover : interior K ⊆ p.polyInt ∪ p.polyRegionᶜ := by
    intro y hy
    by_cases h : y ∈ p.polyRegion
    · rw [p.polyRegion_eq_union] at h
      exact Or.inl (h.resolve_right (disjoint_left.mp hd hy))
    exact Or.inr h
  have si : interior K ⊆ p.polyRegion := by
    intro y hy
    by_contra bad
    obtain ⟨w,_,hw,hw'⟩ := hc.interior.isPreconnected _ _ p.isOpen_polyInt
      p.isClosed_polyRegion.isOpen_compl cover ⟨x,hin hx,hx⟩ ⟨y,hy,bad⟩
    exact hw' (p.polyInt_subset_polyRegion hw)
  have s := closure_minimal si p.isClosed_polyRegion
  rw [hc.closure_interior_eq_closure_of_nonempty_interior ⟨x,hin hx⟩] at s
  exact inc.antisymm (subset_closure.trans s)

omit h in
theorem realize {q : ZMod (m+3) → ℚ × ℚ} (b : Border (ratPointToPlane ∘ q) K) :
    ∃ p : RatSimplePolygon, p.m = m ∧ p.region = K ∧ Convex ℝ p.region := by
  let p : RatSimplePolygon := ⟨m,q,b.poly,fun _ => rfl⟩
  have eq : p.poly = b.poly := p.poly_eq _ (fun _ => rfl)
  have e : p.region = K := by
    apply region_of_boundary p.toSimplePolygon b.convex
    · change range p.poly.vertex ⊆ K
      rw [eq]
      rintro _ ⟨i,rfl⟩
      exact b.mem i
    · change Disjoint _ p.poly.carrier
      rw [eq,ClosedPolygon.carrier,disjoint_iUnion_right]
      exact b.avoids
  exact ⟨p,rfl,e,e.symm ▸ b.convex⟩

end Hull.Cuts
#print axioms Hull.Cuts.realize
