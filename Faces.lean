import Container
import Edges
import Mathlib.Analysis.LocallyConvex.Separation
open ConnLean Schoenflies Set MeasureTheory
noncomputable section
namespace Hull
variable {V : Set Plane}

/-- A strict interior point rules out the zero functional. -/
def Face (V : Set Plane) (E : Set Plane) : Prop :=
  ∃ (f : Plane →L[ℝ] ℝ) (r : ℝ), (∀ x ∈ V, f x ≤ r) ∧
    (∀ x ∈ interior (convexHull ℝ V), f x < r) ∧
    E = convexHull ℝ V ∩ {x | f x = r} ∧ E.Nonempty

lemma face_hull (f : Plane →L[ℝ] ℝ) (r : ℝ) (h : ∀ x ∈ V, f x ≤ r) :
    convexHull ℝ V ∩ {x | f x = r} = convexHull ℝ (V ∩ {x | f x = r}) := by
  let T := convexHull ℝ (V ∩ {x | f x = r})
  let U := {x | f x ≤ r ∧ (f x = r → x ∈ T)}
  have hu : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    obtain ⟨hx, hx'⟩ := hx
    obtain ⟨hy, hy'⟩ := hy
    simp only [U, mem_setOf_eq, map_add, map_smul, smul_eq_mul]
    have ha' := mul_nonneg ha (sub_nonneg.mpr hx)
    have hb' := mul_nonneg hb (sub_nonneg.mpr hy)
    refine ⟨by nlinarith [congrArg (· * r) hab], fun he => ?_⟩
    rcases ha.eq_or_lt with ha | ha
    · subst a
      simp at hab
      subst b
      simp at he ⊢
      exact hy' he
    rcases hb.eq_or_lt with hb | hb
    · subst b
      simp at hab
      subst a
      simp at he ⊢
      exact hx' he
    have hx0 : f x = r := by
      by_contra hn
      nlinarith [mul_pos ha (sub_pos.mpr (lt_of_le_of_ne hx hn)), congrArg (· * r) hab]
    have hy0 : f y = r := by
      by_contra hn
      nlinarith [mul_pos hb (sub_pos.mpr (lt_of_le_of_ne hy hn)), congrArg (· * r) hab]
    exact convex_convexHull ℝ _ (hx' hx0) (hy' hy0) ha.le hb.le hab
  have inc : convexHull ℝ V ⊆ U := convexHull_min
    (fun x hx => ⟨h x hx, fun he => subset_convexHull ℝ _ ⟨hx, he⟩⟩) hu
  exact subset_antisymm (fun _ hx => (inc hx.1).2 hx.2)
    (convexHull_min (fun _ hx => ⟨subset_convexHull ℝ _ hx.1, hx.2⟩)
      ((convex_convexHull ℝ _).inter (convex_hyperplane f.isLinear r)))

lemma coordinate (f : Plane →L[ℝ] ℝ) (r : ℝ) (hn : ∃ y, f y < r) (hp : ∃ x, f x = r) :
    ∃ g : Plane →L[ℝ] ℝ, InjOn g {x | f x = r} := by
  let e := Plane.mk 1 0
  let u := Plane.mk 0 1
  have decomp (x : Plane) : f x = x 0 * f e + x 1 * f u := by
    have h : x = x 0 • e + x 1 • u := by
      ext i; fin_cases i <;> simp [e, u]
    exact (congrArg f h).trans (by simp)
  by_cases h : f e = 0
  · have hu : f u ≠ 0 := by
      obtain ⟨x,hx⟩ := hp
      obtain ⟨y,hy⟩ := hn
      intro he
      simp [decomp x, decomp y, h, he] at hx hy
      linarith
    refine ⟨EuclideanSpace.proj 0, ?_⟩
    intro x hx y hy he
    change x 0 = y 0 at he
    have hh := (show f x = r from hx).trans (show f y = r from hy).symm
    rw [decomp x, decomp y, he] at hh
    have h1 := mul_right_cancel₀ hu (add_left_cancel hh)
    ext i; fin_cases i <;> assumption
  · refine ⟨EuclideanSpace.proj 1, ?_⟩
    intro x hx y hy he
    change x 1 = y 1 at he
    have hh := (show f x = r from hx).trans (show f y = r from hy).symm
    rw [decomp x, decomp y, he] at hh
    have h0 := mul_right_cancel₀ h (add_right_cancel hh)
    ext i; fin_cases i <;> assumption

lemma Face.endpoints {E : Set Plane} (h : Face V E) (hv : V.Finite)
    (hn : (interior (convexHull ℝ V)).Nonempty) :
    ∃ a ∈ V, ∃ b ∈ V, E = segment ℝ a b := by
  obtain ⟨f,r,hf,hi,rfl,he⟩ := h
  obtain ⟨x,hxV,hx⟩ := he
  obtain ⟨y,hy⟩ := hn
  obtain ⟨g,hg⟩ := coordinate f r ⟨y, hi y hy⟩ ⟨x,hx⟩
  let S := V ∩ {p | f p = r}
  have hs : S.Nonempty := by
    by_contra! h
    have hz : S = ∅ := h
    have hs' : x ∈ convexHull ℝ S := by
      unfold S
      rw [← face_hull f r hf]
      exact ⟨by assumption, hx⟩
    simp [hz] at hs'
  have comp : IsCompact S := (hv.inter_of_left _).isCompact
  obtain ⟨a,ha,lo⟩ := comp.exists_isMinOn hs g.continuous.continuousOn
  obtain ⟨b,hb,up⟩ := comp.exists_isMaxOn hs g.continuous.continuousOn
  refine ⟨a,ha.1,b,hb.1,?_⟩
  rw [face_hull f r hf]
  refine subset_antisymm (convexHull_min ?_ (convex_segment _ _))
    ((convex_convexHull ℝ S).segment_subset (subset_convexHull ℝ _ ha) (subset_convexHull ℝ _ hb))
  intro z hz
  have hz' : g z ∈ segment ℝ (g a) (g b) := Icc_subset_segment ⟨lo hz, up hz⟩
  obtain ⟨s,t,hs,ht,sum,eq⟩ := hz'
  refine ⟨s,t,hs,ht,sum,hg ?_ hz.2 ?_⟩
  · exact convex_hyperplane f.isLinear r ha.2 hb.2 hs ht sum
  · rw [map_add,map_smul,map_smul]; exact eq


lemma face_union (hv : V.Finite) (hn : (interior (convexHull ℝ V)).Nonempty) :
    frontier (convexHull ℝ V) = ⋃ E : {E // Face V E}, E.val := by
  have hc := convex_convexHull ℝ V
  have hk := Finite.isCompact_convexHull (𝕜 := ℝ) hv
  rw [frontier, hk.isClosed.closure_eq]
  ext x
  rw [mem_iUnion]
  constructor
  · rintro ⟨hx,hi⟩
    obtain ⟨f,hf⟩ := geometric_hahn_banach_open_point hc.interior isOpen_interior hi
    have hle : convexHull ℝ V ⊆ {y | f y ≤ f x} := by
      have h := closure_minimal (fun y hy => (hf y hy).le :
        interior (convexHull ℝ V) ⊆ {y | f y ≤ f x}) (isClosed_le f.continuous continuous_const)
      rw [hc.closure_interior_eq_closure_of_nonempty_interior hn, hk.isClosed.closure_eq] at h
      exact h
    exact ⟨⟨_, f, f x, fun y hy => hle (subset_convexHull ℝ V hy), hf, rfl, x, hx, rfl⟩, hx, rfl⟩
  · rintro ⟨⟨_, f,r,_,hi,rfl,_⟩, hx,he⟩
    exact ⟨hx, fun h => (hi x h).ne he⟩

lemma Face.segment_in {E : Set Plane} (h : Face V E) {a b x : Plane}
    (ha : a ∈ V) (hb : b ∈ V) (hx : x ∈ openSegment ℝ a b) (he : x ∈ E) :
    segment ℝ a b ⊆ E := by
  obtain ⟨f,r,hf,_,rfl,_⟩ := h
  obtain ⟨s,t,hs,ht,sum,rfl⟩ := hx
  have eq : f (s • a + t • b) = r := he.2
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at eq
  have zero : s * (r - f a) + t * (r - f b) = 0 := by nlinarith [congrArg (· * r) sum]
  have h1 := sub_nonneg.mpr (hf a ha)
  have h2 := sub_nonneg.mpr (hf b hb)
  have ea : f a = r := by
    nlinarith [mul_nonneg ht.le h2, mul_nonneg hs.le h1, hf a ha]
  have eb : f b = r := by
    nlinarith [mul_nonneg ht.le h2, mul_nonneg hs.le h1, hf b hb]
  exact ((convex_convexHull ℝ V).inter (convex_hyperplane f.isLinear r)).segment_subset
    ⟨subset_convexHull ℝ V ha, ea⟩ ⟨subset_convexHull ℝ V hb, eb⟩

abbrev Faces (V : Set Plane) := {E // Face V E}

theorem enumerate_faces (hv : V.Finite) (hn : (interior (convexHull ℝ V)).Nonempty) :
    ∃ (_I : Fintype (Faces V)) (p q : Faces V → Plane),
      Fintype.card (Faces V) ≤ V.ncard ^ 2 ∧
      (∀ e, p e ∈ V ∧ q e ∈ V ∧ e.val = segment ℝ (p e) (q e)) ∧
      (∀ e d : Faces V, e ≠ d → e.val ∩ d.val ⊆ V) := by
  classical
  choose p hp q hq eq using fun e : Faces V => e.property.endpoints hv hn
  let index : Faces V → V × V := fun e => (⟨p e, hp e⟩, ⟨q e, hq e⟩)
  have inj : Function.Injective index := by
    intro e d h
    apply Subtype.ext
    rw [eq, eq, show p e = p d from congrArg (fun t : V × V => t.1.val) h,
      show q e = q d from congrArg (fun t : V × V => t.2.val) h]
  letI := hv.fintype
  letI := Fintype.ofInjective index inj
  refine ⟨inferInstance, p, q, ?_, fun e => ⟨hp e, hq e, eq e⟩, ?_⟩
  · simpa [Fintype.card_prod, sq] using
      Fintype.card_le_of_injective index inj
  ·
    intro e d hne
    have sub : e.val ∩ d.val ⊆ {p e, q e, p d, q d} := by
      intro x hx
      by_contra h
      simp only [mem_insert_iff,mem_singleton_iff,not_or] at h
      apply hne
      apply Subtype.ext
      apply subset_antisymm
      · rw [eq e]
        exact d.property.segment_in (hp e) (hq e)
          (mem_openSegment_of_ne_left_right (Ne.symm h.1) (Ne.symm h.2.1) ((eq e) ▸ hx.1)) hx.2
      · rw [eq d]
        exact e.property.segment_in (hp d) (hq d)
          (mem_openSegment_of_ne_left_right (Ne.symm h.2.2.1) (Ne.symm h.2.2.2) ((eq d) ▸ hx.2)) hx.1
    apply sub.trans
    intro x hx
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> first | exact hp _ | exact hq _

end Hull
