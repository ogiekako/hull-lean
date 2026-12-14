import Hull
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

open ConnLean Schoenflies MeasureTheory Set
open scoped RealInnerProductSpace
noncomputable section
namespace Hull

variable {K H : Set Plane}

def Normal (K : Set Plane) (x p : Plane) : Prop :=
  p ∈ K ∧ ∀ q ∈ K, ⟪x - p, q - p⟫ ≤ 0

lemma normal_dist {x y p q : Plane} (a : Normal K x p) (b : Normal K y q) :
    dist p q ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  have h : ‖p - q‖ ^ 2 ≤ ‖x - y‖ * ‖p - q‖ := by
    refine le_trans ?_ (real_inner_le_norm (x - y) (p - q))
    rw [← real_inner_self_eq_norm_sq]
    have h₁ := a.2 q b.1
    have h₂ := b.2 p a.1
    rw [← neg_sub p q, inner_neg_right] at h₁
    rw [show x - y = x - p + (p - q) - (y - q) by abel, inner_sub_left (x-p+(p-q)), inner_add_left]
    linarith
  nlinarith [norm_nonneg (x - y), norm_nonneg (p - q)]

lemma ray_frontier (hH : IsCompact H) {p v : Plane} (hp : p ∈ H) (hv : v ≠ 0) :
    ∃ s : ℝ, 0 ≤ s ∧ p + s • v ∈ frontier H := by
  let ray : ℝ → Plane := fun t => p + t • v
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall p).mp hH.isBounded
  have hr0 : 0 ≤ r := by simpa using Metric.mem_closedBall.mp (hr hp)
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let t := (r + 1) / ‖v‖
  have ht : 0 ≤ t := by unfold t; positivity
  have hout : ray t ∉ H := by
    intro hin
    have hd := Metric.mem_closedBall.mp (hr hin)
    rw [dist_eq_norm, show ray t - p = t • v by simp [ray],
      norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, show t * ‖v‖ = r+1 from
        div_mul_cancel₀ _ hpos.ne'] at hd
    linarith
  have hc : IsPreconnected (ray '' Ici 0) :=
    isPreconnected_Ici.image ray (by unfold ray; fun_prop)
  have hit : (ray '' Ici 0 ∩ frontier H).Nonempty := by
    by_contra h
    have cov : ray '' Ici 0 ⊆ interior H ∪ Hᶜ := by
      intro y hy
      by_cases hyH : y ∈ H
      · exact Or.inl (by by_contra hi; exact h ⟨y, hy, subset_closure hyH, hi⟩)
      · exact Or.inr hyH
    have h0 : p ∈ ray '' Ici 0 := ⟨0, mem_Ici.mpr le_rfl, by simp [ray]⟩
    obtain ⟨y, _, hi, ho⟩ := hc _ _ isOpen_interior hH.isClosed.isOpen_compl cov
      ⟨p, h0, (cov h0).resolve_right (not_not.mpr hp)⟩ ⟨ray t, ⟨t, ht, rfl⟩, hout⟩
    exact ho (interior_subset hi)
  obtain ⟨_, ⟨s, hs, rfl⟩, hy⟩ := hit
  exact ⟨s,hs,hy⟩

lemma normal_frontier (hH : IsCompact H) (sub : K ⊆ H) {x p : Plane}
    (a : Normal K x p) (hx : x ∉ K) : ∃ y ∈ frontier H, Normal K y p := by
  obtain ⟨s,hs,hy⟩ := ray_frontier hH (sub a.1)
    (sub_ne_zero.mpr (show x ≠ p by rintro rfl; exact hx a.1))
  refine ⟨_, hy, a.1, fun q hq => ?_⟩
  rw [add_sub_cancel_left, real_inner_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos hs (a.2 q hq)

/-- The outer boundary need not be convex. -/
theorem perimeter_mono (hK : IsCompact K) (hc : Convex ℝ K) (hn : K.Nonempty)
    (hH : IsCompact H) (sub : K ⊆ H) :
    Cost.perimeter.measure K ≤ Cost.perimeter.measure H := by
  choose P hP hmin using exists_norm_eq_iInf_of_complete_convex hn hK.isComplete hc
  have proj (x) : Normal K x (P x) :=
    ⟨hP x, (norm_eq_iInf_iff_real_inner_le_zero hc (hP x)).mp (hmin x)⟩
  have lip : LipschitzWith 1 P := lipschitzWith_iff_dist_le_mul.mpr fun x y => by
    simpa using normal_dist (proj x) (proj y)
  have cover : P '' Kᶜ ⊆ P '' frontier H := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, a⟩ := normal_frontier hH sub (proj x) hx
    exact ⟨y, hy, dist_le_zero.mp (by simpa using normal_dist (proj y) a)⟩
  have hf : IsCompact (frontier H) :=
    hH.of_isClosed_subset isClosed_frontier (frontier_subset_closure.trans hH.isClosed.closure_eq.subset)
  have incl : frontier K ⊆ P '' frontier H := by
    rw [frontier_eq_closure_inter_closure, hK.isClosed.closure_eq]
    rintro x ⟨hx, hx'⟩
    have a : Normal K x x := ⟨hx, by simp⟩
    have fix : P x = x := dist_le_zero.mp (by simpa using normal_dist (proj x) a)
    exact closure_minimal cover (hf.image lip.continuous).isClosed
      (image_closure_subset_closure_image lip.continuous ⟨x, hx', fix⟩)
  refine (measure_mono incl).trans ?_
  simpa [Cost.measure] using lip.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 1) (frontier H)

end Hull
#print axioms Hull.perimeter_mono
