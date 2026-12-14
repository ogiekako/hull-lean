import ProjectedBudget
import MotionCompact

open ConnLean Schoenflies Set MeasureTheory
noncomputable section
namespace Hull

/-- Projections of a centered sum of segments. Only inclusion of the signed sums is needed. -/
def HasGenerators {ι : Type} [Fintype ι] (K : Set Plane) (w : ι → Plane) :=
  ∀ s : ι → ℝ, (∀ i, |s i| = 1) → (∑ i, s i • w i) ∈ K

variable {ι : Type} [Fintype ι] {K V : Set Plane} {w : ι → Plane}

def rotated (f : PlaneRigidMotion) : Plane →ₗ[ℝ] Plane :=
  { toFun := f.rotApply, map_add' := f.rotApply_add, map_smul' := f.rotApply_smul }

lemma generator_support (h : HasGenerators K w) (f : PlaneRigidMotion) (l : Plane →L[ℝ] ℝ) :
    ∃ x ∈ f.apply '' K, l x = l f.trans + ∑ i, |l (f.rotApply (w i))| := by
  let s (i : ι) : ℝ := if 0 ≤ l (f.rotApply (w i)) then 1 else -1
  refine ⟨_,⟨_,h s (fun i => by unfold s; split <;> simp),rfl⟩,?_⟩
  change l (rotated f _ + _) = _
  rw [map_sum,map_add,map_sum,add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,map_smul,smul_eq_mul]
  change s i * l (f.rotApply (w i)) = _
  unfold s
  split
  · rw [one_mul,abs_of_nonneg (by assumption)]
  · rw [neg_one_mul,abs_of_neg (by linarith)]

lemma span_pair (h : HasGenerators K w) (f g : PlaneRigidMotion) (l : Plane →L[ℝ] ℝ) :
    ∃ a ∈ f.apply '' K ∪ g.apply '' K, ∃ b ∈ f.apply '' K ∪ g.apply '' K,
      |l (g.trans-f.trans)| + (∑ i, |l (f.rotApply (w i))|) +
        (∑ i, |l (g.rotApply (w i))|) ≤ l a - l b := by
  rw [map_sub]
  rcases le_total (l f.trans) (l g.trans) with u|u
  · obtain ⟨a,ha,ea⟩ := generator_support h g l
    obtain ⟨b,hb,eb⟩ := generator_support h f (-l)
    simp only [neg_apply,abs_neg] at eb
    exact ⟨a,Or.inr ha,b,Or.inl hb,by rw [abs_of_nonneg (sub_nonneg.mpr u)]; linarith⟩
  · obtain ⟨a,ha,ea⟩ := generator_support h f l
    obtain ⟨b,hb,eb⟩ := generator_support h g (-l)
    simp only [neg_apply,abs_neg] at eb
    exact ⟨a,Or.inl ha,b,Or.inr hb,by rw [abs_of_nonpos (sub_nonpos.mpr u)]; linarith⟩

theorem pair_lower (hv : V.Finite) (hn : (interior (convexHull ℝ V)).Nonempty)
    (h : HasGenerators K w) {f g : PlaneRigidMotion}
    (hf : f.apply '' K ⊆ convexHull ℝ V) (hg : g.apply '' K ⊆ convexHull ℝ V) :
    ENNReal.ofReal (2 * ‖g.trans-f.trans‖ + 4 * ∑ i, ‖w i‖) ≤
      Cost.perimeter.measure (convexHull ℝ V) := by
  let z : Unit ⊕ (ι ⊕ ι) → Plane :=
    Sum.elim (fun _ => (2:ℝ) • (g.trans-f.trans))
      (Sum.elim (fun i => (2:ℝ) • f.rotApply (w i)) (fun i => (2:ℝ) • g.rotApply (w i)))
  have eq : (∑ i, ‖z i‖) = 2 * ‖g.trans-f.trans‖ + 4 * ∑ i, ‖w i‖ := by
    simp [z,Fintype.sum_sum_type,norm_smul,PlaneRigidMotion.norm_rotApply,← Finset.mul_sum]
    ring
  rw [← eq]
  apply projected_budget hv hn
  intro l
  obtain ⟨a,ha,b,hb,e⟩ := span_pair h f g l
  refine ⟨a,union_subset hf hg ha,b,union_subset hf hg hb,?_⟩
  simp only [z,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,
    map_smul,smul_eq_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),← Finset.mul_sum]
  linarith

end Hull
#print axioms Hull.pair_lower
