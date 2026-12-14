import CutBound
open ConnLean Schoenflies
noncomputable section
namespace Hull.Difference

abbrev Links := List (ℕ × ℕ)

def meets (n : ℕ) (l : List Row) (es : Links) (t : ℚ) := ∃ v : Fin n → Plane,
  (∀ i, Walk.Box t (v i)) ∧ (∀ r ∈ l, holds (full v) r) ∧
  (es.map (price (full v))).sum ≤ t

variable {n : ℕ} {t : ℚ}

lemma scaled_le (ht : 0 ≤ t) (a : ℝ) :
    (t.den:ℝ)⁻¹ * a ≤ t ↔ a ≤ t.num.natAbs := by
  have h : (0:ℝ) < t.den := by exact_mod_cast t.den_pos
  rw [Rat.cast_def,inv_mul_eq_div,div_le_div_iff_of_pos_right h]
  have u : (t.num:ℝ) = t.num.natAbs := by
    rw [← Int.cast_natCast (R:=ℝ),Int.natCast_natAbs,abs_of_nonneg (Rat.num_nonneg.mpr ht)]
  rw [u]

lemma scale_box (ht : 0 ≤ t) (x : Axis n → ℝ) :
    (∀ i, Walk.Box t (point (shrink t.den x) i)) ↔ ∀ j, |x j| ≤ t.num.natAbs := by
  have h : (0:ℝ) < t.den := by exact_mod_cast t.den_pos
  rw [Prod.forall]
  refine forall_congr' fun i => forall_congr' fun k => ?_
  rw [show point (shrink t.den x) i k = _ from at_axis (shrink t.den x) (i,k),
    shrink,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr h),scaled_le ht]

lemma scale_price (ht : 0 ≤ t) (x : Axis n → ℝ) (es : Links) :
    (es.map (price (full (point (shrink t.den x))))).sum ≤ t ↔
      Hoffman.price (Hoffman.embed (edges es)) x ≤ t.num.natAbs := by
  have c := Hoffman.price_cost (B:=Hoffman.embed (edges (n:=n) es))
    (by norm_num : (0:ℝ) ≤ 2) (fun i j => segment_bound (es.get i) j)
  have h : (0:ℝ) < t.den := by exact_mod_cast t.den_pos
  rw [← edges_price,shrink,c.scale _ (inv_pos.mpr h),scaled_le ht]

lemma scale_system (ht : 0 ≤ t) (n : ℕ) (l : List Row) (es : Links) :
    meets n l es t ↔ ∃ x,
      (∀ i, Hoffman.affine (system n t.den t.num.natAbs l) x i ≤ 0) ∧
        Hoffman.price (Hoffman.embed (edges es)) x ≤ t.num.natAbs := by
  have onto : Function.Surjective (fun x : Axis n → ℝ => point (shrink t.den x)) := by
    intro v
    obtain ⟨x,rfl⟩ := surj_point v
    have h : (0:ℝ) < t.den := by exact_mod_cast t.den_pos
    exact ⟨(t.den:ℝ) • x,by simp [shrink,inv_smul_smul₀ h.ne']⟩
  rw [meets,onto.exists]
  apply exists_congr
  intro x
  rw [scale_box ht,scale_price ht,system_iff t.den_pos]
  tauto

abbrev Key (n : ℕ) (l : List Row) (es : Links) :=
  Hoffman.Address (Fin es.length) (TestId n l.length) (Axis n)

variable {q : ℕ}

def compile (n : ℕ) (l : List Row) (es : Links) (t : ℚ) (e : Fin q ≃ Key n l es) : IntCBP :=
  Hoffman.produce (system n t.den t.num.natAbs l) (edges es)
    (height n t.den t.num.natAbs l) t.num.natAbs e

theorem compile_iff (ht : 0 ≤ t) (n : ℕ) (l : List Row) (es : Links)
    (e : Fin q ≃ Key n l es) : (compile n l es t e).yes ↔ meets n l es t := by
  rw [scale_system ht,compile]
  apply Hoffman.produce_iff (bounds ..)
  · intro i j
    apply (segment_bound (es.get i) j).trans
    exact_mod_cast (show 2 ≤ height n t.den t.num.natAbs l by unfold height; omega)
  intro x h j
  apply ((system_iff t.den_pos _ _ x).mp h).2 j |>.trans
  exact_mod_cast (show t.num.natAbs ≤ height n t.den t.num.natAbs l by unfold height; omega)

end Hull.Difference
#print axioms Hull.Difference.compile_iff
