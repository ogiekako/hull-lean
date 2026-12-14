import RootGap
open Polynomial Filter Topology
noncomputable section
namespace Hull.Gap

abbrev Bivar := Polynomial ℤ[X]
def biv (u t : ℝ) : Bivar →+* ℝ := eval₂RingHom (atReal t) u

lemma real_cont (p : ℤ[X]) : Continuous fun x => atReal x p := by
  simp only [atReal,coe_eval₂RingHom,eval₂_eq_sum,sum_def]
  fun_prop

lemma biv_cont (p : Bivar) : Continuous fun x : ℝ × ℝ => biv x.1 x.2 p := by
  simp only [biv,coe_eval₂RingHom,eval₂_eq_sum,sum_def]
  apply continuous_finsetSum
  intro i _
  exact ((real_cont _).comp continuous_snd).mul (continuous_fst.pow _)

/-- Cancel the perturbation parameter before taking the limit, even when
    specializing the original polynomial at zero would give the zero polynomial. -/
theorem limit_root {p : Bivar} (hp : p ≠ 0) {t : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (lim : Tendsto t (𝓝[>] 0) (𝓝 x))
    (root : ∀ u, 0 < u → biv u (t u) p = 0) :
    1 ≤ (Mass.integer.poly.poly.val p:ℝ) * x := by
  obtain ⟨q,nz,le,zero⟩ := strip Mass.integer.poly hp
  have h : Tendsto (fun u => biv u (t u) q) (𝓝[>] 0) (𝓝 (biv 0 x q)) :=
    ((biv_cont q).tendsto (0,x)).comp (tendsto_nhdsWithin_of_tendsto_nhds
      tendsto_id |>.prodMk_nhds lim)
  have e : biv 0 x q = 0 := by
    apply tendsto_nhds_unique h
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    have a : 0 < u := hu
    exact (zero _ u a.ne' (root u a)).symm
  rw [biv,coe_eval₂RingHom,eval₂_at_zero] at e
  apply (root_gap nz hx e).trans
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Mass.integer.poly.coeff q 0).trans le) hx.le

end Hull.Gap
#print axioms Hull.Gap.limit_root
