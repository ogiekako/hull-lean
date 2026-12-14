import LimitRoot
open Polynomial Matrix Filter Topology
noncomputable section
namespace Hull.Gap

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def inject (p : ℤ[X]) : Bivar := p.map C

lemma inject_size (p : ℤ[X]) :
    Mass.integer.poly.poly.val (inject p) ≤ Mass.integer.poly.val p := by
  change (∑ i ∈ (inject p).support, Mass.integer.poly.val ((inject p).coeff i)) ≤
    ∑ i ∈ p.support, Mass.integer.val (p.coeff i)
  simp only [inject,coeff_map,Mass.C_val]
  exact Finset.sum_le_sum_of_subset (support_map_subset _ _)

lemma inject_one (p : ℤ[X]) : evalRingHom 1 (inject p) = C (eval 1 p) := by
  simp only [inject,coe_evalRingHom,eval_map]
  rw [← eval₂_at_apply, map_one]

lemma inject_biv (p : ℤ[X]) (u t : ℝ) : biv u t (inject p) = atReal u p := by
  rw [biv,coe_eval₂RingHom,inject,eval₂_map]
  have e : (atReal t).comp C = Int.castRingHom ℝ := by ext; simp [atReal]
  rw [e]; rfl

def pencil (M : Matrix ι ι ℤ[X]) (s : ℕ) : Matrix ι ι Bivar :=
  Matrix.of fun i j => (if i = j then X^s*C X else 0) - inject (M i j)

lemma pencil_ne (M : Matrix ι ι ℤ[X]) (s : ℕ) : (pencil M s).det ≠ 0 := by
  let N := M.map (eval 1)
  have e : (evalRingHom 1).mapMatrix (pencil M s) = N.charmatrix := by
    ext i j : 1
    by_cases h : i = j
    · subst j
      simp only [RingHom.mapMatrix_apply,Matrix.map_apply,pencil,of_apply,ite_true,map_sub,
        inject_one,map_mul,map_pow]
      simp [N]
    simp [RingHom.mapMatrix_apply,pencil,h,inject_one,N,← coe_evalRingHom]
  intro h
  have t := congrArg (evalRingHom 1) h
  rw [RingHom.map_det,e,map_zero] at t
  exact N.charpoly_monic.ne_zero t

lemma pencil_size (M : Matrix ι ι ℤ[X]) (s : ℕ) {K : ℕ}
    (b : ∀ i j, Mass.integer.poly.val (M i j) ≤ K) :
    Mass.integer.poly.poly.val (pencil M s).det ≤
      (Fintype.card ι).factorial * (1+K)^Fintype.card ι := by
  apply Mass.det
  intro i j
  rw [pencil,of_apply,sub_eq_add_neg]
  apply (Mass.add _ _ _).trans
  rw [Mass.neg]
  refine Nat.add_le_add ?_ ((inject_size _).trans (b i j))
  split
  · apply (Mass.mul _ _ _).trans
    rw [Mass.C_val,Mass.X_val,mul_one]
    simpa only [Mass.X_val,one_pow] using Mass.integer.poly.poly.pow X s
  rw [Mass.zero]; omega

lemma pencil_root (M : Matrix ι ι ℤ[X]) (s : ℕ) (u t : ℝ) (v : ι → ℝ) (nz : v ≠ 0)
    (h : ∀ i, ∑ j, atReal u (M i j) * v j = u^s*t*v i) :
    biv u t (pencil M s).det = 0 := by
  rw [RingHom.map_det,← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨v,nz,?_⟩
  funext i
  have e (j) : biv u t (if i = j then X^s*C X else 0) =
      if i = j then u^s*t else 0 := by
    split <;> simp [biv,atReal]; ring
  simp only [mulVec,dotProduct,RingHom.mapMatrix_apply,Matrix.map_apply,pencil,of_apply,
    map_sub,inject_biv,e,sub_mul,Finset.sum_sub_distrib,h,Pi.zero_apply]
  simp

theorem elimination_gap (M : Matrix ι ι ℤ[X]) (s : ℕ) {K : ℕ}
    (b : ∀ i j, Mass.integer.poly.val (M i j) ≤ K)
    {t : ℝ → ℝ} {x : ℝ} (hx : 0 < x) (lim : Tendsto t (𝓝[>] 0) (𝓝 x))
    (h : ∀ u : ℝ, 0 < u → ∃ v : ι → ℝ, v ≠ 0 ∧
      ∀ i, ∑ j, atReal u (M i j) * v j = u^s*t u*v i) :
    1 ≤ (((Fintype.card ι).factorial * (1+K)^Fintype.card ι : ℕ):ℝ) * x := by
  apply le_trans (limit_root (pencil_ne M s) hx lim ?_)
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast pencil_size M s b) hx.le
  intro u hu
  obtain ⟨v,nz,r⟩ := h u hu
  exact pencil_root M s u _ v nz r

end Hull.Gap
#print axioms Hull.Gap.elimination_gap
