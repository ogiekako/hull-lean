import CoeffMass
open Polynomial
noncomputable section
namespace Hull.Gap

variable {R : Type} [CommRing R]

lemma Mass.shift (m : Mass R) (p q : R[X]) (k : ℕ)
    (h : ∀ i, p.coeff i = q.coeff (i+k)) : m.poly.val p ≤ m.poly.val q := by
  change (∑ i ∈ p.support, m.val (p.coeff i)) ≤ ∑ j ∈ q.support, m.val (q.coeff j)
  rw [Finset.sum_congr rfl (g:=fun i => m.val (q.coeff (i+k))) (fun i _ => by rw [h])]
  have inj : Set.InjOn (fun i : ℕ => i+k) ↑p.support :=
    fun _ _ _ _ e => Nat.add_right_cancel e
  rw [← Finset.sum_image (f:=fun j => m.val (q.coeff j)) inj]
  apply Finset.sum_le_sum_of_subset
  intro j hj
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
  exact mem_support_iff.mpr (by rw [← h]; exact mem_support_iff.mp hi)

lemma strip (m : Mass R) {p : R[X]} (hp : p ≠ 0) :
    ∃ q : R[X], q.coeff 0 ≠ 0 ∧ m.poly.val q ≤ m.poly.val p ∧
      ∀ (f : R →+* ℝ) (x : ℝ), x ≠ 0 → eval₂ f x p = 0 → eval₂ f x q = 0 := by
  obtain ⟨q,e,nz⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  simp only [map_zero,sub_zero,X_dvd_iff] at nz e
  refine ⟨q,nz,m.shift _ _ (rootMultiplicity 0 p) ?_,?_⟩
  · intro i
    conv => rhs; arg 1; rw [e,mul_comm]
    exact (coeff_mul_X_pow _ _ _).symm
  intro f x hx h
  rw [e,eval₂_mul,eval₂_pow,eval₂_X] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hx)

def atReal (x : ℝ) : ℤ[X] →+* ℝ := eval₂RingHom (Int.castRingHom ℝ) x

lemma value_bound (p : ℤ[X]) {x : ℝ} (hx : |x| ≤ 1) :
    |atReal x p| ≤ (Mass.integer.poly.val p : ℝ) := by
  change |eval₂ (Int.castRingHom ℝ) x p| ≤ ((∑ i ∈ p.support, (p.coeff i).natAbs : ℕ):ℝ)
  rw [eval₂_eq_sum,sum_def,Nat.cast_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul,abs_pow,Int.coe_castRingHom,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) hx)

theorem root_gap {p : ℤ[X]} (hp : p ≠ 0) {x : ℝ} (hx : 0 < x) (h : atReal x p = 0) :
    1 ≤ (Mass.integer.poly.val p:ℝ) * x := by
  obtain ⟨q,nz,le,root⟩ := strip Mass.integer hp
  have eq : atReal x q = 0 := root _ x hx.ne' h
  have a : (1:ℝ) ≤ |(q.coeff 0:ℝ)| := by exact_mod_cast Int.one_le_abs nz
  have t : (1:ℝ) ≤ Mass.integer.poly.val p := by
    have e : 1 ≤ (q.coeff 0).natAbs := Int.natAbs_pos.mpr nz
    exact_mod_cast (e.trans (Mass.integer.coeff q 0)).trans le
  rcases le_total 1 x with u|u
  · exact one_le_mul_of_one_le_of_one_le t u
  have z := congrArg (atReal x) (divX_mul_X_add q)
  rw [map_add,map_mul,eq] at z
  have w : atReal x q.divX * x = -(q.coeff 0:ℝ) := by
    apply eq_neg_of_add_eq_zero_left
    simpa [atReal] using z
  have d := Mass.integer.shift q.divX q 1 (fun _ => coeff_divX)
  have b := value_bound q.divX (by rwa [abs_of_pos hx] : |x| ≤ 1)
  rw [← abs_neg,← w,abs_mul,abs_of_pos hx] at a
  exact a.trans (mul_le_mul_of_nonneg_right
    (b.trans (by exact_mod_cast d.trans le)) hx.le)

end Hull.Gap
#print axioms Hull.Gap.root_gap
