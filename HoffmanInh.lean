import Penalty

/-!
# Inhomogeneous Hoffman bound for boxed integer systems

For an integer system `A z ≤ c` whose rows contain the unit box rows `z_j ≤ 1`
and `-z_j ≤ 1`, a point `u` that violates every row by at most `ε` is within
`Minh m n S * ε` (coordinatewise) of an exact solution, and if the system has
no real solution at all then `1 ≤ Minh m n S * ε`. Here `m` and `n` are the
numbers of rows and columns of `A`, and `S` bounds the entries of the augmented
matrix `[A | -c]` and its numbers of rows and columns. The constant is
`Minh m n S = 4 * factor m (n+1) S + 1`, and its binary length is polynomial:
`Minh m n S ≤ 2 ^ (8 * (m+1)^2 * (Nat.log 2 S + 1))`.

The proof homogenizes with an extra coordinate (`liftOne`) and applies the
homogeneous bound `Hull.Hoffman.homogeneous` to the augmented matrix.
-/

open Matrix
noncomputable section
namespace Hull.Hoffman

variable {ι κ : Type} [Fintype ι] [Fintype κ] {S : ℕ}
  {A : Matrix ι κ ℤ} {c : ι → ℤ}

/-- The augmented matrix `[A | -c]`; the column `none` carries `-c`. -/
def aug (A : Matrix ι κ ℤ) (c : ι → ℤ) : Matrix ι (Option κ) ℤ :=
  Matrix.of fun i k => match k with
    | none => -c i
    | some j => A i j

/-- Size bounds on the augmented matrix `[A | -c]`. -/
structure InhBounds (A : Matrix ι κ ℤ) (c : ι → ℤ) (S : ℕ) : Prop where
  one : 1 ≤ S
  rows : Fintype.card ι ≤ S
  cols : Fintype.card κ + 1 ≤ S
  entry : ∀ i j, |A i j| ≤ S
  rhs : ∀ i, |c i| ≤ S

/-- The rows of `A z ≤ c` contain the unit box rows `z_j ≤ 1` and `-z_j ≤ 1`. -/
structure Box [DecidableEq κ] (A : Matrix ι κ ℤ) (c : ι → ℤ) : Prop where
  pos : ∀ j, ∃ i, A i = Pi.single j 1 ∧ c i = 1
  neg : ∀ j, ∃ i, A i = -Pi.single j 1 ∧ c i = 1

/-- The inhomogeneous Hoffman constant. -/
def Minh (m n S : ℕ) : ℕ := 4 * factor m (n+1) S + 1

lemma InhBounds.toBounds (b : InhBounds A c S) : Bounds (aug A c) S where
  one := b.one
  rows := b.rows
  cols := by rw [Fintype.card_option]; exact b.cols
  entry i k := by
    cases k with
    | none =>
      simp only [real, aug, map_apply, of_apply, eq_intCast, Int.cast_neg, abs_neg]
      exact_mod_cast b.rhs i
    | some j =>
      simp only [real, aug, map_apply, of_apply, eq_intCast]
      exact_mod_cast b.entry i j

omit [Fintype ι] in
lemma aug_dot (v : Option κ → ℝ) (i : ι) :
    real (aug A c) i ⬝ᵥ v = real A i ⬝ᵥ (fun j => v (some j)) - c i * v none := by
  simp [dotProduct, Fintype.sum_option, real, aug]
  ring

omit [Fintype ι] in
lemma aug_lift (u : κ → ℝ) (i : ι) :
    real (aug A c) i ⬝ᵥ liftOne u = real A i ⬝ᵥ u - c i := by
  rw [aug_dot]
  simp [liftOne]

/-- If the homogeneous repair is small, it yields an exact solution `z` with
    `t • z` close to `u` for some `t` close to `1`. -/
lemma lift_repair (b : InhBounds A c S) (u : κ → ℝ) {ε : ℝ} (he : 0 ≤ ε)
    (err : ∀ i, real A i ⬝ᵥ u - c i ≤ ε)
    (small : 2 * (factor (Fintype.card ι) (Fintype.card κ + 1) S : ℝ) * ε ≤ 1) :
    ∃ (t : ℝ) (z : κ → ℝ), |1 - t| ≤ (factor (Fintype.card ι) (Fintype.card κ + 1) S : ℝ) * ε ∧
      (∀ i, real A i ⬝ᵥ z ≤ c i) ∧
      ∀ j, |u j - t * z j| ≤ (factor (Fintype.card ι) (Fintype.card κ + 1) S : ℝ) * ε := by
  obtain ⟨y,hy,move⟩ := homogeneous b.toBounds (liftOne u) he
    (fun i => by rw [aug_lift]; exact err i)
  rw [Fintype.card_option] at move
  have m0 : |1 - y none| ≤ _ := move none
  have t : 0 < y none := by linarith [(abs_le.mp m0).2]
  refine ⟨y none,(y none)⁻¹ • fun j => y (some j),m0,fun i => ?_,fun j => ?_⟩
  · have h := hy i
    rw [aug_dot] at h
    rw [dotProduct_smul,smul_eq_mul,inv_mul_le_iff₀ t]
    linarith only [h]
  · have h := move (some j)
    simp only [liftOne,Pi.smul_apply,smul_eq_mul,mul_inv_cancel_left₀ t.ne'] at h ⊢
    exact h

omit [Fintype ι] in
lemma single_dot [DecidableEq κ] {i : ι} {j : κ} {s : ℤ} (h : A i = Pi.single j s)
    (z : κ → ℝ) : real A i ⬝ᵥ z = s * z j := by
  have e : real A i = Pi.single j (s:ℝ) := by
    funext k
    simp [real, h, Pi.single_apply]
  rw [e,single_dotProduct]

omit [Fintype ι] in
/-- Any point violating every row by at most `δ` lies in the box of radius `1 + δ`. -/
lemma box_abs [DecidableEq κ] (box : Box A c) (z : κ → ℝ) {δ : ℝ}
    (hz : ∀ i, real A i ⬝ᵥ z - c i ≤ δ) (j : κ) : |z j| ≤ 1 + δ := by
  obtain ⟨p,hp,cp⟩ := box.pos j
  obtain ⟨q,hq,cq⟩ := box.neg j
  have a := hz p
  have d := hz q
  rw [single_dot hp,cp] at a
  rw [single_dot (show A q = Pi.single j (-1) by rw [hq,Pi.single_neg]),cq] at d
  push_cast at a d
  rw [abs_le]
  constructor <;> linarith

/-- Small violation: the repaired point is within `2 * factor * ε`. -/
lemma box_repair [DecidableEq κ] (b : InhBounds A c S) (box : Box A c) (u : κ → ℝ)
    {ε : ℝ} (he : 0 ≤ ε) (err : ∀ i, real A i ⬝ᵥ u - c i ≤ ε)
    (small : 2 * (factor (Fintype.card ι) (Fintype.card κ + 1) S : ℝ) * ε ≤ 1) :
    ∃ z : κ → ℝ, (∀ i, real A i ⬝ᵥ z ≤ c i) ∧
      ∀ j, |u j - z j| ≤ 2 * (factor (Fintype.card ι) (Fintype.card κ + 1) S : ℝ) * ε := by
  obtain ⟨t,z,ht,hz,hd⟩ := lift_repair b u he err small
  refine ⟨z,hz,fun j => ?_⟩
  have r : |z j| ≤ 1 := by
    simpa using box_abs box z (δ:=0) (fun i => by linarith only [hz i]) j
  have w : |t * z j - z j| ≤ |1 - t| := by
    rw [show t * z j - z j = -((1 - t) * z j) by ring,abs_neg,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) r
  have := abs_sub_le (u j) (t * z j) (z j)
  linarith only [this,w,ht,hd j]

lemma minh_cast (m n S : ℕ) : (Minh m n S : ℝ) = 4 * (factor m (n+1) S : ℝ) + 1 := by
  simp [Minh]

/-- Inhomogeneous Hoffman bound, feasible case. -/
theorem inhomogeneous [DecidableEq κ] (b : InhBounds A c S) (box : Box A c)
    (feas : ∃ z : κ → ℝ, ∀ i, real A i ⬝ᵥ z ≤ c i)
    (u : κ → ℝ) {ε : ℝ} (he : 0 ≤ ε) (err : ∀ i, real A i ⬝ᵥ u - c i ≤ ε) :
    ∃ z : κ → ℝ, (∀ i, real A i ⬝ᵥ z ≤ c i) ∧
      ∀ j, |u j - z j| ≤ (Minh (Fintype.card ι) (Fintype.card κ) S : ℝ) * ε := by
  rw [minh_cast]
  have f : (0:ℝ) ≤ factor (Fintype.card ι) (Fintype.card κ + 1) S := by positivity
  by_cases small : 2 * (factor (Fintype.card ι) (Fintype.card κ + 1) S : ℝ) * ε ≤ 1
  · obtain ⟨z,hz,hd⟩ := box_repair b box u he err small
    exact ⟨z,hz,fun j => (hd j).trans (by nlinarith)⟩
  obtain ⟨z,hz⟩ := feas
  refine ⟨z,hz,fun j => ?_⟩
  have a := box_abs box u err j
  have d := box_abs box z (δ:=0) (fun i => by linarith only [hz i]) j
  have := abs_sub (u j) (z j)
  linarith

/-- Inhomogeneous Hoffman bound, infeasible case: every point violates some row
    by at least `1 / Minh`. -/
theorem inhomogeneous_infeasible (b : InhBounds A c S)
    (infeas : ¬ ∃ z : κ → ℝ, ∀ i, real A i ⬝ᵥ z ≤ c i)
    (u : κ → ℝ) (ε : ℝ) (err : ∀ i, real A i ⬝ᵥ u - c i ≤ ε) :
    1 ≤ (Minh (Fintype.card ι) (Fintype.card κ) S : ℝ) * ε := by
  rw [minh_cast]
  have he : 0 ≤ ε := by
    by_contra! h
    exact infeas ⟨u,fun i => by linarith only [err i,h]⟩
  have big : ¬ 2 * (factor (Fintype.card ι) (Fintype.card κ + 1) S : ℝ) * ε ≤ 1 := by
    intro small
    obtain ⟨_,z,_,hz,_⟩ := lift_repair b u he err small
    exact infeas ⟨z,hz⟩
  linarith

lemma growth_le {m n S : ℕ} (hS : 1 ≤ S) (hn : n ≤ S) : growth m n S ≤ 3 * S^(4*m+4) := by
  unfold growth stepBound
  have hP : 1 ≤ S^(4*m+2) := Nat.one_le_pow _ _ hS
  have h1 : n*S ≤ S*S := Nat.mul_le_mul_right _ hn
  have h2 : 1 ≤ S*S := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [show S^(4*m+4) = S*S*S^(4*m+2) by ring]
  nlinarith

lemma factor_le {m n S : ℕ} (hS : 1 ≤ S) (hn : n ≤ S) :
    factor m n S ≤ 3^m * S^((4*m+4)*m) := by
  unfold factor
  rw [pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left (growth_le hS hn) m

/-- The binary length of `Minh m n S` is polynomial in `m` and `log S`. -/
theorem minh_le {m n S : ℕ} (h : n + 1 ≤ S) :
    Minh m n S ≤ 2 ^ (8 * (m+1)^2 * (Nat.log 2 S + 1)) := by
  set L := Nat.log 2 S + 1
  have hS : S ≤ 2^L := (Nat.lt_pow_succ_log_self (by norm_num) S).le
  have g1 : 3^m ≤ 2^(2*m) := by rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) m
  have g2 : S^((4*m+4)*m) ≤ 2^(L*((4*m+4)*m)) := by
    rw [pow_mul 2 L]; exact Nat.pow_le_pow_left hS _
  have F : factor m (n+1) S ≤ 2^(2*m + L*((4*m+4)*m)) := by
    rw [pow_add]; exact (factor_le (by omega) h).trans (Nat.mul_le_mul g1 g2)
  have ex : 3 + (2*m + L*((4*m+4)*m)) ≤ 8 * (m+1)^2 * L := by
    have : 1 ≤ L := by omega
    nlinarith
  calc Minh m n S = 4 * factor m (n+1) S + 1 := rfl
    _ ≤ 2^3 * 2^(2*m + L*((4*m+4)*m)) := by
      have := @Nat.one_le_two_pow (2*m + L*((4*m+4)*m))
      omega
    _ = 2^(3 + (2*m + L*((4*m+4)*m))) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) ex

/-- `minh_le` for the constant of a system satisfying `InhBounds`. -/
theorem InhBounds.minh_le (b : InhBounds A c S) :
    Minh (Fintype.card ι) (Fintype.card κ) S ≤
      2 ^ (8 * (Fintype.card ι + 1)^2 * (Nat.log 2 S + 1)) :=
  Hull.Hoffman.minh_le b.cols

end Hull.Hoffman

#print axioms Hull.Hoffman.inhomogeneous
#print axioms Hull.Hoffman.inhomogeneous_infeasible
#print axioms Hull.Hoffman.InhBounds.minh_le
