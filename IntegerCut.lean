import PointColumns
open ConnLean Schoenflies Matrix
noncomputable section
namespace Hull.Difference
variable {n : ℕ}

def cutX (a b c : ℚ) : ℤ := a.num * b.den * c.den
def cutRhs (D : ℕ) (a b c : ℚ) : ℤ := -(c.num * a.den * b.den * D)

def inequality (D : ℕ) (r : Row) : Option (Axis n) → ℤ :=
  let (u,v,a,b,c) := r
  fun
  | none => cutRhs D a b c
  | some j => cutX a b c * diff (u,v) 0 j + cutX b a c * diff (u,v) 1 j

lemma clear_cut (a b c : ℚ) {D : ℕ} (hd : 0 < D) (x y : ℝ) :
    (cutRhs D a b c : ℝ) + ((cutX a b c : ℝ)*x + (cutX b a c : ℝ)*y) ≤ 0 ↔
      a * ((D:ℝ)⁻¹*x) + b * ((D:ℝ)⁻¹*y) ≤ (c:ℝ) := by
  have ha := a.den_pos
  have hb := b.den_pos
  have hc := c.den_pos
  conv_rhs => rw [← sub_nonpos (b:=(c:ℝ)),← mul_le_mul_iff_right₀
    (show (0:ℝ) < a.den * b.den * c.den * (D:ℝ) by positivity),mul_zero]
  suffices (a.den * b.den * c.den * (D:ℝ)) *
      (a * ((D:ℝ)⁻¹*x) + b * ((D:ℝ)⁻¹*y) - c) =
      (cutRhs D a b c : ℝ) + ((cutX a b c : ℝ)*x + (cutX b a c : ℝ)*y) by
    rw [this]
  simp only [cutRhs,cutX,Int.cast_neg,Int.cast_mul,Int.cast_natCast,Rat.cast_def]
  field_simp
  ring

def shrink (D : ℕ) (x : Axis n → ℝ) := (D:ℝ)⁻¹ • x

lemma shrink_full (D : ℕ) (x : Axis n → ℝ) (i : ℕ) (k : Fin 2) :
    full (point (shrink D x)) i k = (D:ℝ)⁻¹ * full (point x) i k := by
  unfold full
  split
  next h =>
    exact (at_axis (shrink D x) (⟨i,h⟩,k)).trans
      (congrArg ((D:ℝ)⁻¹ * ·) (at_axis x (⟨i,h⟩,k)).symm)
  simp

lemma inequality_iff {D : ℕ} (hd : 0 < D) (r : Row) (x : Axis n → ℝ) :
    (inequality (n:=n) D r none : ℝ) + ∑ j, (inequality D r (some j) : ℝ) * x j ≤ 0 ↔
    holds (full (point (shrink D x))) r := by
  rcases r with ⟨u,v,a,b,c⟩
  simp only [inequality,Int.cast_add,Int.cast_mul,add_mul,mul_assoc,Finset.sum_add_distrib,
    ← Finset.mul_sum,diff_sum,holds,shrink_full,← mul_sub]
  exact clear_cut a b c hd _ _

abbrev TestId (n m : ℕ) := Fin m ⊕ (Bool × Axis n)

def boxRow (T : ℕ) (s : Bool) (k : Axis n) : Option (Axis n) → ℤ
  | none => -(T:ℤ)
  | some j => if j = k then (if s then 1 else -1) else 0

def system (n D T : ℕ) (l : List Row) : Matrix (TestId n l.length) (Option (Axis n)) ℤ :=
  Matrix.of (Sum.elim (fun i => inequality D (l.get i)) (fun p => boxRow T p.1 p.2))

lemma system_iff {D : ℕ} (hd : 0 < D) (T : ℕ) (l : List Row) (x : Axis n → ℝ) :
    (∀ i, Hoffman.affine (system n D T l) x i ≤ 0) ↔
    (∀ r ∈ l, holds (full (point (shrink D x))) r) ∧ ∀ j, |x j| ≤ T := by
  rw [Sum.forall,List.forall_mem_iff_get]
  simp only [Hoffman.affine_expand,Hoffman.real,Matrix.map_apply,Int.coe_castRingHom,
    system,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr,inequality_iff hd]
  apply and_congr_right
  intro _
  simp [Prod.forall,Bool.forall_bool,boxRow,abs_le,forall_and]
  grind

end Hull.Difference
#print axioms Hull.Difference.system_iff
