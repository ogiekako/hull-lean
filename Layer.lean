import Scale
noncomputable section
namespace Hull.Tensor

def unitAt (m j : ℕ) := scale (warmup m+j)

lemma unit_step (m j : ℕ) : unitAt m (j+1) = mix (unitAt m j) (unitAt m j) := by
  rw [unitAt,← Nat.add_assoc,scale]; rfl

lemma unit_range (m j : ℕ) : 0 < unitAt m j ∧ unitAt m j ≤ scale (warmup m) :=
  ⟨(scale_range _).1,scale_le (Nat.le_add_right _ _)⟩

lemma err_pos (m j : ℕ) : 0 < err m j := by
  have := height_large m
  have := (scale_range (warmup m)).1
  unfold err; positivity

lemma err_step (m j : ℕ) :
    nextError (height m) (unitAt m j) (err m j) ≤ err m (j+1) := by
  have hh := height_large m
  have sp := (scale_range (warmup m)).1
  have eq : err m (j+1) = 8*height m*err m j := by unfold err; rw [pow_succ]; ring
  have h : 8192*height m^3*unitAt m j ≤ err m j := by
    unfold err
    rw [mul_assoc ((8*height m)^j) 8192, mul_assoc ((8*height m)^j)]
    apply le_trans _ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith)))
    exact mul_le_mul_of_nonneg_left (unit_range _ _).2 (by positivity)
  rw [eq,nextError]
  nlinarith [err_pos m j]

lemma unit_small (m j : ℕ) : 8*height m*unitAt m j ≤ 1/2^60 := by
  have hh := height_large m
  have b : 8*height m ≤ 8192*height m^3 := by
    nlinarith [le_self_pow₀ (by linarith : 1 ≤ height m) (by decide : (3:ℕ) ≠ 0)]
  apply le_trans _ (err_bound (Nat.zero_le m))
  simp only [err,pow_zero,one_mul]
  exact mul_le_mul b (unit_range _ _).2 (unit_range _ _).1.le (by positivity)

lemma stage {m j : ℕ} (hj : j ≤ m) : Stage (height m) (unitAt m j) (err m j) :=
  ⟨by linarith [height_large m],(unit_range m j).1,by linarith [unit_small m j],
    (err_pos m j).le,by linarith [err_bound hj]⟩

inductive Op | add | sub | mul | copy

def Op.eval : Op → ℤ → ℤ → ℤ
  | .add, a,b => a+b
  | .sub, a,b => a-b
  | .mul, a,b => a*b
  | .copy, a,_ => a

def Op.run (s : ℝ) : Op → ℝ → ℝ → ℝ
  | .add, a,b => mix (plus a b) s
  | .sub, a,b => mix (plus a (-b)) s
  | .mul, a,b => mix a b
  | .copy, a,_ => mix a s

def Valid (m j : ℕ) (x : ℤ) (a : ℝ) :=
  |(x:ℝ)| ≤ height j ∧ Tracks (unitAt m j) (err m j) a x

lemma gate {m j : ℕ} {x y : ℤ} {a b : ℝ} (hj : j ≤ m) (op : Op)
    (ha : Valid m j x a) (hb : Valid m j y b) :
    Valid m (j+1) (op.eval x y) (op.run (unitAt m j) a b) := by
  have H := height_large j
  have h := stage hj
  have hx := ha.1.trans (height_mono hj)
  have hy := hb.1.trans (height_mono hj)
  constructor
  · rw [height_succ]
    cases op <;> simp only [Op.eval,Int.cast_add,Int.cast_sub,Int.cast_mul,abs_mul]
    · nlinarith [ha.1,hb.1,abs_add_le (x:ℝ) (y:ℝ)]
    · nlinarith [ha.1,hb.1,abs_sub (x:ℝ) (y:ℝ)]
    · rw [sq]; exact mul_le_mul ha.1 hb.1 (abs_nonneg _) (by linarith)
    · nlinarith [ha.1]
  · apply le_trans _ (mul_le_mul_of_nonneg_left (err_step m j) (unit_range m (j+1)).1.le)
    rw [unit_step]
    cases op <;> simp only [Op.run,Op.eval,Int.cast_add,Int.cast_sub,Int.cast_mul]
    · exact h.add ha.2 hb.2 hx hy
    · exact h.sub ha.2 hb.2 hx hy
    · exact h.mul ha.2 hb.2 hx hy
    · exact h.copy ha.2 hx

end Hull.Tensor
#print axioms Hull.Tensor.gate
