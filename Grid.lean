import Schedule
open Set
noncomputable section
namespace Hull.Tensor

abbrev Q : Subfield ℝ := (algebraMap ℚ ℝ).fieldRange

/-- A common denominator for all primitive real coefficients. -/
def base : ℕ := 349^2 * 29^2 * (2^160+1)
lemma base_pos : 1 ≤ base := by unfold base; norm_num

def limit (k : ℕ) := ((2*base:ℕ)^k)
def Grid (k : ℕ) (x : ℝ) :=
  (∃ m : ℤ, x*(base:ℝ)^k = m) ∧ |x| ≤ (limit k:ℝ)

variable {k l : ℕ} {x y : ℝ}

lemma limit_succ (k : ℕ) : (limit (k+1):ℝ) = (limit k:ℝ)*(2*base) := by
  simp [limit,pow_succ]

lemma Grid.zero (k : ℕ) : Grid k 0 := ⟨⟨0,by simp⟩,by simp⟩
lemma Grid.one (k : ℕ) : Grid k 1 := by
  refine ⟨⟨(base:ℤ)^k,by simp⟩,?_⟩
  have h : 1 ≤ limit k := one_le_pow₀ (by have := base_pos; omega)
  simpa using (show (1:ℝ) ≤ limit k by exact_mod_cast h)

lemma Grid.rational (h : Grid k x) : x ∈ Q := by
  obtain ⟨m,hm⟩ := h.1
  have p : (0:ℝ) < base := by exact_mod_cast base_pos
  rw [show x = (m:ℝ)/base^k from (eq_div_iff (by positivity)).mpr hm]
  exact Q.div_mem (by simp) (Q.pow_mem (by simp) _)

lemma Grid.mul (h : Grid k x) (g : Grid l y) : Grid (k+l) (x*y) := by
  obtain ⟨a,ha⟩ := h.1
  obtain ⟨b,hb⟩ := g.1
  constructor
  · refine ⟨a*b,?_⟩
    rw [Int.cast_mul,← ha,← hb,pow_add]; ring
  rw [abs_mul,limit,pow_add,Nat.cast_mul]
  exact mul_le_mul h.2 g.2 (abs_nonneg _) (by positivity)

lemma Grid.mono (h : Grid k x) (le : k ≤ l) : Grid l x := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le le
  simpa using h.mul (Grid.one m)

lemma Grid.neg (h : Grid k x) : Grid k (-x) := by
  obtain ⟨a,ha⟩ := h.1
  exact ⟨⟨-a,by rw [neg_mul,ha,Int.cast_neg]⟩,by rw [abs_neg]; exact h.2⟩

lemma Grid.add (h : Grid k x) (g : Grid k y) : Grid (k+1) (x+y) := by
  obtain ⟨a,ha⟩ := h.1
  obtain ⟨b,hb⟩ := g.1
  constructor
  · exact ⟨(a+b)*base,by rw [pow_succ,← mul_assoc,add_mul,ha,hb]; push_cast; rfl⟩
  rw [limit_succ]
  have t : (1:ℝ) ≤ base := by exact_mod_cast base_pos
  nlinarith [abs_add_le x y,h.2,g.2,show (0:ℝ) ≤ limit k by positivity]

def Box (k : ℕ) (x : ℂ) := Grid k x.re ∧ Grid k x.im

lemma Box.mono {a : ℂ} (h : Box k a) (le : k ≤ l) : Box l a := ⟨h.1.mono le,h.2.mono le⟩

private lemma witness (x : ℝ) (h : x = ↑⌊x⌋) : ∃ m : ℤ, x = m := ⟨_,h⟩

lemma U_grid (i j : I) : Box 1 (U i j) := by
  fin_cases i <;> fin_cases j <;> constructor <;>
    norm_num [U,R,J,Box,Grid,limit,base] <;> apply witness <;> norm_num

lemma seed_grid : Box 1 (z (scale 0)) := by
  constructor <;> norm_num [scale,z,circle,Grid,limit,base] <;> apply witness <;> norm_num

end Hull.Tensor
#print axioms Hull.Tensor.seed_grid
