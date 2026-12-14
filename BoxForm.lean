import Eliminate
open scoped Classical
noncomputable section
namespace Hull.Gap

variable {ι : Type} [Fintype ι]
abbrev Point (ι : Type) := ι → ℝ
abbrev Power (ι : Type) := ι → ℕ

def deg (a : Power ι) := ∑ i, a i
def mon (a : Power ι) (x : Point ι) := ∏ i, x i ^ a i
def spike (i : ι) (k : ℕ) : Power ι := fun j => if j = i then k else 0

lemma deg_add (a b : Power ι) : deg (a+b) = deg a + deg b := by
  simp [deg,Finset.sum_add_distrib]

lemma mon_add (a b : Power ι) (x : Point ι) : mon (a+b) x = mon a x * mon b x := by
  simp [mon,pow_add,Finset.prod_mul_distrib]

lemma deg_spike (i : ι) (k : ℕ) : deg (spike i k) = k := by simp [deg,spike]

lemma mon_spike (i : ι) (k : ℕ) (x : Point ι) : mon (spike i k) x = x i ^ k := by
  rw [mon,Finset.prod_eq_single i]
  · simp [spike]
  · intro j _ h; simp [spike,h]
  simp

lemma deg_ge (a : Power ι) (i : ι) : a i ≤ deg a :=
  Finset.single_le_sum (f:=a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)

omit [Fintype ι] in
lemma remove (a : Power ι) (i : ι) (k : ℕ) (h : k ≤ a i) :
    a - spike i k + spike i k = a := by
  funext j
  by_cases e : j = i
  · subst j; simp [spike,Nat.sub_add_cancel h]
  simp [spike,e]

/-- An integer polynomial with simultaneous degree and coefficient bounds. -/
inductive Form (d : ℕ) : ℕ → (Point ι → ℝ) → Prop
  | term (a : Power ι) (c : ℤ) {b : ℕ} (hd : deg a ≤ d) (hc : c.natAbs ≤ b) :
      Form d b (fun x => c * mon a x)
  | add {b u v : ℕ} {f g : Point ι → ℝ} (hf : Form d u f) (hg : Form d v g) (h : u+v ≤ b) :
      Form d b (fun x => f x + g x)

namespace Form
variable {d b e c : ℕ} {f g : Point ι → ℝ}

lemma mono (h : Form d b f) (hd : d ≤ e) (hb : b ≤ c) : Form e c f := by
  induction h generalizing c with
  | term a z h u => exact term a z (h.trans hd) (u.trans hb)
  | add _ _ t i j => exact add (i le_rfl) (j le_rfl) (t.trans hb)

lemma changeFun (h : Form d b f) (t : ∀ x, f x = g x) : Form d b g := (funext t) ▸ h

lemma mul_term (h : Form d b f) (a : Power ι) (z : ℤ) (ha : deg a ≤ e) (hz : z.natAbs ≤ c) :
    Form (d+e) (b*c) (fun x => f x * (z * mon a x)) := by
  induction h with
  | term p w hp hw =>
    apply (term (p+a) (w*z) (by rw [deg_add]; omega)
      (by rw [Int.natAbs_mul]; exact Nat.mul_le_mul hw hz)).changeFun
    intro x; rw [mon_add,Int.cast_mul]; ring
  | add _ _ t i j =>
    apply (add i j (by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ t)).changeFun
    intro x; ring

lemma mul (h : Form d b f) (k : Form e c g) :
    Form (d+e) (b*c) (fun x => f x * g x) := by
  induction k with
  | term a z ha hz => exact h.mul_term a z ha hz
  | add _ _ t i j =>
    apply (add i j (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ t)).changeFun
    intro x; ring

lemma continuous (h : Form d b f) : Continuous f := by
  induction h with
  | term => unfold mon; fun_prop
  | add _ _ _ i j => exact i.add j

end Form
end Hull.Gap
#print axioms Hull.Gap.Form.mul
