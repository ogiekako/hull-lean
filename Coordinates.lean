import Algebra
import Indexed
open ConnLean Schoenflies Schoenflies.Plane
open scoped RealInnerProductSpace
namespace Hull.QF
variable {n : ℕ}

structure Point (n : ℕ) where
  x : Term n
  y : Term n

namespace Point
noncomputable def ev (p : Point n) (u : Fin n → ℝ) := Plane.mk (p.x.ev u) (p.y.ev u)

instance : Sub (Point n) := ⟨fun a b => ⟨a.x - b.x,a.y - b.y⟩⟩
def equal (p q : Point n) := (p.x.eq q.x).and (p.y.eq q.y)
def cross (p q : Point n) := p.x*q.y - p.y*q.x
def dot (p q : Point n) := p.x*q.x + p.y*q.y
def between (z a b : Point n) :=
  ((cross (b-a) (z-a)).eq 0).and ((dot (z-a) (z-b)).le 0)

variable (p q z : Point n) (u : Fin n → ℝ)
@[simp] lemma ev_sub : (p-q).ev u = p.ev u - q.ev u := by
  change Plane.mk (Term.ev (p.x-q.x) u) (Term.ev (p.y-q.y) u) = _
  ext i; fin_cases i <;> simp [ev]
@[simp] lemma equal_eval : (p.equal q).eval u ↔ p.ev u = q.ev u := by
  simp only [equal,and_eval,Term.eq_eval]
  constructor
  · rintro ⟨hx,hy⟩; simp [ev,hx,hy]
  · intro h; exact ⟨congrArg (fun x : Plane => x 0) h,congrArg (fun x : Plane => x 1) h⟩
@[simp] lemma cross_eval : (p.cross q).ev u = det (p.ev u) (q.ev u) := by
  simp [cross,ev,det]
@[simp] lemma dot_eval : (p.dot q).ev u = ⟪p.ev u,q.ev u⟫ := by
  simp [dot,ev,Plane.inner_eq]

lemma segment_test (a b x : Plane) :
    det (b-a) (x-a) = 0 ∧ ⟪x-a,x-b⟫ ≤ 0 ↔ x ∈ segment ℝ a b := by
  by_cases h : b = a
  · subst b
    rw [real_inner_self_eq_norm_sq]
    simp [det, sq_nonpos_iff,sub_eq_zero]
  have hn := sub_ne_zero.mpr h
  have coord (t : ℝ) (he : x-a = t • (b-a)) : ⟪x-a,x-b⟫ ≤ 0 ↔ t ∈ Set.Icc (0:ℝ) 1 := by
    have eq : x-b = (t-1) • (b-a) := by rw [sub_smul,one_smul,← he]; abel
    rw [he,eq,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,← mul_assoc,
      Set.mem_Icc]
    have hpos : 0 < ‖b-a‖^2 := by positivity
    constructor
    · intro hh; have := nonpos_of_mul_nonpos_left hh hpos; constructor <;> nlinarith
    · rintro ⟨h₁,h₂⟩; exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith) hpos.le
  rw [segment_eq_image' ℝ]
  constructor
  · rintro ⟨hd,hi⟩
    obtain ⟨t,ht⟩ := exists_smul_eq_of_det_eq_zero hn hd
    exact ⟨t,(coord t ht).mp hi, by dsimp; rw [← ht]; abel⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨by simp, (coord t (by simp)).mpr ht⟩

@[simp] lemma between_eval : (z.between p q).eval u ↔ z.ev u ∈ segment ℝ (p.ev u) (q.ev u) := by
  simp only [between,and_eval,Term.eq_eval,Term.le_eval,Term.ev_zero,cross_eval,dot_eval,
    ev_sub, segment_test]

def cost (c : Cost) (o p q : Point n) (d : Term n) : QFFormula n :=
  match c with
  | .perimeter => ((0 : Term n).le d).and ((d*d).eq ((p-q).dot (p-q)))
  | .area =>
    let a := cross (p-o) (q-o)
    ((0 : Term n).le d).and (((d+d).eq a).or ((d+d).eq (-a)))

@[simp] lemma cost_eval (c : Cost) (o : Point n) (d : Term n) :
    (cost c o p q d).eval u ↔ ChargeTest c (o.ev u) (p.ev u) (q.ev u) (d.ev u) := by
  cases c
  · simp only [cost,and_eval,or_eval,Term.le_eval,Term.eq_eval,Term.ev_zero,Term.ev_add,
      Term.ev_neg,cross_eval,ev_sub,ChargeTest]
    cases le_total 0 (det (p.ev u-o.ev u) (q.ev u-o.ev u)) with
    | inl h => rw [abs_of_nonneg h]; constructor; · rintro ⟨_,h'|h'⟩ <;> linarith
               · intro h'; exact ⟨by linarith, Or.inl (by linarith)⟩
    | inr h => rw [abs_of_nonpos h]; constructor; · rintro ⟨_,h'|h'⟩ <;> linarith
               · intro h'; exact ⟨by linarith, Or.inr (by linarith)⟩
  · simp only [cost,ChargeTest,LengthTest,and_eval,Term.le_eval,Term.eq_eval,Term.ev_zero,Term.ev_mul,
      dot_eval,ev_sub,Plane.inner_eq,PiLp.sub_apply,pow_two]

end Point
end Hull.QF
