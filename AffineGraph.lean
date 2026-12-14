import Charges
import ComplexRows
open scoped ComplexConjugate Classical
noncomputable section
namespace Hull.Hoffman
open Calibration

variable {α κ : Type} [Fintype α] [Fintype κ]

/-- Real parameters with complex-valued affine observations. -/
structure Graph (α κ : Type) where
  coeff : α → κ → ℂ
  bias : α → ℂ
  plus : κ → α
  minus : κ → α

namespace Graph

variable (G : Graph α κ)

def eval (x : κ → ℝ) (i : α) := G.bias i + ∑ j, G.coeff i j * (x j : ℂ)

def Anchored := ∀ x j, G.eval x (G.plus j) - G.eval x (G.minus j) = 2 * (x j : ℂ)

def select (s : Bool) (v : ℂ) := if s then v else conj v

def delta (a b : Bool × α) : ℂ := if a = b then 1 else 0

def matrix (r c : Bool × α) :=
  2 * delta r c - ∑ j, select r.1 (G.coeff r.2 j) *
    (delta (true,G.plus j) c - delta (true,G.minus j) c)

def rhs (r : Bool × α) := 2 * select r.1 (G.bias r.2)

def read (v : Bool × α → ℂ) (j : κ) := (v (true,G.plus j) - v (true,G.minus j))/2

lemma row (v : Bool × α → ℂ) (r : Bool × α) :
    (∑ c, G.matrix r c * v c = G.rhs r) ↔
    v r = select r.1 (G.bias r.2) + ∑ j, select r.1 (G.coeff r.2 j) * G.read v j := by
  have d (a : Bool × α) : ∑ c, delta a c * v c = v a := by simp [delta]
  simp only [matrix,sub_mul,Finset.sum_sub_distrib,Finset.sum_mul]
  simp_rw [mul_assoc (2:ℂ)]
  rw [← Finset.mul_sum,d,Finset.sum_comm]
  have e (j : κ) : (∑ c, select r.1 (G.coeff r.2 j) *
      (delta (true,G.plus j) c - delta (true,G.minus j) c) * v c) =
      2 * (select r.1 (G.coeff r.2 j) * G.read v j) := by
    simp only [mul_assoc,sub_mul,← Finset.mul_sum,Finset.sum_sub_distrib,d,read]
    ring
  simp_rw [e]
  rw [← Finset.mul_sum,rhs,← mul_sub,mul_right_inj' (by norm_num : (2:ℂ) ≠ 0),
    sub_eq_iff_eq_add]

lemma solve (a : G.Anchored) (x : κ → ℝ) (r : Bool × α) :
    ∑ c, G.matrix r c * pair (G.eval x) c = G.rhs r := by
  have e (j) : G.read (pair (G.eval x)) j = (x j : ℂ) := by
    simp only [read,pair,ite_true,a x j]
    ring
  rw [row]
  rcases r with ⟨_|_,i⟩ <;> simp [pair,eval,select,e]

lemma recover (v : Bool × α → ℂ) (h : ∀ r, ∑ c, G.matrix r c * v c = G.rhs r) :
    G.eval (fun j => (G.read v j).re) = average v := by
  funext i
  rw [average,(G.row _ _).mp (h (true,i)),(G.row _ _).mp (h (false,i))]
  simp only [eval,select,ite_true,Bool.false_eq_true,ite_false,map_add,map_sum,map_mul,
    starRingEnd_self_apply,add_add_add_comm (G.bias i),← Finset.sum_add_distrib,add_div,
    Finset.sum_div]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro j _
    rw [Complex.re_eq_add_conj]
    ring

theorem iff_budget (a : G.Anchored) (T : ℝ) :
    (∃ x, (∑ i, ‖G.eval x i‖) ≤ T) ↔
    ∃ v : Bool × α → ℂ, (∀ r, ∑ c, G.matrix r c * v c = G.rhs r) ∧
      (∑ c, ‖v c‖) ≤ 2*T := by
  constructor
  · rintro ⟨x,h⟩
    refine ⟨pair (G.eval x),G.solve a x,?_⟩
    exact pair_budget h
  rintro ⟨v,h,t⟩
  refine ⟨fun j => (G.read v j).re,?_⟩
  rw [G.recover v h]
  exact average_budget t

end Graph
end Hull.Hoffman
#print axioms Hull.Hoffman.Graph.iff_budget
