import Classification

open ConnLean
namespace Hull
namespace QF

variable {n : ℕ}

def mulMon (a b : SparseMonomial n) : SparseMonomial n :=
  ⟨a.coeff*b.coeff, fun i => a.exps i + b.exps i⟩

def mulPoly (p q : SparsePoly n) : SparsePoly n :=
  p.flatMap fun a => q.map (mulMon a)

lemma mul_eval (p q : SparsePoly n) (x : Fin n → ℝ) :
    SparsePoly.eval (mulPoly p q) x = SparsePoly.eval p x * SparsePoly.eval q x := by
  have hh (a b : SparseMonomial n) : (mulMon a b).eval x = a.eval x * b.eval x := by
    simp only [mulMon,SparseMonomial.eval,Int.cast_mul,pow_add,Finset.prod_mul_distrib]
    ring
  unfold SparsePoly.eval mulPoly
  induction p with
  | nil => simp
  | cons a p ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
      ih,add_mul]
    congr 1
    clear ih
    induction q with
    | nil => simp
    | cons b q ihq =>
      simp only [List.map_cons,List.sum_cons,mul_add,hh]
      rw [ihq]

def lit (z : ℤ) : SparsePoly n := [⟨z,fun _ => 0⟩]

@[simp] lemma lit_eval (z : ℤ) (x : Fin n → ℝ) :
    SparsePoly.eval (lit z) x = z := by simp [lit,SparsePoly.eval,SparseMonomial.eval]

/-- Clear denominators locally at each comparison. -/
structure Term (n : ℕ) where
  p : SparsePoly n
  d : ℕ
  pos : 0 < d

namespace Term

noncomputable def ev (a : Term n) (x : Fin n → ℝ) := SparsePoly.eval a.p x / (a.d : ℝ)

def rat (q : ℚ) : Term n := ⟨lit q.num,q.den,q.den_pos⟩
def var (i : Fin n) : Term n := ⟨[⟨1,fun j => if j=i then 1 else 0⟩],1,by decide⟩

instance : Zero (Term n) := ⟨rat 0⟩
instance : One (Term n) := ⟨rat 1⟩
instance : Neg (Term n) := ⟨fun a => ⟨mulPoly (lit (-1)) a.p,a.d,a.pos⟩⟩
instance : Mul (Term n) :=
  ⟨fun a b => ⟨mulPoly a.p b.p,a.d*b.d,Nat.mul_pos a.pos b.pos⟩⟩
instance : Add (Term n) := ⟨fun a b =>
  ⟨mulPoly (lit b.d) a.p ++ mulPoly (lit a.d) b.p,a.d*b.d,Nat.mul_pos a.pos b.pos⟩⟩
instance : Sub (Term n) := ⟨fun a b => a + -b⟩

variable (a b : Term n) (x : Fin n → ℝ)

@[simp] lemma ev_rat (q : ℚ) : (rat q).ev x = q := by simp [ev,rat,Rat.cast_def]
@[simp] lemma ev_zero : (0 : Term n).ev x = 0 := by change (rat 0).ev x = _; simp
@[simp] lemma ev_one : (1 : Term n).ev x = 1 := by change (rat 1).ev x = _; simp
@[simp] lemma ev_var (i : Fin n) : (var i).ev x = x i := by
  simp [var,ev,SparsePoly.eval,SparseMonomial.eval,pow_ite]
@[simp] lemma ev_neg : (-a).ev x = -a.ev x := by
  change SparsePoly.eval (mulPoly (lit (-1)) a.p) x / (a.d : ℝ) = _
  simp [mul_eval,ev,neg_div]
@[simp] lemma ev_mul : (a*b).ev x = a.ev x * b.ev x := by
  change SparsePoly.eval (mulPoly a.p b.p) x / ((a.d*b.d : ℕ) : ℝ) = _
  simp only [ev,mul_eval,Nat.cast_mul,div_mul_div_comm]
@[simp] lemma ev_add : (a+b).ev x = a.ev x + b.ev x := by
  have happ (p q : SparsePoly n) : SparsePoly.eval (p++q) x =
      SparsePoly.eval p x + SparsePoly.eval q x := by simp [SparsePoly.eval]
  change SparsePoly.eval (mulPoly (lit b.d) a.p ++ mulPoly (lit a.d) b.p) x /
    ((a.d*b.d : ℕ) : ℝ) = _
  simp only [happ,mul_eval,lit_eval,Int.cast_natCast,Nat.cast_mul,ev]
  have ha : (a.d : ℝ) ≠ 0 := by exact_mod_cast a.pos.ne'
  have hb : (b.d : ℝ) ≠ 0 := by exact_mod_cast b.pos.ne'
  field_simp
@[simp] lemma ev_sub : (a-b).ev x = a.ev x - b.ev x := by
  change (a + -b).ev x = _
  simp [sub_eq_add_neg]

def eq (a b : Term n) : QFFormula n := .atom (.eqZero (a-b).p)
def le (a b : Term n) : QFFormula n := .atom (.geZero (b-a).p)

@[simp] lemma eq_eval : (eq a b).eval x ↔ a.ev x = b.ev x := by
  change SparsePoly.eval (a-b).p x = 0 ↔ _
  conv_rhs => rw [← sub_eq_zero]
  rw [← ev_sub, ev, div_eq_zero_iff]
  simp [show ((a-b).d : ℝ) ≠ 0 by exact_mod_cast (a-b).pos.ne']
@[simp] lemma le_eval : (le a b).eval x ↔ a.ev x ≤ b.ev x := by
  change 0 ≤ SparsePoly.eval (b-a).p x ↔ _
  conv_rhs => rw [← sub_nonneg]
  rw [← ev_sub, ev, le_div_iff₀ (by exact_mod_cast (b-a).pos),zero_mul]

end Term
variable {α : Type}
def all (l : List α) (f : α → QFFormula n) : QFFormula n :=
  l.foldr (fun a p => .and (f a) p) (.const true)

@[simp] lemma all_eval (l : List α) (f : α → QFFormula n) (x : Fin n → ℝ) :
    (all l f).eval x ↔ ∀ i ∈ l, (f i).eval x := by
  induction l with
  | nil => simp [all,QFFormula.eval]
  | cons a l ih =>
    change ((f a).eval x ∧ (all l f).eval x) ↔ _
    simp [ih]

class Listed (α : Type) where
  elems : List α
  complete : ∀ a, a ∈ elems

instance (m : ℕ) : Listed (Fin m) := ⟨List.finRange m, by simp⟩

def every [Listed α] (f : α → QFFormula n) :=
  all Listed.elems f
def someOf [Listed α] (f : α → QFFormula n) :=
  (every fun i => (f i).not).not

@[simp] lemma every_eval [Listed α] (f : α → QFFormula n) (x : Fin n → ℝ) :
    (every f).eval x ↔ ∀ i, (f i).eval x := by simp [every,Listed.complete]
@[simp] lemma and_eval (p q : QFFormula n) (x : Fin n → ℝ) :
    (p.and q).eval x ↔ p.eval x ∧ q.eval x := Iff.rfl
@[simp] lemma or_eval (p q : QFFormula n) (x : Fin n → ℝ) :
    (p.or q).eval x ↔ p.eval x ∨ q.eval x := Iff.rfl
@[simp] lemma not_eval (p : QFFormula n) (x : Fin n → ℝ) :
    p.not.eval x ↔ ¬ p.eval x := Iff.rfl
@[simp] lemma some_eval [Listed α] (f : α → QFFormula n) (x : Fin n → ℝ) :
    (someOf f).eval x ↔ ∃ i, (f i).eval x := by simp [someOf]

/-- The final budget sums variables, all with denominator one. -/
def total {m : ℕ} (f : Fin m → Term n) : Term n :=
  ⟨(List.finRange m).flatMap (fun i => (f i).p),1,by decide⟩
lemma total_eval {m : ℕ} (f : Fin m → Term n) (h : ∀ i, (f i).d = 1) (x : Fin n → ℝ) :
    (total f).ev x = ∑ i, (f i).ev x := by
  have hl (l : List (Fin m)) :
      SparsePoly.eval (l.flatMap fun i => (f i).p) x =
      (l.map fun i => (f i).ev x).sum := by
    induction l with
    | nil => simp [SparsePoly.eval]
    | cons a l ih =>
      simp only [SparsePoly.eval, List.flatMap_cons,List.map_append,List.sum_append,
        List.map_cons,List.sum_cons] at ih ⊢
      rw [ih]
      simp [Term.ev,h,SparsePoly.eval]
  change SparsePoly.eval ((List.finRange m).flatMap fun i => (f i).p) x / ((1:ℕ) : ℝ) = _
  rw [hl,← List.ofFn_eq_map,List.sum_ofFn,Nat.cast_one,div_one]

end QF
end Hull
