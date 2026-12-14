import GateTM
open scoped ComplexConjugate
noncomputable section
namespace Hull.Tensor.Local

abbrev Pair := Fin 2
abbrev Three := Fin 3
abbrev Mixed := I × I

/-- Each register stores the displacement from 1. -/
def disp (u : ℂ) : Pair → ℝ := ![u.re - 1,u.im]
def data (a b : ℝ) : Mixed → ℝ := fun ij => X a ij.1 * X b ij.2

def dot {α : Type} [Fintype α] (c : α → ℂ) (x : α → ℝ) := ∑ i, c i * x i

def first (i : I) : Pair → ℂ := ![U i 0,U i 1]
def last (i : I) : Pair → ℂ := ![U i 2,U i 3]

lemma row_split (a : ℝ) (i : I) : row i (X a) =
    dot (first i) (disp (z a)) + dot (last i) (disp (aux a)) := by
  simp [row,dot,first,last,disp,X,Fin.sum_univ_succ]; ring

lemma dot_zero {α : Type} [Fintype α] (x : α → ℝ) : dot 0 x = 0 := by simp [dot]

lemma twist_dot (s : Bool) (c : Pair → ℂ) (x : Pair → ℝ) :
    dot (twist s ∘ c) x = twist s (dot c x) := by
  cases s <;> simp [dot,twist]

/-- The inputs are two earlier registers. The last three fields are local. -/
structure Line where
  a : ℂ
  x : Pair → ℂ
  y : Pair → ℂ
  h : Pair → ℂ
  g : Pair → ℂ
  t : Mixed → ℂ

def Line.eval (f : Line) (a b : ℝ) :=
  f.a + dot f.x (disp (z a)) + dot f.y (disp (z b)) +
    dot f.h (disp (aux a)) + dot f.g (disp (aux b)) + dot f.t (data a b)

def left (i : Three) : Line := ⟨1,first (pick i),0,last (pick i),0,0⟩
def right (i : Three) : Line := ⟨1,0,first (pick i),0,last (pick i),0⟩
def mixed : Index → Line
  | (i,j,s) => ⟨1,first i,twist s ∘ first j,last i,twist s ∘ last j,coeff (i,j,s)⟩

lemma left_eval (a b : ℝ) (i : Three) : (left i).eval a b = G a (pick i) := by
  simp only [Line.eval,left,G,row_split,dot_zero,add_zero,add_assoc]

lemma right_eval (a b : ℝ) (i : Three) : (right i).eval a b = G b (pick i) := by
  simp only [Line.eval,right,G,row_split,dot_zero,add_zero,add_assoc]

lemma mixed_eval (a b : ℝ) (k : Index) :
    (mixed k).eval a b = form (X a) (X b) (data a b) k := by
  obtain ⟨i,j,s⟩ := k
  have t (x y : ℂ) : twist s (x+y) = twist s x + twist s y := by
    cases s <;> simp [twist]
  simp only [mixed,Line.eval,form,row_split,twist_dot,t]
  unfold dot
  abel

inductive Mode | unit | seed | helper | product
  deriving DecidableEq, Fintype

def result (m : Mode) (a b : ℝ) := match m with
  | .unit => (1 : ℂ)
  | .seed => z (scale 0)
  | .helper => aux a
  | .product => z a * z b

def output : Mode → Line
  | .unit => ⟨1,0,0,0,0,0⟩
  | .seed => ⟨z (scale 0),0,0,0,0,0⟩
  | .helper => left 0
  | .product => mixed (2,2,true)

lemma output_eval (m : Mode) (a b : ℝ) : (output m).eval a b = result m a b := by
  cases m
  · simp [output,Line.eval,result,dot_zero]
  · simp [output,Line.eval,result,dot_zero]
  · rw [output,left_eval,G_values]; rfl
  · rw [output,mixed_eval]
    unfold data
    rw [form_product]
    change G a 2 * G b 2 = _
    rw [G_values,G_values]; rfl

end Hull.Tensor.Local
#print axioms Hull.Tensor.Local.output_eval
