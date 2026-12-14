import Anchor
import SeparationTM
open ConnLean Schoenflies
noncomputable section
namespace Hull.Difference

/-- A row tests one rational linear functional on a difference of points. -/
abbrev Row := ℕ × ℕ × ℚ × ℚ × ℚ
abbrev Clause := List (List Row)
abbrev Data := List Clause × List (ℕ × ℕ) × ℚ
abbrev encR := encProd encNat (encProd encNat (encProd encRat (encProd encRat encRat)))
abbrev encClause := encList (encList encR)
abbrev encData := encProd (encList encClause) (encProd (encList (encProd encNat encNat)) encRat)

def holds (w : ℕ → Plane) (a : Row) : Prop :=
  a.2.2.1 * (w a.1 0 - w a.2.1 0) + a.2.2.2.1 * (w a.1 1 - w a.2.1 1) ≤ (a.2.2.2.2 : ℝ)

def sat (w : ℕ → Plane) (c : Clause) := ∃ l ∈ c, ∀ r ∈ l, holds w r
def all (w : ℕ → Plane) (l : List Clause) := ∀ c ∈ l, sat w c
def price (w : ℕ → Plane) (e : ℕ × ℕ) := ‖w e.1 - w e.2‖
def yes (d : Data) := 0 ≤ d.2.2 ∧ ∃ w : ℕ → Plane,
  (∀ i, Walk.Box d.2.2 (w i)) ∧ all w d.1 ∧ (d.2.1.map (price w)).sum ≤ d.2.2

def problem : Problem := ⟨Data,encData,yes⟩

def shift (d : ℚ) (x : Plane) (a : ℚ × ℚ) : ℂ :=
  ⟨d * x 0 + a.1,d * x 1 + a.2⟩

def test (d : ℚ) (i j : ℕ) (a b : ℚ × ℚ) (u v : ℚ) : Row :=
  (i,j,d*u,d*v,u*(b.1-a.1)+v*(b.2-a.2))

lemma test_iff (w : ℕ → Plane) (d : ℚ) (i j : ℕ) (a b : ℚ × ℚ) (u v : ℚ) :
    holds w (test d i j a b u v) ↔
      cdot ⟨u,v⟩ (shift d (w i) a) ≤ cdot ⟨u,v⟩ (shift d (w j) b) := by
  simp only [holds,test,shift,cdot,Rat.cast_mul,Rat.cast_add,Rat.cast_sub]
  constructor <;> intro h <;> linarith

def below (i j : ℕ) (a b : ℚ × ℚ) :=
  [test 1 i j a b 1 0,test 1 j i b a 1 0,test 1 i j a b 0 1]

lemma below_iff (w : ℕ → Plane) (i j : ℕ) (a b : ℚ × ℚ) :
    (∀ r ∈ below i j a b, holds w r) ↔
      Walk.Below (complexToPlane (shift 1 (w i) a)) (complexToPlane (shift 1 (w j) b)) := by
  simp [below,test_iff,cdot,Walk.Below,complexToPlane,shift]
  exact ⟨fun h => ⟨le_antisymm h.1 h.2.1,h.2.2⟩,fun h => ⟨h.1.le,h.1.ge,h.2⟩⟩

def anchor (i : ℕ) := 3*i
def top (i : ℕ) := 3*i+1
def bot (i : ℕ) := 3*i+2

abbrev count (d : ConnInstance) := Fintype.card (Index d)
def T (d : ConnInstance) (w : ℕ → Plane) (i : Fin d.n) := w (anchor i.val)
def P (d : ConnInstance) (w : ℕ → Plane) : Walk.ChainOf d := fun i => w (top i.val)
def Q (d : ConnInstance) (w : ℕ → Plane) : Walk.ChainOf d := fun i => w (bot i.val)

end Hull.Difference
#print axioms Hull.Difference.below_iff
