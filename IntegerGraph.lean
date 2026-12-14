import PairedGraph
import IntegerSystem
open ConnLean Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace Hull.Hoffman

variable {α ι κ : Type} [Fintype κ] (A : Matrix ι (Option κ) ℤ)
  (B : α → κ → GaussianInt) (K U P : ℕ)

abbrev Address (α ι κ : Type) := Bool × Slot α ι κ
def embed (B : α → κ → GaussianInt) (i : α) (j : κ) := (B i j).toComplex

def scalar (x : ℤ) : GaussianInt := ⟨x,0⟩

lemma scalar_eq (x : ℤ) : (scalar x).toComplex = (x:ℂ) := by
  apply Complex.ext <;> simp [scalar]

def entry : Slot α ι κ → κ → GaussianInt
  | .inl i => B i
  | .inr (.inl (s,k)) => fun j => if j = k then (if s then 1 else -1) else 0
  | .inr (.inr (_,i)) => fun j => scalar (P * A i (some j))

def constant : Slot α ι κ → ℤ
  | .inl _ => 0
  | .inr (.inl _) => K
  | .inr (.inr (s,i)) => P * ((if s then (U:ℤ) else 0) + A i none)

def adjust (r : Address α ι κ) : Address α ι κ → GaussianInt
  | (true,.inr (.inl (s,j))) =>
    let z := entry A B P r.2 j
    let a := if r.1 then z else z.conj
    if s then a else -a
  | _ => 0

def cell (r c : Address α ι κ) : GaussianInt :=
  (if r = c then scalar 2 else 0) - adjust A B P r c

def right (r : Address α ι κ) := scalar (2 * constant A K U P r.2)

omit [Fintype κ] in
lemma entry_spec (i : Slot α ι κ) (j : κ) :
    (entry A B P i j).toComplex = (graph A (embed B) K U P).coeff i j := by
  rcases i with i | (⟨s,k⟩|⟨s,k⟩)
  · rfl
  · cases s <;> by_cases h : j = k <;>
      simp [entry,graph,h,GaussianInt.toComplex_zero,GaussianInt.toComplex_one,GaussianInt.toComplex_neg]
  simp [entry,graph,scalar_eq,real]

omit [Fintype κ] in
lemma right_spec (r : Address α ι κ) :
    (right A K U P r).toComplex = (graph A (embed B) K U P).rhs r := by
  rcases r with ⟨b,i | (⟨s,k⟩|⟨s,k⟩)⟩
  · cases b <;> simp [right,constant,scalar_eq,Graph.rhs,Graph.select,graph]
  · cases b <;> simp [right,constant,scalar_eq,Graph.rhs,Graph.select,graph]
  cases s <;> cases b <;> simp [right,constant,scalar_eq,Graph.rhs,Graph.select,graph,real]

lemma cell_spec (r c : Address α ι κ) :
    (cell A B P r c).toComplex = (graph A (embed B) K U P).matrix r c := by
  have d : (if r = c then scalar 2 else (0:GaussianInt)).toComplex = 2 * Graph.delta r c := by
    by_cases e : r = c <;> simp [e,Graph.delta,scalar_eq,GaussianInt.toComplex_zero]
  rw [cell,GaussianInt.toComplex_sub,d,Graph.matrix]
  congr 1
  simp_rw [← entry_spec A B K U P]
  rcases c with ⟨_|_,i | (⟨s,j⟩|⟨s,j⟩)⟩ <;>
    simp [adjust,Graph.delta,graph,GaussianInt.toComplex_zero]
  cases s <;> cases r.1 <;>
    simp [Graph.select,GaussianInt.toComplex_neg,GaussianInt.toComplex_conj]

end Hull.Hoffman
#print axioms Hull.Hoffman.cell_spec
