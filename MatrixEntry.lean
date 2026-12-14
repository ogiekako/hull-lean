import ProgramRows
open scoped Classical ComplexConjugate RealInnerProductSpace
noncomputable section
namespace Hull.Tensor
open Calibration

variable {n L : ℕ} {p : Fin n → Block} {A K : Type} [Fintype A]

/-- Two extra equations per output. -/
def checkEntry (a : A) (b : Bool) : Ports A K → ℂ
  | .inl (j,s) => if j = a then
      if b then (if s then 1 else 0) else (if s then Complex.I else -1)
    else 0
  | .inr _ => 0

lemma column_a (e : Slots A p → Expansion p L) (i : Slots A p) :
    Calibration.column (system e none) i = (e i).a := by
  have one (x : ℂ) : system e none (Pi.single i x) = ⟪(e i).a,x⟫ := by
    change (∑ j, ⟪(e j).a,(Pi.single i x : Slots A p → ℂ) j⟫) = _
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same]
    · intro j _ h; simp [Pi.single_eq_of_ne h]
    simp
  apply Complex.ext <;> simp [Calibration.column,one,Complex.inner,Complex.mul_re]

lemma column_c (e : Slots A p → Expansion p L) (i : Slots A p) (j : Fin n) (t : (p j).D) :
    Calibration.column (system e (some (.inl ⟨j,t⟩))) i = (e i).c j t := by
  have one (x : ℂ) : system e (some (.inl ⟨j,t⟩)) (Pi.single i x) =
      (conj x * (e i).c j t).re := by
    change (basis p j).repr (∑ l, transpose ((e l).c j) ((Pi.single i x : Slots A p → ℂ) l)) t = _
    rw [coordinate,Finset.sum_eq_single i]
    · rw [Pi.single_eq_same]; rfl
    · intro l _ h; simp [Pi.single_eq_of_ne h]
    simp
  apply Complex.ext <;> simp [Calibration.column,one,Complex.mul_re]

lemma column_check (e : Slots A p → Expansion p L) (i : Slots A p) (a : A) (b : Bool) :
    Calibration.column (system e (some (.inr (a,b)))) i = checkEntry a b i := by
  rcases i with ⟨j,s⟩ | l
  · by_cases h : j = a
    · subst j; cases b <;> cases s <;> apply Complex.ext <;>
        simp [Calibration.column,system,equations,checkEntry]
    · cases b <;> apply Complex.ext <;>
        simp [Calibration.column,system,equations,checkEntry,h,Ne.symm h]
  · cases b <;> apply Complex.ext <;>
      simp [Calibration.column,system,equations,checkEntry]

end Hull.Tensor
#print axioms Hull.Tensor.column_check
