import Calibrated
open Set ConnLean
open scoped Classical RealInnerProductSpace ComplexConjugate
noncomputable section
namespace Hull.Tensor
open Calibration

variable {n L : ℕ} {p : Fin n → Block} {A : Type} [Fintype A]

def basis (p : Fin n → Block) (j : Fin n) :=
  (Pi.basisFun ℝ (p j).D).map (WithLp.linearEquiv 2 ℝ ((p j).D → ℝ)).symm

lemma coordinate (j : Fin n) (v : EuclideanSpace ℝ (p j).D) (a : (p j).D) :
    (basis p j).repr v a = v a := by
  rw [basis,Module.Basis.map_repr,LinearEquiv.trans_apply,Pi.basisFun_repr]; rfl

abbrev Rows (A : Type) (p : Fin n → Block) := EqIndex A (fun j => (p j).D)

def system (e : Slots A p → Expansion p L) := equations (forms e) (basis p)

lemma Box.mul {k l : ℕ} {x y : ℂ} (a : Box k x) (b : Box l y) :
    Box (k+l+1) (x*y) :=
  ⟨(a.1.mul b.1).add (a.2.mul b.2).neg,(a.1.mul b.2).add (a.2.mul b.1)⟩

lemma box_single {ι : Type} [DecidableEq ι] (i : ι) {x : ℂ} (hx : Box 0 x) (j : ι) :
    Box 0 ((Pi.single i x : ι → ℂ) j) := by
  by_cases h : j = i
  · simpa [h] using hx
  rw [Pi.single_eq_of_ne h]
  exact ⟨Grid.zero _,Grid.zero _⟩

lemma system_single (e : Slots A p → Expansion p L) (r : Rows A p)
    (i : Slots A p) {x : ℂ} (hx : Box 0 x) : Grid (L+1) (system e r (Pi.single i x)) := by
  let w : Slots A p → ℂ := Pi.single i x
  have hw := box_single i hx
  rcases r with _ | (⟨j,t⟩|⟨a,b⟩)
  · change Grid _ (∑ l, ⟪(e l).a,w l⟫)
    rw [Finset.sum_eq_single i]
    · simp only [w,Pi.single_eq_same,Complex.inner]
      exact (hx.mul ((e i).qa.twisted false)).1.mono (by omega)
    · intro l _ h; simp [w,Pi.single_eq_of_ne h]
    · simp
  · change Grid _ ((basis p j).repr (∑ l, transpose ((e l).c j) (w l)) t)
    rw [coordinate,Finset.sum_eq_single i]
    · rw [show w i = x from Pi.single_eq_same _ _]
      exact ((hx.twisted false).mul ((e i).qc j t)).1.mono (by omega)
    · intro l _ h; simp [w,Pi.single_eq_of_ne h]
    · simp
  cases b
  · exact ((hw (.inl (a,true))).2.add (hw (.inl (a,false))).1.neg).mono (by omega)
  exact (hw (.inl (a,true))).1.mono (by omega)

theorem doubled_grid (e : Slots A p → Expansion p L) (r : Rows A p) (i : Bool × Slots A p) :
    Box (L+1) (doubled (system e r) i) := by
  rcases i with ⟨b,i⟩
  have h : Box (L+1) (Calibration.column (system e r) i) :=
    ⟨system_single e r i (x := 1) ⟨Grid.one _,Grid.zero _⟩,
      system_single e r i (x := Complex.I) ⟨Grid.zero _,Grid.one _⟩⟩
  cases b
  · exact h
  exact h.twisted false

omit [Fintype A] in
lemma rhs_q (C : ℕ) (r : Rows A p) : Gaussian (2*(rhs C r:ℂ)) := by
  rcases r with _ | (⟨j,t⟩|⟨i,b⟩)
  · simp [Gaussian,rhs]; exact ⟨2*C,by push_cast; rfl⟩
  · simp [Gaussian,rhs]
  cases b <;> simp [Gaussian,rhs]

end Hull.Tensor
#print axioms Hull.Tensor.doubled_grid
