import MatrixEntry
open ConnLean
open scoped Classical ComplexConjugate
noncomputable section
namespace Hull.Tensor.Local
open Calibration

abbrev Var (A : Type) (n : ℕ) := Ports A (Option (Σ j : Fin (n*4), Row (decode j).2))
abbrev Eqn (A : Type) (n : ℕ) := EqIndex A (fun j : Fin (n*4) => Col (decode j).2)

variable {A : Type} {n : ℕ} (c : Fin n → Cmd) (out : A → Source)

def offset : Var A n → ℂ
  | .inr (some ⟨i,r⟩) => (line (c (decode i).1).mode (decode i).2 r).a
  | _ => 1

def coef (j : Fin (n*4)) (t : Col (decode j).2) : Var A n → ℂ
  | .inl (i,true) => route readCol (out i) (decode j).1.val (decode j).2 t
  | .inr (some ⟨i,r⟩) =>
    entry (c (decode i).1) (decode i).1.val (decode i).2 r (decode j).1.val (decode j).2 t
  | _ => 0

def raw : Eqn A n → Var A n → ℂ
  | none => offset c
  | some (.inl ⟨j,t⟩) => coef c out j t
  | some (.inr (i,b)) => checkEntry i b

def coeff (r : Eqn A n) (k : Bool × Var A n) : ℂ :=
  if k.1 then conj (raw c out r k.2) else raw c out r k.2

variable [Fintype A] {a b : Fin n → ℝ} {c}

lemma raw_eq (h : Runs c a b) (r : Eqn A n) (i : Var A n) :
    raw c out r i = Calibration.column (system (h.matrix out) r) i := by
  rcases r with _ | (⟨j,t⟩|⟨x,s⟩)
  · refine Eq.trans ?_ (column_a (h.matrix out) i).symm
    rcases i with ⟨x,s⟩|(_|⟨j,t⟩)
    · cases s <;> rfl
    · rfl
    · rfl
  · refine Eq.trans ?_ (column_c (h.matrix out) i j t).symm
    rcases i with ⟨x,s⟩|(_|⟨l,u⟩)
    · cases s <;> rfl
    · rfl
    · rfl
  exact (column_check (h.matrix out) i x s).symm

variable {r s : ℕ} (f : Fin r ≃ Eqn A n) (g : Fin s ≃ Bool × Var A n)

def emit (c : Fin n → Cmd) (out : A → Source) : IntCBP :=
  let B := allowance (Fintype.card A) (n*4) 9
  packWith f g (coeff c out) (fun r => 2*(rhs B r : ℂ)) (2*B) 10

theorem Runs.emit_spec (h : Runs c a b) {q : A → SLP × Bool}
    (ok : ∀ i, fetch (wires c a b) (out i) = z (query q i)) :
    (emit f g c out).short (entryBits (Fintype.card A) (n*4) 9) ∧
    ((emit f g c out).yes ↔ ∀ i, (PosSLP.Accepted (q i).1 ↔ (q i).2 = true)) := by
  have eq : coeff c out = fun r => doubled (system (h.matrix out) r) := by
    funext r k
    unfold coeff
    erw [raw_eq out h]
    rfl
  unfold emit
  rw [eq]
  have u := integer_at (p:=h.layout) (N:=n*4) (L:=9) (e:=h.matrix out) q f g (h.calibrated out ok) le_rfl
  exact u

end Hull.Tensor.Local
#print axioms Hull.Tensor.Local.Runs.emit_spec
