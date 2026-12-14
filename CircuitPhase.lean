import Synthesis
import Classification
open ConnLean
noncomputable section
namespace Hull.Tensor

lemma valid_bit {m j : ℕ} (b : Bool) :
    Valid m j (if b then 1 else 0) (if b then unitAt m j else 0) := by
  have u := height_large j
  have e := mul_nonneg (unit_range m j).1.le (err_pos m j).le
  cases b <;> simp [Valid,Tracks] <;> constructor <;> linarith

/-- Each row is a vector indexed by the original wires. References in row j+1
    point into row j, so fan-out requires no expansion of the circuit. -/
def wire (C : SLP) (m : ℕ) : ℕ → Fin C.numGates → ℝ
  | 0, _ => 0
  | j+1, k =>
    let v := fun i : Fin k.val => wire C m j ⟨i.val,lt_trans i.isLt k.isLt⟩
    match C.gates k with
    | .zero => 0
    | .one => unitAt m (j+1)
    | .add i l => Op.run (unitAt m j) .add (v i) (v l)
    | .sub i l => Op.run (unitAt m j) .sub (v i) (v l)
    | .mul i l => Op.run (unitAt m j) .mul (v i) (v l)

lemma wire_valid (C : SLP) {m j : ℕ} (hj : j ≤ m) (k : Fin C.numGates) (hk : k.val < j) :
    Valid m j (C.evalWire k.val k.isLt) (wire C m j k) := by
  induction j generalizing k with
  | zero => omega
  | succ j ih =>
    have h : j ≤ m := by omega
    have prev (i : Fin k.val) :=
      ih h (⟨i.val,lt_trans i.isLt k.isLt⟩ : Fin C.numGates) (by simp; omega)
    rw [SLP.evalWire,wire]
    dsimp only
    cases C.gates k with
    | zero => exact valid_bit false
    | one => exact valid_bit true
    | add i l => exact gate h .add (prev i) (prev l)
    | sub i l => exact gate h .sub (prev i) (prev l)
    | mul i l => exact gate h .mul (prev i) (prev l)

def claim (C : SLP) (b : Bool) : ℤ := if b then 2*C.eval-1 else 1-2*C.eval

def phase (C : SLP) (b : Bool) : ℝ :=
  let j := C.numGates
  let m := j+2
  let a := wire C m j C.output
  let d := Op.run (unitAt m j) .add a a
  let s := unitAt m (j+1)
  if b then Op.run s .sub d s else Op.run s .sub s d

theorem phase_valid (C : SLP) (b : Bool) :
    Valid (C.numGates+2) (C.numGates+2) (claim C b) (phase C b) := by
  let j := C.numGates
  let m := j+2
  have hv : Valid m j C.eval (wire C m j C.output) :=
    wire_valid C (by omega) C.output C.output.isLt
  have hd := gate (show j ≤ m by omega) .add hv hv
  have ho : Valid m (j+1) 1 (unitAt m (j+1)) := valid_bit true
  have h : j+1 ≤ m := by omega
  cases b
  · simpa [claim,phase,two_mul,Op.eval,m,j] using gate h .sub ho hd
  · simpa [claim,phase,two_mul,Op.eval,m,j] using gate h .sub hd ho

end Hull.Tensor
#print axioms Hull.Tensor.phase_valid
