import ScaleCode
open ConnLean
noncomputable section
namespace Hull.Tensor.Local.Trace
open SLPInput

def zeroCode (k : ℕ) (s : Source) := opCode k .copy (reg 0) (reg 0) s

def rawCode (k : ℕ) (s : Source) (src : ℕ → Source) (g : RawSLPGate) :=
  let x := src (args g).1
  let y := src (args g).2
  selectGate (zeroCode k s) (opCode k .copy s s s)
    (opCode k .add x y s) (opCode k .sub x y s) (opCode k .mul x y s) g

variable {p : Trace} {j m : ℕ} {s : Source}

lemma writeZero (hj : j ≤ m) (hs : p.read s (z (unitAt m j))) :
    ∃ q, p.Adds (zeroCode p.n s) q ∧ q.read (reg (p.n+7)) (z 0) := by
  have h0 : Valid m j 0 0 := valid_bit false
  simpa only [zeroCode,Op.run,mix,mul_zero,zero_mul,zero_div] using
    opStep hj .copy p.zero p.zero hs h0 h0

lemma writeWire (C : SLP) (hj : j ≤ m) (hs : p.read s (z (unitAt m j)))
    (src : ℕ → Source) (v : ∀ i : Fin C.numGates, i.val < j →
      p.read (src i.val) (z (wire C m j i)))
    (i : Fin C.numGates) (hi : i.val ≤ j) :
    ∃ q, p.Adds (rawCode p.n s src (readGate C i.val)) q ∧
      q.read (reg (p.n+7)) (z (wire C m (j+1) i)) := by
  have arg (l : Fin i.val) (r : Fin i.val) (op : Op) :=
    opStep hj op (v ⟨l.val,lt_trans l.isLt i.isLt⟩ (lt_of_lt_of_le l.isLt hi))
      (v ⟨r.val,lt_trans r.isLt i.isLt⟩ (lt_of_lt_of_le r.isLt hi)) hs
      (wire_valid C hj _ (lt_of_lt_of_le l.isLt hi))
      (wire_valid C hj _ (lt_of_lt_of_le r.isLt hi))
  rw [readGate_eq,wire]
  cases C.gates i with
  | zero => exact writeZero hj hs
  | one =>
    have h1 : Valid m j 1 (unitAt m j) := valid_bit true
    rw [unit_step]
    exact opStep hj .copy hs hs hs h1 h1
  | add l r => exact arg l r .add
  | sub l r => exact arg l r .sub
  | mul l r => exact arg l r .mul

def previous (k n j i : ℕ) := reg (k+7*((j-1)*n+i+1))
def cursor (k n j i : ℕ) := k+7*(j*n+i)

def writeAt (C : SLP) (k j : ℕ) (s : Source) (i : ℕ) :=
  let a := cursor k C.numGates j i
  if i ≤ j then rawCode a s (previous k C.numGates j) (readGate C i) else zeroCode a s

lemma writeAt_length (C : SLP) (k j : ℕ) (s : Source) (i : ℕ) :
    (writeAt C k j s i).length = 7 := by
  unfold writeAt
  dsimp only
  split
  · generalize readGate C i = g; cases g <;> rfl
  rfl

end Hull.Tensor.Local.Trace
#print axioms Hull.Tensor.Local.Trace.writeWire
