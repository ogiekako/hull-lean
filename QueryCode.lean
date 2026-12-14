import Evaluate
open ConnLean
noncomputable section
namespace Hull.Tensor.Local.Trace
open SLPInput

def subtract (k : ℕ) (b : Bool) (x s : Source) :=
  if b then opCode k .sub x s s else opCode k .sub s x s

def finish (C : SLP) (b : Bool) (k : ℕ) :=
  let n := C.numGates
  let i := finishAt k n
  let x := previous (start k n) n n C.output.val
  opCode i .add x x (scaleReg k n n) ++
    subtract (i+7) b (reg (i+7)) (scaleReg k n (n+1))

def oneCode (k : ℕ) (q : Query) := setup q.1 k ++ finish q.1 q.2 k
def cost (q : Query) := finishAt 0 q.1.numGates + 14

lemma one_length (k : ℕ) (q : Query) : (oneCode k q).length = cost q := by
  have h : (finish q.1 q.2 k).length = 14 := by
    unfold finish subtract; dsimp only; split <;> rfl
  rw [oneCode,List.length_append,h]
  have e := setup_length q.1 k
  unfold cost finishAt start atScale at *
  omega

theorem queryStep (p : Trace) (q : Query) :
    ∃ r, p.Adds (oneCode p.n q) r ∧ r.read (reg (p.n+cost q)) (z (phase q.1 q.2)) := by
  rcases q with ⟨C,b⟩
  let n := C.numGates
  let m := n+2
  obtain ⟨u,h,s,w⟩ := setupStep p C
  have pos := h.length.trans (setup_length C p.n)
  have v := w C.output C.output.isLt
  have hn : n ≤ m := by unfold m; omega
  have hn' : n+1 ≤ m := by unfold m; omega
  have a := wire_valid C hn C.output C.output.isLt
  obtain ⟨t,f,d⟩ := opStep hn .add v v (s n (by unfold n; omega)) a a
  have hd := gate hn .add a a
  have ho : Valid m (n+1) 1 (unitAt m (n+1)) := valid_bit true
  have e : t.n = finishAt p.n n+7 := by rw [f.length,pos]; rfl
  have endPos : p.n+cost (C,b) = t.n+7 := by
    rw [e]
    unfold n cost finishAt start atScale
    dsimp only
    omega
  have z1 := f.keep (s (n+1) le_rfl)
  rw [pos] at f d
  rw [endPos]
  cases b
  · obtain ⟨r,g,o⟩ := opStep hn' .sub z1 d z1 ho hd
    rw [e] at g
    exact ⟨r,h.trans (f.trans g),o⟩
  obtain ⟨r,g,o⟩ := opStep hn' .sub d z1 z1 hd ho
  rw [e] at g
  exact ⟨r,h.trans (f.trans g),o⟩

end Hull.Tensor.Local.Trace
#print axioms Hull.Tensor.Local.Trace.queryStep
