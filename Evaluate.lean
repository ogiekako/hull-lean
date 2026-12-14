import LayerCode
open ConnLean
noncomputable section
namespace Hull.Tensor.Local.Trace

def scaleCount (n : ℕ) := warmup (n+2)+n+1
def start (k n : ℕ) := atScale k (scaleCount n)
def scaleReg (k n j : ℕ) := reg (atScale k (warmup (n+2)+j))

def layers (C : SLP) (k t : ℕ) :=
  (List.range t).flatMap fun j =>
    part C (start k C.numGates) j (scaleReg k C.numGates j) C.numGates

lemma layers_succ (C : SLP) (k t : ℕ) : layers C k (t+1) = layers C k t ++
    part C (start k C.numGates) t (scaleReg k C.numGates t) C.numGates := by
  simp [layers,List.range_succ]

lemma layers_length (C : SLP) (k t : ℕ) :
    (layers C k t).length = 7*(t*C.numGates) := by
  induction t with
  | zero => simp [layers]
  | succ t ih =>
    rw [layers_succ,List.length_append,ih,part_length,Nat.succ_mul t,Nat.mul_add]

def setup (C : SLP) (k : ℕ) := scales k (scaleCount C.numGates) ++ layers C k C.numGates

def Scaled (p : Trace) (k n : ℕ) :=
  ∀ j ≤ n+1, p.read (scaleReg k n j) (z (unitAt (n+2) j))

theorem setupStep (p : Trace) (C : SLP) :
    ∃ q, p.Adds (setup C p.n) q ∧ q.Scaled p.n C.numGates ∧
      q.Ready C (C.numGates+2) (start p.n C.numGates) C.numGates := by
  let n := C.numGates
  let k := start p.n n
  obtain ⟨r,h,v⟩ := scalesStep p (scaleCount n)
  have pos : r.n = k := by rw [h.length,scales_length]; unfold k start atScale; omega
  have sc : r.Scaled p.n n := fun j hj => v _ (by unfold scaleCount; omega)
  have aux (t : ℕ) (ht : t ≤ n) :
      ∃ q, r.Adds (layers C p.n t) q ∧ q.Ready C (n+2) k t := by
    induction t with
    | zero => exact ⟨r,Adds.nil r,fun i hi => by omega⟩
    | succ t ih =>
      obtain ⟨u,g,b⟩ := ih (by omega)
      have e : u.n = cursor k n t 0 := by rw [g.length,layers_length,pos]; rfl
      obtain ⟨q,f,w⟩ := layerStep (by omega) e (g.keep (sc t (by omega))) b
      rw [layers_succ]
      exact ⟨q,g.trans f,w⟩
  obtain ⟨q,g,b⟩ := aux n le_rfl
  exact ⟨q,h.trans g,fun j hj => g.keep (sc j hj),b⟩

def finishAt (k n : ℕ) := start k n + 7*(n*n)

lemma setup_length (C : SLP) (k : ℕ) :
    k + (setup C k).length = finishAt k C.numGates := by
  rw [setup,List.length_append,scales_length,layers_length]
  unfold finishAt start atScale
  omega

end Hull.Tensor.Local.Trace
#print axioms Hull.Tensor.Local.Trace.setupStep
