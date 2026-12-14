import Coordinates
open ConnLean Schoenflies
namespace Hull.QF

variable {n : ℕ}

def Point.int (z : GaussianInt) : Point n :=
  ⟨.rat z.re, .rat z.im⟩

def Point.mul (p q : Point n) : Point n :=
  ⟨p.x*q.x-p.y*q.y,p.y*q.x+p.x*q.y⟩
def Point.add (p q : Point n) : Point n := ⟨p.x+q.x,p.y+q.y⟩
def Point.scale (k : ℕ) (p : Point n) : Point n := ⟨Term.rat k*p.x,Term.rat k*p.y⟩

def side (A B : IntTriangle) (R T S U : Point n) (k : Fin 3) : QFFormula n :=
  let normal := (Point.mul ⟨0,-1⟩ R).mul (.int (A.sideVec k))
  every fun j : Fin 3 =>
    (normal.dot (T.add (R.mul (.int (A.v k))))).le
      (normal.dot (U.add (S.mul (.int (B.v j)))))

noncomputable def Point.z (p : Point n) (u : Fin n → ℝ) := planeToComplex (p.ev u)

@[simp] lemma mul_z (p q : Point n) (u : Fin n → ℝ) :
    (p.mul q).z u = p.z u * q.z u := by
  apply Complex.ext <;> simp [Point.z,Point.ev,Point.mul,add_comm]

@[simp] lemma add_z (p q : Point n) (u : Fin n → ℝ) :
    (p.add q).z u = p.z u + q.z u := by
  apply Complex.ext <;> simp [Point.z,Point.ev,Point.add]

@[simp] lemma int_z (v : GaussianInt) (u : Fin n → ℝ) :
    (Point.int v).z u = v.toComplex := by
  apply Complex.ext <;> simp [Point.z,Point.ev,Point.int]

lemma dot_z (p q : Point n) (u : Fin n → ℝ) :
    (p.dot q).ev u = cdot (p.z u) (q.z u) := by simp [Point.dot,cdot,Point.z,Point.ev]

lemma side_eval (A B : IntTriangle) (R T S U : Point n) (k : Fin 3) (u : Fin n → ℝ) :
    (side A B R T S U k).eval u ↔ SideSeparates A (T.z u) (R.z u) k B (U.z u) (S.z u) := by
  have h : (Point.mk 0 (-1)).z u = -Complex.I := by
    apply Complex.ext <;> simp [Point.z,Point.ev]
  simp only [side,every_eval,Term.le_eval,dot_z,mul_z,add_z,int_z,h,SideSeparates,placePt]

def separate (d : ConnInstance) (R T : Fin d.n → Point n) : QFFormula n :=
  let t := fun i => (T i).scale (commonDenom d)
  every fun i => every fun j => if i = j then .const true else
    all ((normalizeConn d).pieces i).triangles fun A =>
    all ((normalizeConn d).pieces j).triangles fun B =>
      .or (someOf (side A B (R i) (t i) (R j) (t j)))
          (someOf (side B A (R j) (t j) (R i) (t i)))

lemma separate_eval (d : ConnInstance) (R T : Fin d.n → Point n) (u : Fin n → ℝ)
    (m : Moves d) (hr : ∀ i, (R i).ev u = (m i).rot) (ht : ∀ i, (T i).ev u = (m i).trans) :
    (separate d R T).eval u ↔
      Separated (normalizeConn d) (rigidMotionsToPlacement (scaled d m)) := by
  have sc (i) : ((T i).scale (commonDenom d)).ev u = (scaled d m i).trans := by
    simp only [scaled, ← ht]
    ext j; fin_cases j <;> simp [Point.scale,Point.ev]
  unfold separate Separated
  simp only [every_eval]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  by_cases h : i = j
  · simp [h,QFFormula.eval]
  · simp only [if_neg h,all_eval,or_eval,some_eval,side_eval,Point.z,sc,hr]
    exact ⟨fun e _ => e,fun e => e h⟩

end Hull.QF
