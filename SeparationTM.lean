import EdgeTM
open ConnLean
open private intTriToRaw from ConnLean.TM2Triangulate
namespace Hull.QF
variable {D : Type} {e : Context D} {d : D → ConnInstance} {A B : D → IntTriangle}
  {n : D → ℕ}

def TriangleTM (e : Context D) (A : D → IntTriangle) :=
  Fast e encRawIntTri fun x => intTriToRaw (A x)

lemma TriangleTM.atVertex (h : TriangleTM e A) (k : Fin 3) :
    Fast e encGaussianInt (fun x => (A x).v k) := by
  have rest := Fast.comp h (splitEncGaussianInt.snd_concat
    (eb := encCat encGaussianInt encGaussianInt))
  fin_cases k
  · exact Fast.comp h (splitEncGaussianInt.fst_concat (eb := encCat encGaussianInt encGaussianInt))
  · exact rest.comp (splitEncGaussianInt.fst_concat (eb := encGaussianInt))
  · exact rest.comp (splitEncGaussianInt.snd_concat (eb := encGaussianInt))

lemma TriangleTM.direction (h : TriangleTM e A) (k : Fin 3) :
    Fast e encGaussianInt (fun x => (A x).sideVec k) := by
  fin_cases k
  · exact (h.atVertex 1).two (h.atVertex 0) PolyTM.gIntSub
  · exact (h.atVertex 2).two (h.atVertex 1) PolyTM.gIntSub
  · exact (h.atVertex 0).two (h.atVertex 2) PolyTM.gIntSub

lemma sideTM (h : Arity e n) (ha : TriangleTM e A) (hb : TriangleTM e B)
    {R T S U : ∀ x, Point (n x)} (r : BuildsPoint e R) (t : BuildsPoint e T)
    (s : BuildsPoint e S) (u : BuildsPoint e U) :
    Writes e (fun x => someOf (side (A x) (B x) (R x) (T x) (S x) (U x))) := by
  have m : BuildsPoint e (n := n) (fun _ => Point.mk 0 (-1)) := ⟨h.zero,h.one.neg h⟩
  apply Writes.neg
  apply Writes.finite
  intro k
  apply Writes.neg
  apply Writes.finite
  intro j
  have z := (m.mul h r).mul h (BuildsPoint.gauss h (ha.direction k))
  have a := t.add h (r.mul h (BuildsPoint.gauss h (ha.atVertex k)))
  have b := u.add h (s.mul h (BuildsPoint.gauss h (hb.atVertex j)))
  exact (z.dot h a).le h (z.dot h b)

lemma Writes.guard {m : D → ℕ} {i j : ∀ x, Fin (m x)} {p : ∀ x, QFFormula (n x)}
    (hi : Fast e encNat (fun x => (i x).val)) (hj : Fast e encNat (fun x => (j x).val))
    (hp : Writes e p) : Writes e (fun x => if i x = j x then .const true else p x) := by
  obtain ⟨z,hz,ez⟩ := hi.two hj PolyTM.natBeq
  obtain ⟨w,hw,ew⟩ := hp
  refine ⟨_,PolyTM.ite hz (PolyTM.const _ id [false,true,true]) hw,fun x => ?_⟩
  simp only [ez,ew,beq_iff_eq,Fin.val_inj]
  split <;> rfl

namespace Ready
variable {i j : ∀ x, Fin (d x).n}
abbrev triId (D : Type) (_ : D) := intTriToRaw
abbrev triList (d : ConnInstance) (i : Fin d.n) := ((normalizeConn d).pieces i).triangles
abbrev offset (d : ConnInstance) (i : Fin d.n) := (shift d i).scale (commonDenom d)

lemma pairTM (h : Ready e d) (hi : Fast e encNat (fun x => (i x).val))
    (hj : Fast e encNat (fun x => (j x).val)) :
    Writes e (fun x => if i x = j x then .const true else
      all (triList (d x) (i x)) fun a => all (triList (d x) (j x)) fun b =>
        .or (someOf (side a b (rotation (d x) (i x)) (offset (d x) (i x))
          (rotation (d x) (j x)) (offset (d x) (j x))))
          (someOf (side b a (rotation (d x) (j x)) (offset (d x) (j x))
          (rotation (d x) (i x)) (offset (d x) (i x))))) := by
  apply Writes.guard (i := i) (j := j) hi hj
  apply Writes.loop (j := triId D) (l := fun x => triList (d x) (i x))
    (h.triangles hi) splitEncRawIntTri
  have h' := h.lift encRawIntTri (triId D)
  have hj' := hj.weaken encRawIntTri (triId D)
  apply Writes.loop (e := e.extend encRawIntTri (triId D)) (j := triId _) (l := fun x => triList (d x.1) (j x.1))
    ((h.triangles hj).weaken encRawIntTri (triId D)) splitEncRawIntTri
  have g := h'.lift encRawIntTri (triId _)
  have I := (hi.weaken encRawIntTri (triId D)).weaken encRawIntTri (triId _)
  have J := hj'.weaken encRawIntTri (triId _)
  have a := (Fast.bound e encRawIntTri (triId D)).weaken encRawIntTri (triId _)
  have b := Fast.bound (e.extend encRawIntTri (triId D)) encRawIntTri (triId _)
  let W := (_ : (_ : D) × IntTriangle) × IntTriangle
  have r := g.rot (i := fun x : W => i x.1.1) I
  have s := g.rot (i := fun x : W => j x.1.1) J
  have t := (g.trans (i := fun x : W => i x.1.1) I).scale g.vars g.den
  have u := (g.trans (i := fun x : W => j x.1.1) J).scale g.vars g.den
  exact (sideTM g.vars (A := fun x : W => x.1.2) (B := fun x : W => x.2) a b r t s u).or
    (sideTM g.vars (A := fun x : W => x.2) (B := fun x : W => x.1.2) b a s u r t)

lemma separationTM (h : Ready e d) :
    Writes e (fun x => separate (d x) (rotation (d x)) (shift (d x))) := by
  unfold separate
  apply Writes.everyTM (j := pieceId d) h.pieces splitEncNat
  have g := h.lift encNat (pieceId d)
  let d' := fun p : (x : D) × Fin (d x).n => d p.1
  apply Writes.everyTM (j := pieceId d') g.pieces splitEncNat
  have t := g.lift encNat (pieceId d')
  exact t.pairTM (i := fun x => x.1.2) (j := fun x => x.2)
    ((Fast.bound e encNat (pieceId d)).weaken encNat (pieceId d')) (Fast.bound _ _ _)
end Ready
end Hull.QF
#print axioms Hull.QF.Ready.separationTM
