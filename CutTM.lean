import DifferenceTM
open ConnLean
open private intTriToRaw from ConnLean.TM2Triangulate
namespace Hull.Difference
open QF QF.Ready

variable {D : Type} {e : Context D} {d : D → ConnInstance} {i j : ∀ x, Fin (d x).n}
  {A B : D → IntTriangle}

lemma offsetTM {z : D → GaussianInt} (h : Ready e d) (hi : Fast e encNat (fun x => (i x).val))
    (hz : Fast e encGaussianInt z) :
    RatPair e (fun x => offset (d x) (i x) (z x)) := by
  have a := originTM (i:=i) h hi
  have b := h.den.comp PolyTM.ratOfNat
  have r := (hz.comp BuildsPoint.gaussRe).comp PolyTM.ratOfInt
  have t := (hz.comp BuildsPoint.gaussIm).comp PolyTM.ratOfInt
  exact ⟨r.two (b.two a.1 PolyTM.ratMul) PolyTM.ratSub,
    t.two (b.two a.2 PolyTM.ratMul) PolyTM.ratSub⟩

lemma cutTM (h : Ready e d) (hi : Fast e encNat (fun x => (i x).val))
    (hj : Fast e encNat (fun x => (j x).val)) (a : TriangleTM e A) (b : TriangleTM e B) (k : Fin 3) :
    Fast e (encList encR) (fun x => cut (d x) (i x) (j x) (A x) (B x) k) := by
  unfold cut
  apply Fast.mapFixed
  intro l
  have r := a.direction k
  exact testTM (h.den.comp PolyTM.ratOfNat) (anchorTM hi) (anchorTM hj)
    (offsetTM (i:=i) h hi (a.atVertex k)) (offsetTM (i:=j) h hj (b.atVertex l))
    ((r.comp BuildsPoint.gaussIm).comp PolyTM.ratOfInt)
    (((r.comp BuildsPoint.gaussRe).comp PolyTM.ratOfInt).comp PolyTM.ratNeg)

lemma pairTM (h : Ready e d) (hi : Fast e encNat (fun x => (i x).val))
    (hj : Fast e encNat (fun x => (j x).val)) (a : TriangleTM e A) (b : TriangleTM e B) :
    Fast e encClause (fun x => pair (d x) (i x) (j x) (A x) (B x)) := by
  unfold pair
  apply Fast.appendList
  · apply Fast.mapFixed
    exact cutTM (i:=i) (j:=j) h hi hj a b
  apply Fast.mapFixed
  exact cutTM (i:=j) (j:=i) h hj hi b a

end Hull.Difference
#print axioms Hull.Difference.pairTM
