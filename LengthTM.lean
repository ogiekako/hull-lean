import CutTM
import LookupTM
open ConnLean
open private intTriToRaw from ConnLean.TM2Triangulate
namespace Hull.Difference
open QF QF.Ready

variable {D : Type} {e : Context D} {d : D → ConnInstance} {i j : ∀ x, Fin (d x).n}

lemma pairsTM (h : Ready e d) (hi : Fast e encNat (fun x => (i x).val))
    (hj : Fast e encNat (fun x => (j x).val)) :
    Fast e (encList encClause) (fun x => (triList (d x) (i x)).flatMap fun a =>
      (triList (d x) (j x)).map (pair (d x) (i x) (j x) a)) := by
  let E := e.extend encRawIntTri (triId D)
  apply Fast.flat (j:=triId D) (l:=fun x => triList (d x) (i x))
    (g:=fun x a => (triList (d x) (j x)).map (pair (d x) (i x) (j x) a))
    (h.triangles hi) splitEncRawIntTri splitClause
  apply Fast.map (e:=E) (j:=triId _) (l:=fun x => triList (d x.1) (j x.1))
    (g:=fun x => pair (d x.1) (i x.1) (j x.1) x.2)
    ((h.triangles hj).weaken encRawIntTri (triId D)) splitEncRawIntTri
  let W := (_ : (_ : D) × IntTriangle) × IntTriangle
  exact pairTM (i:=fun x : W => i x.1.1) (j:=fun x => j x.1.1)
    (A:=fun x => x.1.2) (B:=fun x => x.2)
    ((h.lift encRawIntTri (triId D)).lift encRawIntTri (triId _))
    ((hi.weaken encRawIntTri (triId D)).weaken encRawIntTri (triId _))
    ((hj.weaken encRawIntTri (triId D)).weaken encRawIntTri (triId _))
    ((Fast.bound e encRawIntTri (triId D)).weaken encRawIntTri (triId _))
    (Fast.bound E encRawIntTri (triId _))

lemma piecesTM (h : Ready e d) (hi : Fast e encNat (fun x => (i x).val))
    (hj : Fast e encNat (fun x => (j x).val)) :
    Fast e (encList encClause) (fun x => pieces (d x) (i x) (j x)) := by
  apply ((hi.two hj PolyTM.natBeq).branch (Fast.const _ _ []) (pairsTM (i:=i) (j:=j) h hi hj)).of_eq
  intro x
  simp only [pieces,beq_iff_eq,Fin.val_inj]

lemma separateTM (h : Ready e d) :
    Fast e (encList encClause) (fun x => separate (d x)) := by
  apply Fast.flat (j:=pieceId d) (l:=fun x => List.finRange (d x).n)
    (g:=fun x i => (List.finRange (d x).n).flatMap (pieces (d x) i)) h.pieces splitEncNat splitClause
  let g := h.lift encNat (pieceId d)
  let d' := fun p : (x : D) × Fin (d x).n => d p.1
  apply Fast.flat (j:=pieceId d') (l:=fun x => List.finRange (d' x).n)
    (g:=fun x => pieces (d' x) x.2) g.pieces splitEncNat splitClause
  exact piecesTM (i:=fun x => x.1.2) (j:=fun x => x.2) (g.lift encNat (pieceId d'))
    ((Fast.bound e encNat (pieceId d)).weaken encNat (pieceId d')) (Fast.bound _ _ _)

lemma buildTM (f : Family) : PolyTM (@encode f) encData build := by
  have t := ((separateTM (ready f)).appendList coverTM).pair
    (linksTM.pair (fast_root budget_tm))
  exact t.realize (PolyTM.id _)

end Hull.Difference

namespace Hull
theorem perimeter_to_differences (f : Family) :
    Reduces (problem .translation .perimeter f) Difference.problem :=
  ⟨⟨Difference.build,Difference.build_iff,Classical.choice (Difference.buildTM f)⟩⟩
end Hull
#print axioms Hull.perimeter_to_differences
