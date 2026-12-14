import PointTM
import Prepare
open ConnLean
open private connToRaw intTriToRaw encIntTriangle_eq_raw from ConnLean.TM2Triangulate
open private polys_tm from Prepare
namespace Hull.QF

def root (f : Family) : Context (Input f) := ⟨Input f,encode,id⟩
lemma fast_root {f : Family} {β : Type} {b : β → List Bool} {g : Input f → β}
    (h : PolyTM encode b g) : Fast (root f) b g := ⟨g,h,fun _ => rfl⟩

def packed (p : NormalizedPolygon) : RawNormPoly :=
  (p.edges.map fun e => (e.a,e.b),p.triangles.map intTriToRaw)

def normList (d : ConnInstance) := List.ofFn fun i => packed ((normalizeConn d).pieces i)

lemma normList_tm {f : Family} : PolyTM (@encode f) (encList encRawNormPoly)
    (fun x => normList x.data) := by
  have eq (x : NormalizedConnInstance) :
      encodeNormalizedConn x = encRawNormConn (x.n,List.ofFn fun i => packed (x.pieces i)) := by
    unfold encodeNormalizedConn encRawNormConn encFinFun
    change _ = encNat x.n ++ encList encRawNormPoly (List.ofFn (packed ∘ x.pieces))
    rw [← List.map_ofFn]
    congr 1
    induction List.ofFn x.pieces with
    | nil => rfl
    | cons p l ih =>
      have h : encNormalizedPolygon p = encRawNormPoly (packed p) := by
        unfold encNormalizedPolygon encRawNormPoly packed
        have he (es : List IntEdge) : encList encIntEdge es =
            encList encRawIntEdge (es.map fun e => (e.a,e.b)) := by
          induction es with
          | nil => rfl
          | cons a t ih => simp only [List.map_cons,encList,ih]; rfl
        have ht (ts : List IntTriangle) : encList encIntTriangle ts =
            encList encRawIntTri (ts.map intTriToRaw) := by
          induction ts with
          | nil => rfl
          | cons a t ih => simp only [List.map_cons,encList,ih,encIntTriangle_eq_raw]
        exact congrArg₂ List.append (he _) (ht _)
      simp only [List.map_cons,encList,h,ih]
  have raw : PolyTM (@encode f) encRawNormConn (fun x => (x.data.n,normList x.data)) := by
    obtain ⟨m⟩ := triangles_tm (f := f)
    refine ⟨⟨m.toTM2ComputableAux,m.time,fun x => ?_⟩⟩
    have t := m.outputsFun x
    rw [eq] at t
    exact t
  exact raw.comp (splitEncNat.snd_concat (eb := encList encRawNormPoly))

variable {D : Type} {e : Context D} {d : D → ConnInstance}

abbrev vid (x : ConnInstance) (i : Index x) := (i.1.val,(x.pieces i.1).verts i.2)
abbrev encVid := encProd encNat encRawRatPt

structure Ready (e : Context D) (d : D → ConnInstance) : Prop where
  vars : Arity e (fun x => count (d x))
  size : Fast e encNat (fun x => (d x).n)
  den : Fast e encNat (fun x => commonDenom (d x))
  pieces : Fast e (encList encNat) (fun x => (List.finRange (d x).n).map Fin.val)
  slots : Fast e (encList encNat) (fun x => (List.finRange (Fintype.card (Index (d x)) ^ 2)).map Fin.val)
  polys : Fast e (encList encRawRatPoly) (fun x => (connToRaw (d x)).2)
  tris : Fast e (encList encRawNormPoly) (fun x => normList (d x))

lemma ready (f : Family) : Ready (root f) Input.data := by
  have varTM := variableCount_tm (f := f)
  have hv : PolyTM (@encode f) encNat (fun x => count x.data) := varTM.comp PolyTM.unaryToNat
  obtain ⟨P,hP⟩ := varTM.output_poly
  have b (x : Input f) : count x.data ≤ P.eval (encode x).length := by
    have h := hP x
    simp [encUnary] at h
    omega
  have hn := (data_tm (f := f)).comp pieceCount_tm
  have hN := (data_tm (f := f)).comp vertexCount_tm
  refine ⟨fast_root (PolyTM.listRange hv P b),fast_root hn,fast_root denominator_tm,
    fast_root ?_,fast_root ?_,fast_root (data_tm.comp polys_tm),fast_root normList_tm⟩
  · simp only [finRange_map_val]
    refine PolyTM.listRange hn P fun x => le_trans ?_ (b x)
    simp only [count]; omega
  · simp only [finRange_map_val]
    refine PolyTM.listRange (PolyTM.of_eq (fun x => (sq _).symm) (PolyTM.comp₂ hN hN PolyTM.natMul))
      P fun x => le_trans ?_ (b x)
    unfold count; omega

lemma Ready.lift {α : Type} {ι : D → Type} (h : Ready e d)
    (a : α → List Bool) (j : ∀ x, ι x → α) :
    Ready (e.extend a j) (fun x => d x.1) :=
  ⟨Fast.weaken h.vars a j,h.size.weaken a j,h.den.weaken a j,h.pieces.weaken a j,
    h.slots.weaken a j,h.polys.weaken a j,h.tris.weaken a j⟩

end Hull.QF
