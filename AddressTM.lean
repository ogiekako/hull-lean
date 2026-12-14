import InputTM
open ConnLean
open private connToRaw intTriToRaw from ConnLean.TM2Triangulate

namespace Hull.QF
variable {D : Type} {e : Context D} {d : D → ConnInstance}
    {i : ∀ x, Fin (d x).n} {k : ∀ x, Slot (d x)}

lemma Fast.get {α : Type} {a : α → List Bool} {l : ∀ x, Fin (d x).n → α}
    (h : Fast e (encList a) (fun x => List.ofFn (l x))) (sp : HasPolySplitter a)
    (z : α) (hi : Fast e encNat (fun x => (i x).val)) : Fast e a (fun x => l x (i x)) := by
  refine (h.two hi (PolyTM.listGetD sp z)).of_eq ?_
  intro x
  simp [List.getD_eq_getElem?_getD]

namespace Ready
lemma triangles (h : Ready e d) (hi : Fast e encNat (fun x => (i x).val)) :
    Fast e (encList encRawIntTri) (fun x =>
      ((normalizeConn (d x)).pieces (i x)).triangles.map intTriToRaw) :=
  (Fast.get (d := d) (l := fun x j => packed ((normalizeConn (d x)).pieces j))
    h.tris splitEncRawNormPoly ([],[]) hi).comp
    ((splitEncList splitEncRawIntEdge).snd_concat (eb := encList encRawIntTri))

lemma rawVertices (h : Ready e d) :
    Fast e (encList encRawRatPoly) (fun x => List.ofFn fun j =>
      let m := ((d x).pieces j).m
      (m,(List.finRange (m+3)).map fun k => ((d x).pieces j).verts k.val)) := by
  refine h.polys.of_eq fun x => ?_
  rw [List.ofFn_eq_map]; rfl

lemma vertices (h : Ready e d) :
    Fast e (encList encVid) (fun x => Listed.elems.map (vid (d x))) := by
  let E := e.extend (ι := fun x => Fin (d x).n) encNat (fun _ => Fin.val)
  let g := fun x (j : Fin (d x).n) => ((d x).pieces j).m
  let l := fun x (j : Fin (d x).n) =>
    (List.finRange (g x j + 3)).map fun k => ((d x).pieces j).verts k.val
  have hl := h.rawVertices
  have hi : Fast E encNat (fun p => p.2.val) := Fast.bound _ _ _
  have raw : Fast E encRawRatPoly (fun p => (g p.1 p.2,l p.1 p.2)) :=
    Fast.get (e := E) (d := fun p => d p.1) (l := fun p j => (g p.1 j,l p.1 j))
      (hl.weaken encNat (fun _ => Fin.val)) splitEncRawRatPoly (0,[]) hi
  have pts : Fast E (encList encRawRatPt) (fun p => l p.1 p.2) :=
    raw.comp (splitEncNat.snd_concat (eb := encList encRawRatPt))
  have step : Fast E (encList encVid)
      (fun p => (l p.1 p.2).map fun v => (p.2.val,v)) :=
    hi.two pts (PolyTM.listMap splitEncRawRatPt (f := fun j v => (j,v))
      (PolyTM.id encVid))
  have m := Fast.map (ι := fun x => Fin (d x).n) (j := fun _ => Fin.val)
    (l := fun x => List.finRange (d x).n) (g := fun x j => (l x j).map fun v => (j.val,v))
    h.pieces splitEncNat step
  refine (m.flattenList (HasPolySplitter.prod splitEncRawRatPt)).of_eq fun x => ?_
  dsimp [Listed.elems,vid,l,g]
  simp only [List.flatMap_def,List.map_flatten,List.map_map,Function.comp_def]

lemma pieceVar (h : Ready e d) (hi : Fast e encNat (fun x => (i x).val)) (j : Fin 4) :
    Builds e (n := fun x => count (d x)) (fun x => read (d x) (.inl (i x,j))) :=
  Builds.var h.vars ((Fast.const e encNat j.val).two
    ((Fast.const e encNat 4).two hi PolyTM.natMul) PolyTM.natAdd)

lemma rot (h : Ready e d) (hi : Fast e encNat (fun x => (i x).val)) :
    BuildsPoint e (fun x => rotation (d x) (i x)) :=
  ⟨h.pieceVar hi 0,h.pieceVar hi 1⟩
lemma trans (h : Ready e d) (hi : Fast e encNat (fun x => (i x).val)) :
    BuildsPoint e (fun x => shift (d x) (i x)) :=
  ⟨h.pieceVar hi 2,h.pieceVar hi 3⟩
lemma origin (h : Ready e d) : BuildsPoint e (fun x => center (d x)) := by
  have t := h.size.two (Fast.const e encNat 4) PolyTM.natMul
  exact ⟨Builds.var h.vars (t.two (Fast.const e encNat 0) PolyTM.natAdd),
    Builds.var h.vars (t.two (Fast.const e encNat 1) PolyTM.natAdd)⟩

lemma slotVar (h : Ready e d) (hk : Fast e encNat (fun x => (k x).val)) (j : Fin 5) :
    Builds e (n := fun x => count (d x)) (fun x => read (d x) (.inr (.inr (k x,j)))) := by
  have t := h.size.two (Fast.const e encNat 4) PolyTM.natMul
  have b := (Fast.const e encNat j.val).two
    ((Fast.const e encNat 5).two hk PolyTM.natMul) PolyTM.natAdd
  exact Builds.var h.vars (t.two ((Fast.const e encNat 2).two b PolyTM.natAdd) PolyTM.natAdd)

lemma start (h : Ready e d) (hk : Fast e encNat (fun x => (k x).val)) :
    BuildsPoint e (fun x => first (d x) (k x)) :=
  ⟨h.slotVar hk 0,h.slotVar hk 1⟩
lemma finish (h : Ready e d) (hk : Fast e encNat (fun x => (k x).val)) :
    BuildsPoint e (fun x => last (d x) (k x)) :=
  ⟨h.slotVar hk 2,h.slotVar hk 3⟩

lemma vertex (h : Ready e d) {v : ∀ x, Index (d x)}
    (hv : Fast e encVid (fun x => vid (d x) (v x))) :
    BuildsPoint e (fun x => moved (d x) (rotation (d x)) (shift (d x)) (v x)) := by
  have i := hv.comp PolyTM.fst
  have r := hv.comp PolyTM.snd
  exact (h.trans (i := fun x => (v x).1) i).add h.vars
    ((h.rot (i := fun x => (v x).1) i).mul h.vars
      ⟨Builds.rat h.vars (r.comp (splitEncRat.fst_concat (eb := encRat))),
       Builds.rat h.vars (r.comp (splitEncRat.snd_concat (eb := encRat)))⟩)
end Ready
end Hull.QF
