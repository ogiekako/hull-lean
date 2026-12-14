import MatrixTM
open ConnLean
noncomputable section
namespace Hull.Tensor.Local
open QF

abbrev encSource := encProd encNat encBool
def encCmd (c : Cmd) :=
  encProd encNat (encProd encSource encSource) (Lookup.number c.mode,c.x,c.y)

lemma splitSource : HasPolySplitter encSource := HasPolySplitter.prod splitEncBool
lemma splitCmd : HasPolySplitter encCmd :=
  HasPolySplitter.of_map (fun c => (Lookup.number c.mode,c.x,c.y)) (fun _ => rfl)
    (HasPolySplitter.prod (HasPolySplitter.prod splitSource))

abbrev Program := List Cmd × List Source
abbrev encProgram := encProd (encList encCmd) (encList encSource)
abbrev RowId := Key CTag
abbrev ColId := Bool × Key RTag

def encTag {α : Type} [Fintype α] (t : Tag α) := encNat (Lookup.number t)
abbrev encRow := encProd encNat (encTag (α:=CTag))
abbrev encCol := encProd encBool (encProd encNat (encTag (α:=RTag)))

lemma splitTag {α : Type} [Fintype α] : HasPolySplitter (encTag (α:=α)) :=
  HasPolySplitter.of_map Lookup.number (fun _ => rfl) splitEncNat
lemma splitRow : HasPolySplitter encRow := HasPolySplitter.prod splitTag
lemma splitCol : HasPolySplitter encCol := HasPolySplitter.prod (HasPolySplitter.prod splitTag)

def cmdAt (p : Program) (i : ℕ) := p.1.getD i ⟨.unit,(0,true),(0,true)⟩
def outAt (p : Program) (i : ℕ) := p.2.getD i (0,true)

def cell (p : Program) (r : RowId) (v : ColId) : GaussianInt :=
  let i := v.2.1
  let w := scalar (cmdAt p i) (outAt p i) r.1 i r.2 v.2.2
  integral ((if v.1 then star w else w) * factor 10)

variable {D : Type} {e : Context D}

lemma sourceOf {s : D → Source} (hs : Fast e encSource s) : SourceTM e s :=
  ⟨hs.comp PolyTM.fst,Lookup.bit (hs.comp PolyTM.snd)⟩

lemma cmdOf {c : D → Cmd} (h : Fast e encCmd c) : CmdTM e c := by
  have t : Fast e (encProd encNat (encProd encSource encSource))
      (fun d => (Lookup.number (c d).mode,(c d).x,(c d).y)) :=
    h.comp (PolyTM.reindex (eb := encProd encNat (encProd encSource encSource))
      (f := fun x : Cmd => (Lookup.number x.mode,x.x,x.y)) (fun _ => rfl))
  exact ⟨Lookup.finite (t.comp PolyTM.fst),
    sourceOf ((t.comp PolyTM.snd).comp PolyTM.fst),
    sourceOf ((t.comp PolyTM.snd).comp PolyTM.snd)⟩

lemma tagOf {α : Type} [Fintype α] {t : D → Tag α} (h : Fast e encTag t) : Lookup e t :=
  Lookup.finite (h.comp (PolyTM.reindex (fun _ => rfl)))

lemma cellFast {p : D → Program} {r : D → RowId} {v : D → ColId}
    (hp : Fast e encProgram p) (hr : Fast e encRow r) (hv : Fast e encCol v) :
    Fast e encGaussianInt (fun d => cell (p d) (r d) (v d)) := by
  have i := (hv.comp PolyTM.snd).comp PolyTM.fst
  have c := (hp.comp PolyTM.fst).two i (PolyTM.listGetD splitCmd ⟨.unit,(0,true),(0,true)⟩)
  have s := (hp.comp PolyTM.snd).two i (PolyTM.listGetD splitSource (0,true))
  exact matrixTM (cmdOf c) (sourceOf s) (hr.comp PolyTM.fst) i
    (tagOf (hr.comp PolyTM.snd)) (tagOf ((hv.comp PolyTM.snd).comp PolyTM.snd))
    (Lookup.bit (hv.comp PolyTM.fst))

abbrev input := encProd (encProd encProgram encRow) encCol

theorem cellPoly : PolyTM input encGaussianInt (fun x => cell x.1.1 x.1.2 x.2) := by
  let e : Context ((Program × RowId) × ColId) := ⟨_,input,id⟩
  have h : Fast e input id := ⟨_,PolyTM.id _,fun _ => rfl⟩
  have p := h.comp PolyTM.fst
  exact (cellFast (p.comp PolyTM.fst) (p.comp PolyTM.snd) (h.comp PolyTM.snd)).realize
    (PolyTM.id _)

def matrixData (p : Program) (rows : List RowId) (cols : List ColId) :=
  rows.map fun r => cols.map (cell p r)

lemma rectangle {P R C B : Type} {p : P → List Bool} {r : R → List Bool}
    {c : C → List Bool} {b : B → List Bool} {f : P → R → C → B}
    (hr : HasPolySplitter r) (hc : HasPolySplitter c)
    (h : PolyTM (encProd (encProd p r) c) b (fun x => f x.1.1 x.1.2 x.2)) :
    PolyTM (encProd (encProd p (encList c)) (encList r)) (encList (encList b))
      (fun x => x.2.map fun i => x.1.2.map (f x.1.1 i)) := by
  have row := PolyTM.listMap hc (f := fun q : P × R => f q.1 q.2) h
  have fst : PolyTM (encProd (encProd p (encList c)) r) (encProd p (encList c)) Prod.fst :=
    PolyTM.fst
  exact PolyTM.listMap hr (f := fun q : P × List C => fun i => q.2.map (f q.1 i))
    (PolyTM.comp₂ ((fst.comp PolyTM.fst).pair PolyTM.snd) (fst.comp PolyTM.snd) row)

theorem matrixPoly : PolyTM (encProd (encProd encProgram (encList encCol)) (encList encRow))
    (encList (encList encGaussianInt)) (fun x => matrixData x.1.1 x.2 x.1.2) := by
  exact rectangle (f:=cell) splitRow splitCol cellPoly

end Hull.Tensor.Local
#print axioms Hull.Tensor.Local.matrixPoly
