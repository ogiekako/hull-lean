import Identifiers
open ConnLean
noncomputable section
namespace Hull.Tensor.Local

variable {α β D : Type} {a : α → List Bool} {b : β → List Bool} {e : D → List Bool}

lemma crossTM (ha : HasPolySplitter a) (hb : HasPolySplitter b)
    {l : D → List α} {r : D → List β}
    (hl : PolyTM e (encList a) l) (hr : PolyTM e (encList b) r) :
    PolyTM e (encList (encProd a b))
      (fun d => (l d).flatMap fun i => (r d).map (Prod.mk i)) := by
  have m := PolyTM.listMap (ea:=a) (encB:=encProd a b) hb (f:=Prod.mk) (PolyTM.id _)
  have s := PolyTM.comp₂ PolyTM.snd PolyTM.fst m
  have t := PolyTM.listFlatMap ha (f:=fun l : List β => fun i => l.map (Prod.mk i)) s
  exact PolyTM.comp₂ hr hl t

lemma indices (ha : HasPolySplitter a) :
    PolyTM (encList a) (encList encNat) (fun l => List.range l.length) := by
  apply PolyTM.listRange (PolyTM.listLen ha) Polynomial.X
  intro l
  rw [Polynomial.eval_X]
  exact Nat.le_of_succ_le (encList_length_ge _ _)

abbrev encKey {α : Type} [Fintype α] := encProd encNat (encTag (α:=α))

lemma indexedTM [Fintype β] (ha : HasPolySplitter a) (l : List (Tag β)) :
    PolyTM (encList a) (encList encKey) (fun x => indexed x.length l) :=
  crossTM splitEncNat splitTag (indices ha) (PolyTM.const _ _ l)

lemma appendTM {l r : D → List α} (hl : PolyTM e (encList a) l)
    (hr : PolyTM e (encList a) r) : PolyTM e (encList a) (fun d => l d ++ r d) :=
  PolyTM.comp₂ hl hr (PolyTM.listAppend _)

lemma localTM (X : Kind → Type) [∀ i, Fintype (X i)] :
    PolyTM encProgram (encList encKey) (fun p => localIds X p.1.length) :=
  PolyTM.fst.comp (indexedTM splitCmd (labels (fun t : Sigma X => (Sum.inr t : Tag (Sigma X)))))

lemma portTM (α : Type) [Fintype α] :
    PolyTM encProgram (encList encKey) (fun p => portIds α p.2.length) :=
  PolyTM.snd.comp (indexedTM splitSource (labels (fun b : Bool => (Sum.inl (some b) : Tag α))))

lemma rowsTM : PolyTM encProgram (encList encRow) (fun p => rowIds p.1.length p.2.length) := by
  have h := appendTM (localTM Col) (portTM CTag)
  exact appendTM h (PolyTM.const _ _ [((0,.inl none) : RowId)])

lemma colsTM : PolyTM encProgram (encList encCol) (fun p => colIds p.1.length p.2.length) := by
  have h := appendTM (portTM RTag) (appendTM (localTM Row) (PolyTM.const _ _ [(0,.inl none)]))
  exact crossTM splitEncBool (HasPolySplitter.prod splitTag)
    (PolyTM.const _ _ (labels (id : Bool → Bool))) h

def compile (p : Program) :=
  outputBits p (rowIds p.1.length p.2.length) (colIds p.1.length p.2.length)

theorem compileTM : PolyTM encProgram id compile := outputTM (PolyTM.id _) rowsTM colsTM

end Hull.Tensor.Local
#print axioms Hull.Tensor.Local.compileTM
