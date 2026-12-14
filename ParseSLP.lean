import AnswerSystem
open ConnLean
namespace Hull.SLPInput

/-- Split either of two prefix codes by inspecting the leading tag. -/
lemma branch {α : Type} {e : α → List Bool} (tag : α → Bool) (tail : α → List Bool)
    (eq : ∀ a, e a = tag a :: tail a)
    (h : ∀ b, HasPolySplitter (fun x : {a // tag a = b} => tail x.val)) :
    HasPolySplitter e := by
  let D := α × List Bool
  let src : D → List Bool := fun p => e p.1 ++ p.2
  let dst : D → List Bool := fun p => encPair (e p.1) p.2
  have test : PolyTM src encBool (fun p => tag p.1) := by
    have bits : PolyTM src _root_.id src := PolyTM.reindex fun _ => rfl
    exact PolyTM.of_eq (fun p => by simp [src,eq]) (bits.comp (PolyTM.headD false))
  have part (b : Bool) :
      PolyTM (fun x : {p : D // tag p.1 = b} => src x.val) dst (fun x => x.val) := by
    have t : HasPolySplitter (fun x : {a // tag a = b} => e x.val) :=
      HasPolySplitter.of_map (fun x => (b,x)) (fun x => by simp [eq,x.property,encBool])
        (splitEncBool.append (h b))
    obtain ⟨m⟩ := t
    exact ⟨⟨m.toTM2ComputableAux,m.time,fun x => m.outputsFun (⟨x.val.1,x.property⟩,x.val.2)⟩⟩
  exact PolyTM.of_eq (fun p => by simp) (PolyTM.ite_subtype (f := id) (g := id) test
    (part true) (part false))

abbrev Binary := (Option Bool) × ℕ × ℕ

def opCode (x : Binary) : List Bool :=
  (match x.1 with | none => [true] | some b => [false,b]) ++ (encNat x.2.1 ++ encNat x.2.2)

lemma split_binary : HasPolySplitter opCode := by
  have s := splitEncNat.append splitEncNat
  apply branch (fun x => x.1.isNone)
    (fun x => (x.1.toList) ++ (encNat x.2.1 ++ encNat x.2.2))
  · rintro ⟨(_|b),i,j⟩ <;> rfl
  intro b
  cases b
  · refine HasPolySplitter.of_map (fun x => (x.val.1.getD false,x.val.2)) ?_
      (splitEncBool.append s)
    rintro ⟨⟨(_|t),i,j⟩,h⟩
    · cases h
    rfl
  · refine HasPolySplitter.of_map (fun x => x.val.2) ?_ s
    rintro ⟨⟨(_|t),i,j⟩,h⟩
    · rfl
    cases h

def binary : RawSLPGate → Option Binary
  | .zero | .one => none
  | .add i j => some (some false,i,j)
  | .sub i j => some (some true,i,j)
  | .mul i j => some (none,i,j)

lemma split_gate : HasPolySplitter s2pEncRaw := by
  apply branch (fun g => (binary g).isSome) (fun g => (s2pEncRaw g).tail)
  · intro g; cases g <;> rfl
  intro b
  cases b
  · refine HasPolySplitter.of_map (fun x => (s2pEncRaw x.val).tail.headD false) ?_ splitEncBool
    rintro ⟨g,h⟩; cases g <;> first | rfl | cases h
  · refine HasPolySplitter.of_map (fun x => (binary x.val).getD (none,0,0)) ?_ split_binary
    rintro ⟨g,h⟩; cases g <;> first | rfl | cases h

def raw {k : ℕ} : SLPGate k → RawSLPGate
  | .zero => .zero
  | .one => .one
  | .add i j => .add i.val j.val
  | .sub i j => .sub i.val j.val
  | .mul i j => .mul i.val j.val

def gates (c : SLP) := (List.finRange c.numGates).map fun i => raw (c.gates i)

lemma code (c : SLP) : encodeSLP c = encList s2pEncRaw (gates c) ++ encNat c.output.val := by
  apply congrArg (· ++ encNat c.output.val)
  apply encList_map_eq
  intro i; cases c.gates i <;> rfl

lemma split_slp : HasPolySplitter encodeSLP :=
  HasPolySplitter.of_map (fun c => (gates c,c.output.val)) code
    ((splitEncList split_gate).append splitEncNat)

lemma split_query : HasPolySplitter (encProd encodeSLP encBool) :=
  HasPolySplitter.prod splitEncBool

end Hull.SLPInput
#print axioms Hull.SLPInput.split_slp
