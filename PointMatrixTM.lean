import PointEntryTM
open ConnLean
noncomputable section
namespace Hull.Difference.Joined
open QF Tensor.Local

lemma splitMode : HasPolySplitter encMode :=
  HasPolySplitter.of_map Lookup.number (fun _ => rfl) splitEncNat
lemma splitLab : HasPolySplitter encLab :=
  HasPolySplitter.prod (HasPolySplitter.prod splitMode)

abbrev encPart := encProd encNat encMode

lemma keysTM : PolyTM encJoined (encList encLab) keys := by
  have n : PolyTM encJoined (encList encNat) (fun d => List.range d.1) := by
    apply PolyTM.listRange nTM Polynomial.X
    intro d
    have h := left_le_encProd_length encUnary
      (encProd (encList encR) (encProd (encList encLink) encRat)) d
    change (encUnary d.1).length ≤ (encJoined d).length at h
    rw [Polynomial.eval_X]
    exact le_trans (by simp [encUnary]) h
  have a := crossTM splitEncNat splitMode
    (edgeList.comp (indices (HasPolySplitter.prod splitEncNat))) (PolyTM.const _ _ [Mode.edge])
  have b := crossTM splitEncNat splitMode n
    (PolyTM.const _ _ (labels (fun p : Bool × Fin 2 => Mode.coord p.1 p.2)))
  have c := crossTM splitEncNat splitMode
    (rowsList.comp (indices splitR)) (PolyTM.const _ _ (labels Mode.cut))
  have g := crossTM splitEncNat splitMode n (PolyTM.const _ _
    (labels (fun p : Bool × Bool × Fin 2 => Mode.bound p.1 p.2.1 p.2.2)))
  have m := appendTM a (appendTM b (appendTM c g))
  exact crossTM splitEncBool (HasPolySplitter.prod splitMode)
    (PolyTM.const _ _ (labels (id : Bool → Bool))) m

abbrev encOne := encProd encJoined encLab
def context {D : Type} (a : D → List Bool) : Context D := ⟨D,a,id⟩

lemma singleTM : PolyTM (encProd encOne encLab) encGaussianInt
    (fun p => item p.1.1 p.1.2 p.2) := by
  let a := encProd encOne encLab
  have h : Fast (context a) a id := ⟨_,PolyTM.id _,fun _ => rfl⟩
  have g := h.comp PolyTM.fst
  exact (itemTM (g.comp PolyTM.fst) (g.comp PolyTM.snd) (h.comp PolyTM.snd)).realize (PolyTM.id _)

lemma singleRight : PolyTM encOne encGaussianInt (fun p => rightItem p.1 p.2) := by
  have h : Fast (context encOne) encOne id := ⟨_,PolyTM.id _,fun _ => rfl⟩
  exact (rightItemTM (h.comp PolyTM.fst) (h.comp PolyTM.snd)).realize (PolyTM.id _)

def matrix (d : Joined) := (keys d).map fun r => (keys d).map (item d r)
def vector (d : Joined) := (keys d).map (rightItem d)

lemma matrixTM : PolyTM encJoined (encList (encList encGaussianInt)) matrix := by
  have r := PolyTM.comp₂ (PolyTM.id encOne) (PolyTM.fst.comp keysTM)
    (PolyTM.listMap splitLab (f:=fun p => item p.1 p.2) singleTM)
  have m := PolyTM.listMap splitLab (f:=fun d r => (keys d).map (item d r)) r
  exact ((PolyTM.id _).pair keysTM).comp m

lemma vectorTM : PolyTM encJoined (encList encGaussianInt) vector :=
  ((PolyTM.id _).pair keysTM).comp (PolyTM.listMap splitLab (f:=rightItem) singleRight)

def bits (d : Joined) := encUnary (keys d).length ++ encList (encList encGaussianInt) (matrix d) ++
  encList encGaussianInt (vector d) ++ encNat (cap d)

lemma bitsTM : PolyTM encJoined id bits := by
  have count : PolyTM (encList encLab) encUnary List.length := by
    apply PolyTM.natToUnary (PolyTM.listLen splitLab) Polynomial.X
    intro l
    rw [Polynomial.eval_X]
    exact Nat.le_of_succ_le (encList_length_ge _ _)
  exact (((encoded (keysTM.comp count)).append_bits (encoded matrixTM)).append_bits
    (encoded vectorTM)).append_bits (encoded capTM)

end Hull.Difference.Joined
#print axioms Hull.Difference.Joined.bitsTM
