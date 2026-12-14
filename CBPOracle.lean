import QueryTM
import PrecisionTM
import MainTheorem
open ConnLean
namespace Hull.Rel

/-! The integer CBP lies in `NP^PosSLP`: the verifier decodes the witness gate list and
    asks the questions of `answers`, all computed in polynomial time. -/

lemma encList_map' {α β : Type} (eb : β → List Bool) (f : α → β) (l : List α) :
    encList eb (l.map f) = encList (fun a => eb (f a)) l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [encList,ih]

def Mof (p : IntCBP) : List (List GaussianInt) := List.ofFn fun r => List.ofFn (p.mat r)
def bof (p : IntCBP) : List GaussianInt := List.ofFn p.rhs

abbrev eP := encCat encUnary (encCat (encList (encList encGaussianInt))
  (encCat (encList encGaussianInt) encNat))

lemma parseTM : PolyTM IntCBP.code eP (fun p => (p.cols,Mof p,bof p,p.cap)) := by
  refine PolyTM.reindex fun p => ?_
  have e : List.ofFn (fun r => List.ofFn (p.mat r)) = (List.ofFn p.mat).map List.ofFn := by
    rw [List.map_ofFn]; rfl
  simp only [IntCBP.code,encFinFun,Mof,bof,List.append_assoc,e]
  show _ = encUnary p.cols ++ (encList (encList encGaussianInt) (List.map List.ofFn (List.ofFn p.mat)) ++
    (encList encGaussianInt (List.ofFn p.rhs) ++ encNat p.cap))
  rw [encList_map']
  rfl

/-! ### The real rows -/

def reRowL (row : List GaussianInt) (b : GaussianInt) : List ℤ :=
  row.flatMap (fun a => [a.re, -a.im]) ++ [-b.re]
def imRowL (row : List GaussianInt) (b : GaussianInt) : List ℤ :=
  row.flatMap (fun a => [a.im, a.re]) ++ [-b.im]
def rowsL (M : List (List GaussianInt)) (b : List GaussianInt) : List (List ℤ) :=
  M.zipIdx.flatMap (fun q => [reRowL q.1 (b.getD q.2 0), imRowL q.1 (b.getD q.2 0)])

lemma zipIdx_ofFn {β : Type} {n : ℕ} (f : Fin n → β) :
    (List.ofFn f).zipIdx = List.ofFn (fun i => (f i, (i : ℕ))) := by
  apply List.ext_getElem <;> simp [List.getElem_zipIdx]

lemma rowsL_eq (p : IntCBP) : rowsL (Mof p) (bof p) = realRows p := by
  simp only [rowsL,Mof,bof,zipIdx_ofFn,realRows,List.flatMap_def,List.map_ofFn,
    Function.comp_def,reRowL,imRowL,reRow,imRow]
  congr; funext r
  simp

variable {α : Type} {e : α → List Bool}

lemma partsTM : PolyTM encGaussianInt (encCat encInt encInt) (fun a => (a.re,a.im)) :=
  PolyTM.reindex fun _ => rfl
lemma reTM : PolyTM encGaussianInt encInt (fun a => a.re) := by
  have h := PolyTM.comp partsTM (PolyTM.fst_cat (eb := encInt) splitEncInt)
  exact PolyTM.of_eq (fun _ => rfl) h
lemma imTM : PolyTM encGaussianInt encInt (fun a => a.im) := by
  have h := PolyTM.comp partsTM (PolyTM.snd_cat (eb := encInt) splitEncInt)
  exact PolyTM.of_eq (fun _ => rfl) h

lemma twoTM {f g : α → ℤ} (hf : PolyTM e encInt f) (hg : PolyTM e encInt g) :
    PolyTM e (encList encInt) (fun a => [f a, g a]) :=
  PolyTM.comp₂ hf (PolyTM.comp₂ hg (PolyTM.const e (encList encInt) []) (PolyTM.listCons encInt))
    (PolyTM.listCons encInt)

lemma oneTM {f : α → ℤ} (hf : PolyTM e encInt f) : PolyTM e (encList encInt) (fun a => [f a]) :=
  PolyTM.comp₂ hf (PolyTM.const e (encList encInt) []) (PolyTM.listCons encInt)

lemma reRowTM : PolyTM (encProd (encList encGaussianInt) encGaussianInt) (encList encInt)
    (fun q => reRowL q.1 q.2) := by
  have fm := s2p_flatMap0 splitEncGaussianInt (fl := fun q : List GaussianInt × GaussianInt => q.1)
    (PolyTM.fst (ec := encGaussianInt)) (twoTM reTM (imTM.comp PolyTM.intNeg))
  have t := oneTM (((PolyTM.snd (eb := encList encGaussianInt) (ec := encGaussianInt)).comp reTM).comp
    PolyTM.intNeg)
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.comp₂ fm t (PolyTM.listAppend encInt))

lemma imRowTM : PolyTM (encProd (encList encGaussianInt) encGaussianInt) (encList encInt)
    (fun q => imRowL q.1 q.2) := by
  have fm := s2p_flatMap0 splitEncGaussianInt (fl := fun q : List GaussianInt × GaussianInt => q.1)
    (PolyTM.fst (ec := encGaussianInt)) (twoTM imTM reTM)
  have t := oneTM (((PolyTM.snd (eb := encList encGaussianInt) (ec := encGaussianInt)).comp imTM).comp
    PolyTM.intNeg)
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.comp₂ fm t (PolyTM.listAppend encInt))

lemma rowsTM : PolyTM (encProd (encList (encList encGaussianInt)) (encList encGaussianInt))
    (encList (encList encInt)) (fun q => rowsL q.1 q.2) := by
  let E := encProd (encList encGaussianInt) (encCat (encList encGaussianInt) encNat)
  have hrow : PolyTM E (encList encGaussianInt) (fun q => q.2.1) :=
    PolyTM.comp PolyTM.snd (PolyTM.fst_cat (splitEncList splitEncGaussianInt))
  have hb : PolyTM E encGaussianInt (fun q => q.1.getD q.2.2 0) :=
    PolyTM.comp₂ PolyTM.fst (PolyTM.comp PolyTM.snd (PolyTM.snd_cat (splitEncList splitEncGaussianInt)))
      (PolyTM.listGetD splitEncGaussianInt 0)
  have hre := PolyTM.comp₂ hrow hb reRowTM
  have him := PolyTM.comp₂ hrow hb imRowTM
  have hf : PolyTM E (encList (encList encInt))
      (fun q => [reRowL q.2.1 (q.1.getD q.2.2 0), imRowL q.2.1 (q.1.getD q.2.2 0)]) :=
    PolyTM.comp₂ hre (PolyTM.comp₂ him (PolyTM.const E (encList (encList encInt)) [])
      (PolyTM.listCons (encList encInt))) (PolyTM.listCons (encList encInt))
  have h := s2p_flatMapOn (HasPolySplitter.append (splitEncList splitEncGaussianInt) splitEncNat)
    (fun (b : List GaussianInt) (q : List GaussianInt × ℕ) =>
      [reRowL q.1 (b.getD q.2 0), imRowL q.1 (b.getD q.2 0)])
    PolyTM.snd (PolyTM.comp PolyTM.fst (PolyTM.listZipIdx (splitEncList splitEncGaussianInt))) hf
  exact PolyTM.of_eq (fun _ => rfl) h

/-! ### The verifier -/

abbrev EX := encProd IntCBP.code (_root_.id : List Bool → List Bool)
abbrev eQ := encProd s2pEL encBool

def gen (x : IntCBP × List Bool) : Option (List (SLP × Bool)) := some (answers x.1 (decode x.2))

theorem genTM : PolyTM EX (encOption (encList (encProd encodeSLP encBool))) gen := by
  have hp : PolyTM EX IntCBP.code Prod.fst := PolyTM.fst
  have hP := hp.comp parseTM
  have hC : PolyTM EX encNat (fun x => x.1.cols) :=
    (hP.comp (PolyTM.fst_cat splitEncUnary)).comp PolyTM.unaryToNat
  have h1 := hP.comp (PolyTM.snd_cat splitEncUnary)
  have hM : PolyTM EX (encList (encList encGaussianInt)) (fun x => Mof x.1) :=
    h1.comp (PolyTM.fst_cat (splitEncList (splitEncList splitEncGaussianInt)))
  have h2 := h1.comp (PolyTM.snd_cat (splitEncList (splitEncList splitEncGaussianInt)))
  have hb : PolyTM EX (encList encGaussianInt) (fun x => bof x.1) :=
    h2.comp (PolyTM.fst_cat (splitEncList splitEncGaussianInt))
  have hcap : PolyTM EX encInt (fun x => (x.1.cap : ℤ)) :=
    (h2.comp (PolyTM.snd_cat (splitEncList splitEncGaussianInt))).comp PolyTM.intOfNat
  have hN : PolyTM EX encNat (fun x => x.1.code.length) :=
    (hp.comp (PolyTM.reindex (ea := IntCBP.code) (eb := _root_.id) (f := IntCBP.code)
      fun _ => rfl)).comp PolyTM.listLength
  have hk : PolyTM EX encNat (fun x => kk x.1) :=
    (hp.comp IntCBP.code_precision).comp (PolyTM.natAddConst 1)
  have hBp : PolyTM EX encNat (fun x => bp x.1) := hk.comp PolyTM.natBitLen
  have hB0 : PolyTM EX encNat (fun x => b0 x.1) := hN.comp (PolyTM.natAddConst 1)
  have len (x : IntCBP × List Bool) : x.1.code.length + 1 ≤ (EX x).length := by
    simp only [EX,encProd,encPair_length]; omega
  have hRC := PolyTM.listRange hC Polynomial.X fun x => by
    simpa using (x.1.shape.1).trans (Nat.le_of_succ_le (len x))
  have hR0 := PolyTM.listRange hB0 Polynomial.X fun x => by simpa [b0] using len x
  obtain ⟨Q,hQ⟩ := PolyTM.output_poly hk
  have hRp := PolyTM.listRange hBp Q fun x =>
    (natBitLen_le_encNat_length _).trans (hQ x)
  have hrows := PolyTM.comp₂ hM hb rowsTM
  have hL : PolyTM (encProd encNat encNat) (encList eQ)
      (fun q => [(sufL q.1 q.2,false),(sufN q.1 q.2,false)]) :=
    PolyTM.comp₂ (PolyTM.pair sufLTM (PolyTM.const _ encBool false))
      (PolyTM.comp₂ (PolyTM.pair sufNTM (PolyTM.const _ encBool false))
        (PolyTM.const _ (encList eQ) []) (PolyTM.listCons eQ)) (PolyTM.listCons eQ)
  have hfm := s2p_flatMapOn splitEncNat
    (fun (C j : ℕ) => [(sufL C j,false),(sufN C j,false)]) hC hRC hL
  have hB := PolyTM.pair (sufBTM hRC hR0 hRp hC hBp hk hB0 hcap) (PolyTM.const EX encBool false)
  have hE := PolyTM.pair (sufETM hR0 hRp hC hB0 hBp hk hrows) (PolyTM.const EX encBool false)
  have hrest := PolyTM.comp₂ hfm (PolyTM.comp₂ hB (PolyTM.comp₂ hE (PolyTM.const EX (encList eQ) [])
    (PolyTM.listCons eQ)) (PolyTM.listCons eQ)) (PolyTM.listAppend eQ)
  have hq := PolyTM.comp₂ (PolyTM.const EX eQ (([] : List G),true)) hrest (PolyTM.listCons eQ)
  have hW : PolyTM EX s2pEL (fun x => decode x.2) := by
    have h := PolyTM.comp (PolyTM.snd (eb := IntCBP.code) (ec := _root_.id)) decodeTM
    exact PolyTM.of_eq (fun _ => rfl) h
  have hf : PolyTM (encProd s2pEL eQ) (encProd encodeSLP encBool)
      (fun q => (mk (q.1 ++ q.2.1), q.2.2)) :=
    PolyTM.pair ((PolyTM.comp₂ PolyTM.fst (PolyTM.fst_of PolyTM.snd)
      (PolyTM.listAppend s2pEG)).comp mkTM) (PolyTM.snd_of PolyTM.snd)
  have hm := PolyTM.comp₂ hW hq (PolyTM.listMap (HasPolySplitter.prod splitEncBool)
    (f := fun (W : List G) (q : List G × Bool) => (mk (W ++ q.1), q.2)) hf)
  refine PolyTM.of_eq (fun x => ?_) (hm.comp (PolyTM.some _))
  simp only [gen,answers,queries,rest,sufBR_range,sufER_range,rowsL_eq,Function.comp_apply]

theorem intCBP_oracle : OracleNP posSLP intCBP := by
  obtain ⟨P,hP⟩ := witness_poly
  exact ⟨{
    gen := gen
    polyTime := genTM
    bound := P
    sound := fun x w qs h hq => by
      simp only [gen] at h
      obtain rfl := Option.some.inj h
      exact answers_sound x (decode w) hq
    complete := fun x hx => by
      obtain ⟨w,hw,ok⟩ := hP x hx
      exact ⟨w,hw,_,rfl,ok⟩ }⟩

end Hull.Rel

namespace Hull

/-- Translation with perimeter cost is in `NP^PosSLP`, for both piece families. -/
theorem perimeter_upper (f : Family) : OracleNP posSLP (problem .translation .perimeter f) :=
  perimeter_oracle Rel.intCBP_oracle f

/-- `NP^PosSLP` is exactly the class of problems with a fixed-length guess and one integer CBP query. -/
theorem oracle_iff_guess (a : Problem) : OracleNP posSLP a ↔ Guess intCBP a :=
  cbp_characterization Rel.intCBP_oracle a

/-- The classification with the `NP^PosSLP` upper bound for the perimeter discharged. -/
theorem classification_of_lower
    (area : Reduces etr (problem .translation .area .convex))
    (square : Reduces etr Cuts.squarePacking)
    (lower : ∀ a, Guess intCBP a → Reduces a (problem .translation .perimeter .convex)) :
    Classification :=
  classification_of_reductions area square lower Rel.intCBP_oracle

end Hull
#print axioms Hull.Rel.intCBP_oracle
#print axioms Hull.classification_of_lower
#print axioms Hull.perimeter_upper
#print axioms Hull.oracle_iff_guess
