import SLPTM
import SLPDefect
open ConnLean
namespace Hull.Rel

/-! Machines for the query blocks. Digit positions come from explicit lists, and the
    blocks agree with `sufB`/`sufE` once those lists are `range`. -/

def entryR (R : List ℕ) (C B0 ρ κ : ℕ) (m : ℤ) : List G :=
  intR R B0 m ++ [(4,1,2 + ρ*rowLen C B0 + κ*(3*B0+5) + (3*B0+3) + (2*C+1-κ)),(2,1,3*B0+5)]

def rowR (R : List ℕ) (C B0 ρ : ℕ) (row : List ℤ) : List G :=
  (0,0,0) :: (row.zipIdx.flatMap (fun p => entryR R C B0 ρ p.2 p.1) ++ [(4,1,1),(2,1,rowLen C B0)])

def sufER (R Rp : List ℕ) (C B0 Bp k : ℕ) (rows : List (List ℤ)) : List G :=
  (0,0,0) :: (rows.zipIdx.flatMap (fun p => rowR R C B0 p.2 p.1) ++ powR Rp Bp k ++
    [(4,1,5*Bp+2),(4,rows.length*rowLen C B0+5*Bp+4,rows.length*rowLen C B0+5*Bp+4),(3,2,1)])

lemma sufER_range (C B0 Bp k : ℕ) (rows : List (List ℤ)) :
    sufER (List.range B0) (List.range Bp) C B0 Bp k rows = sufE C B0 Bp k rows := rfl

def sufBR (RC R Rp : List ℕ) (C Bp k B0 : ℕ) (cap : ℤ) : List G :=
  ((0,0,0) :: RC.map (fun _ => (2,1,3*C+2))) ++ powR Rp Bp k ++ [(4,1,5*Bp+2)] ++ intR R B0 cap ++
    [(4,1,3*B0+5),(1,0,0),(2,1,2),(4,1,C+5*Bp+3*B0+10),(3,3*B0+8,1)]

lemma sufBR_range (C Bp k B0 : ℕ) (cap : ℤ) :
    sufBR (List.range C) (List.range B0) (List.range Bp) C Bp k B0 cap = sufB C Bp k B0 cap := by
  simp [sufBR,sufB,accGates,powR_range,intR_range,List.map_const']

variable {α : Type} {e : α → List Bool}

lemma addTM {f g : α → ℕ} (hf : PolyTM e encNat f) (hg : PolyTM e encNat g) :
    PolyTM e encNat (fun a => f a + g a) := PolyTM.comp₂ hf hg PolyTM.natAdd
lemma mulTM {f g : α → ℕ} (hf : PolyTM e encNat f) (hg : PolyTM e encNat g) :
    PolyTM e encNat (fun a => f a * g a) := PolyTM.comp₂ hf hg PolyTM.natMul
lemma subTM {f g : α → ℕ} (hf : PolyTM e encNat f) (hg : PolyTM e encNat g) :
    PolyTM e encNat (fun a => f a - g a) := PolyTM.comp₂ hf hg PolyTM.natSub
lemma linTM {f : α → ℕ} (hf : PolyTM e encNat f) (a b : ℕ) :
    PolyTM e encNat (fun x => a * f x + b) := (hf.comp (PolyTM.natMulConst a)).comp (PolyTM.natAddConst b)
lemma cTM (c : ℕ) : PolyTM e encNat (fun _ => c) := PolyTM.const e encNat c

lemma nilTM : PolyTM e s2pEL (fun _ => []) := PolyTM.const e s2pEL []

lemma rowLenTM {fC fB : α → ℕ} (hC : PolyTM e encNat fC) (hB : PolyTM e encNat fB) :
    PolyTM e encNat (fun a => rowLen (fC a) (fB a)) :=
  PolyTM.of_eq (fun _ => rfl) ((mulTM (linTM hC 2 1) (linTM hB 3 5)).comp (PolyTM.natAddConst 3))

/-- The context `(R, C, B0)`. -/
abbrev eK : List ℕ × ℕ × ℕ → List Bool := encProd (encList encNat) (encProd encNat encNat)

lemma entryTM : PolyTM (encProd (encProd eK encNat) (encCat encInt encNat)) s2pEL
    (fun q => entryR q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2.2 q.2.1) := by
  let E := encProd (encProd eK encNat) (encCat encInt encNat)
  have hK : PolyTM E eK (fun q => q.1.1) := PolyTM.fst_of PolyTM.fst
  have hR : PolyTM E (encList encNat) (fun q => q.1.1.1) := PolyTM.fst_of hK
  have hC : PolyTM E encNat (fun q => q.1.1.2.1) := PolyTM.fst_of (PolyTM.snd_of hK)
  have hB : PolyTM E encNat (fun q => q.1.1.2.2) := PolyTM.snd_of (PolyTM.snd_of hK)
  have hρ : PolyTM E encNat (fun q => q.1.2) := PolyTM.snd_of PolyTM.fst
  have hm : PolyTM E encInt (fun q => q.2.1) := PolyTM.comp PolyTM.snd (PolyTM.fst_cat splitEncInt)
  have hκ : PolyTM E encNat (fun q => q.2.2) := PolyTM.comp PolyTM.snd (PolyTM.snd_cat splitEncInt)
  have v := addTM (addTM (addTM (addTM (cTM 2) (mulTM hρ (rowLenTM hC hB))) (mulTM hκ (linTM hB 3 5)))
    (linTM hB 3 3)) (subTM (linTM hC 2 1) hκ)
  have t := s2p_c (s2p_g (cTM 4) (cTM 1) v) (s2p_c (s2p_g (cTM 2) (cTM 1) (linTM hB 3 5)) nilTM)
  exact PolyTM.of_eq (fun q => rfl) (s2p_app (intRTM hB hm hR) t)

lemma rowTM : PolyTM (encProd eK (encCat (encList encInt) encNat)) s2pEL
    (fun q => rowR q.1.1 q.1.2.1 q.1.2.2 q.2.2 q.2.1) := by
  let E := encProd eK (encCat (encList encInt) encNat)
  have hK : PolyTM E eK Prod.fst := PolyTM.fst
  have hC : PolyTM E encNat (fun q => q.1.2.1) := PolyTM.fst_of (PolyTM.snd_of hK)
  have hB : PolyTM E encNat (fun q => q.1.2.2) := PolyTM.snd_of (PolyTM.snd_of hK)
  have hρ : PolyTM E encNat (fun q => q.2.2) :=
    PolyTM.comp PolyTM.snd (PolyTM.snd_cat (splitEncList splitEncInt))
  have hrow : PolyTM E (encList encInt) (fun q => q.2.1) :=
    PolyTM.comp PolyTM.snd (PolyTM.fst_cat (splitEncList splitEncInt))
  have fm := s2p_flatMapOn (HasPolySplitter.append splitEncInt splitEncNat)
    (fun (c : (List ℕ × ℕ × ℕ) × ℕ) (p : ℤ × ℕ) => entryR c.1.1 c.1.2.1 c.1.2.2 c.2 p.2 p.1)
    (PolyTM.pair hK hρ) (PolyTM.comp hrow (PolyTM.listZipIdx splitEncInt)) entryTM
  have t := s2p_c (s2p_g (cTM 4) (cTM 1) (cTM 1)) (s2p_c (s2p_g (cTM 2) (cTM 1) (rowLenTM hC hB)) nilTM)
  exact PolyTM.of_eq (fun q => rfl) (s2p_c (PolyTM.const E s2pEG (0,0,0)) (s2p_app fm t))

lemma sufETM {fR fRp : α → List ℕ} {fC fB0 fBp fk : α → ℕ} {frows : α → List (List ℤ)}
    (hR : PolyTM e (encList encNat) fR) (hRp : PolyTM e (encList encNat) fRp)
    (hC : PolyTM e encNat fC) (hB0 : PolyTM e encNat fB0) (hBp : PolyTM e encNat fBp)
    (hk : PolyTM e encNat fk) (hrows : PolyTM e (encList (encList encInt)) frows) :
    PolyTM e s2pEL (fun a => sufER (fR a) (fRp a) (fC a) (fB0 a) (fBp a) (fk a) (frows a)) := by
  have fm := s2p_flatMapOn (HasPolySplitter.append (splitEncList splitEncInt) splitEncNat)
    (fun (c : List ℕ × ℕ × ℕ) (p : List ℤ × ℕ) => rowR c.1 c.2.1 c.2.2 p.2 p.1)
    (PolyTM.pair hR (PolyTM.pair hC hB0))
    (PolyTM.comp hrows (PolyTM.listZipIdx (splitEncList splitEncInt))) rowTM
  have len := PolyTM.comp hrows (PolyTM.listLen (splitEncList splitEncInt))
  have X := addTM (addTM (mulTM len (rowLenTM hC hB0)) (linTM hBp 5 0)) (cTM 4)
  have t := s2p_c (s2p_g (cTM 4) (cTM 1) (linTM hBp 5 2))
    (s2p_c (s2p_g (cTM 4) X X) (s2p_c (s2p_g (cTM 3) (cTM 2) (cTM 1)) nilTM))
  exact PolyTM.of_eq (fun a => rfl)
    (s2p_c (PolyTM.const e s2pEG (0,0,0)) (s2p_app (s2p_app fm (powRTM hBp hk hRp)) t))

lemma sufBTM {fRC fR fRp : α → List ℕ} {fC fBp fk fB0 : α → ℕ} {fcap : α → ℤ}
    (hRC : PolyTM e (encList encNat) fRC) (hR : PolyTM e (encList encNat) fR)
    (hRp : PolyTM e (encList encNat) fRp) (hC : PolyTM e encNat fC) (hBp : PolyTM e encNat fBp)
    (hk : PolyTM e encNat fk) (hB0 : PolyTM e encNat fB0) (hcap : PolyTM e encInt fcap) :
    PolyTM e s2pEL (fun a => sufBR (fRC a) (fR a) (fRp a) (fC a) (fBp a) (fk a) (fB0 a) (fcap a)) := by
  have hg : PolyTM (encProd encNat encNat) s2pEG (fun q => (2,1,3*q.1+2)) :=
    s2p_g (cTM 2) (cTM 1) (linTM PolyTM.fst 3 2)
  have acc := s2p_c (PolyTM.const e s2pEG (0,0,0))
    (PolyTM.comp₂ hC hRC (PolyTM.listMap splitEncNat (f := fun C (_ : ℕ) => ((2,1,3*C+2) : G)) hg))
  have t := s2p_c (s2p_g (cTM 4) (cTM 1) (linTM hB0 3 5)) (s2p_c (s2p_g (cTM 1) (cTM 0) (cTM 0))
    (s2p_c (s2p_g (cTM 2) (cTM 1) (cTM 2))
      (s2p_c (s2p_g (cTM 4) (cTM 1) (addTM (addTM hC (linTM hBp 5 0)) (linTM hB0 3 10)))
        (s2p_c (s2p_g (cTM 3) (linTM hB0 3 8) (cTM 1)) nilTM))))
  have h := s2p_app (s2p_app (s2p_app (s2p_app acc (powRTM hBp hk hRp))
    (s2p_c (s2p_g (cTM 4) (cTM 1) (linTM hBp 5 2)) nilTM)) (intRTM hB0 hcap hR)) t
  refine PolyTM.of_eq (fun a => ?_) h
  simp only [sufBR]
  ring_nf

lemma sufLTM : PolyTM (encProd encNat encNat) s2pEL (fun q => sufL q.1 q.2) :=
  PolyTM.of_eq (fun _ => rfl) (s2p_c (s2p_g (cTM 0) (cTM 0) (cTM 0))
    (s2p_c (s2p_g (cTM 3) (cTM 1) (subTM (linTM PolyTM.fst 3 2) PolyTM.snd)) nilTM))

lemma sufNTM : PolyTM (encProd encNat encNat) s2pEL (fun q => sufN q.1 q.2) := by
  let E := encProd encNat encNat
  have a : PolyTM E encNat (fun q => 2*q.1+1-2*q.2) :=
    subTM (linTM PolyTM.fst 2 1) (linTM PolyTM.snd 2 0)
  have b : PolyTM E encNat (fun q => 3*q.1+4-q.2) := subTM (linTM PolyTM.fst 3 4) PolyTM.snd
  have h := s2p_c (s2p_g (cTM 4) a a) (s2p_c (s2p_g (cTM 4) a a) (s2p_c (s2p_g (cTM 2) (cTM 2) (cTM 1))
    (s2p_c (s2p_g (cTM 4) b b) (s2p_c (s2p_g (cTM 3) (cTM 2) (cTM 1)) nilTM))))
  refine PolyTM.of_eq (fun q => ?_) h
  simp only [sufN]

end Hull.Rel
#print axioms Hull.Rel.sufETM
#print axioms Hull.Rel.sufBTM
#print axioms Hull.Rel.sufNTM
