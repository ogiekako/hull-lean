import ChoiceTM
open ConnLean
namespace Hull.Difference
open QF

lemma ratTM : PolyTM encRat (encCat encInt encNat) (fun q => (q.num,q.den)) :=
  PolyTM.reindex fun _ => rfl
lemma numTM : PolyTM encRat encInt Rat.num := ratTM.comp (splitEncInt.fst_concat (eb:=encNat))
lemma denTM : PolyTM encRat encNat Rat.den := ratTM.comp (splitEncInt.snd_concat (eb:=encNat))

variable {D : Type} {e : Context D} {a b c : D → ℚ} {m : D → ℕ}

lemma cutXTM (ha : Fast e encRat a) (hb : Fast e encRat b) (hc : Fast e encRat c) :
    Fast e encInt (fun x => cutX (a x) (b x) (c x)) :=
  ((ha.comp numTM).two (hb.comp (denTM.comp PolyTM.intOfNat)) PolyTM.intMul).two
    (hc.comp (denTM.comp PolyTM.intOfNat)) PolyTM.intMul

lemma cutRhsTM (hm : Fast e encNat m) (ha : Fast e encRat a) (hb : Fast e encRat b)
    (hc : Fast e encRat c) : Fast e encInt (fun x => cutRhs (m x) (a x) (b x) (c x)) :=
  ((cutXTM hc ha hb).two (hm.comp PolyTM.intOfNat) PolyTM.intMul).comp PolyTM.intNeg

lemma sizeCutTM : PolyTM (encProd encNat encR) encNat (fun p => sizeOfCut p.1 p.2) := by
  let E : Context (ℕ × Row) := ⟨_,encProd encNat encR,id⟩
  have h : Fast E (encProd encNat encR) id := ⟨_,PolyTM.id _,fun _ => rfl⟩
  have r := ((h.comp PolyTM.snd).comp PolyTM.snd).comp PolyTM.snd
  have a := r.comp PolyTM.fst
  have b := (r.comp PolyTM.snd).comp PolyTM.fst
  have c := (r.comp PolyTM.snd).comp PolyTM.snd
  have t := (cutRhsTM (h.comp PolyTM.fst) a b c).comp PolyTM.intNatAbs
  have u := (cutXTM a b c).comp PolyTM.intNatAbs
  have v := (cutXTM b a c).comp PolyTM.intNatAbs
  exact ((t.two u PolyTM.natAdd).two v PolyTM.natAdd).realize (PolyTM.id _)

namespace Joined
def T (d : Joined) := d.2.2.2.num.natAbs
def den (d : Joined) := d.2.2.2.den
def S (d : Joined) := height d.1 (den d) (T d) d.2.1
def rows (d : Joined) := d.2.1.length + 4*d.1
def cols (d : Joined) := 2*d.1
def P (d : Joined) := Hoffman.multiplier (rows d) (cols d) d.2.2.1.length (S d) (T d)
def cap (d : Joined) := Hoffman.cap (rows d) (cols d) (S d) (T d) (P d)

lemma nTM : PolyTM encJoined encNat Prod.fst := PolyTM.fst.comp PolyTM.unaryToNat
lemma rowsList : PolyTM encJoined (encList encR) (fun d => d.2.1) := PolyTM.snd.comp PolyTM.fst
lemma edgeList : PolyTM encJoined (encList encLink) (fun d => d.2.2.1) :=
  PolyTM.snd.comp (PolyTM.snd.comp PolyTM.fst)
lemma budget : PolyTM encJoined encRat (fun d => d.2.2.2) :=
  PolyTM.snd.comp (PolyTM.snd.comp PolyTM.snd)
lemma tTM : PolyTM encJoined encNat T := budget.comp (numTM.comp PolyTM.intNatAbs)
lemma dTM : PolyTM encJoined encNat den := budget.comp denTM
lemma rowsTM : PolyTM encJoined encNat rows := by
  have h := PolyTM.comp₂ (rowsList.comp (PolyTM.listLen splitR)) (nTM.comp (PolyTM.natMulConst 4)) PolyTM.natAdd
  exact h
lemma colsTM : PolyTM encJoined encNat cols := nTM.comp (PolyTM.natMulConst 2)

lemma sTM : PolyTM encJoined encNat S := by
  have u := (PolyTM.comp₂ dTM rowsList (PolyTM.listMap splitR (f:=sizeOfCut) sizeCutTM)).comp
    PolyTM.listSumNat
  have t := PolyTM.comp₂ (PolyTM.const _ encNat 2) rowsTM PolyTM.natAdd
  have v := PolyTM.comp₂ t (colsTM.comp (PolyTM.natAddConst 1)) PolyTM.natAdd
  have h := PolyTM.comp₂ (PolyTM.comp₂ v tTM PolyTM.natAdd) u PolyTM.natAdd
  exact h

end Joined
end Hull.Difference
#print axioms Hull.Difference.Joined.sTM
