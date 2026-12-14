import Algebra

open ConnLean
namespace Hull.QF

abbrev RawPoly := List RawMonomial
abbrev encPoly := encList encRawMonomial
abbrev encExponents := encList encUnary

def addExponents (a b : List ℕ) :=
  (List.range a.length).map fun i => a.getD i 0 + b.getD i 0

lemma unaryAdd_tm : PolyTM (encProd encUnary encUnary) encUnary (fun p => p.1+p.2) := by
  refine PolyTM.natToUnary (PolyTM.comp₂ (PolyTM.fst.comp PolyTM.unaryToNat)
    (PolyTM.snd.comp PolyTM.unaryToNat) PolyTM.natAdd) Polynomial.X ?_
  intro p
  simp only [Polynomial.eval_X,encProd_length,encUnary,List.length_append,List.length_replicate,
    List.length_cons,List.length_nil]
  omega

lemma addExponents_tm : PolyTM (encProd encExponents encExponents) encExponents
    (fun p => addExponents p.1 p.2) := by
  let E := encProd encExponents encExponents
  have hr : PolyTM E (encList encNat) (fun p => List.range p.1.length) := by
    refine PolyTM.listRange (PolyTM.fst.comp (PolyTM.listLen splitEncUnary)) Polynomial.X ?_
    intro p
    rw [Polynomial.eval_X]
    exact le_trans (Nat.le_of_succ_le (encList_length_ge _ _)) (left_le_encProd_length _ _ p)
  have a : PolyTM (encProd E encNat) E Prod.fst := PolyTM.fst
  have m : PolyTM (encProd E encNat) encUnary
      (fun p => p.1.1.getD p.2 0 + p.1.2.getD p.2 0) :=
    PolyTM.comp₂ (PolyTM.comp₂ a.fst_of PolyTM.snd (PolyTM.listGetD splitEncUnary 0))
      (PolyTM.comp₂ a.snd_of PolyTM.snd (PolyTM.listGetD splitEncUnary 0)) unaryAdd_tm
  exact ((PolyTM.id E).pair hr).comp (PolyTM.listMap splitEncNat
    (f := fun p i => p.1.getD i 0 + p.2.getD i 0) m)

def monProduct (a b : RawMonomial) : RawMonomial := (a.1*b.1, addExponents a.2 b.2)

lemma monProduct_tm : PolyTM (encProd encRawMonomial encRawMonomial) encRawMonomial
    (fun p => monProduct p.1 p.2) := by
  have h : PolyTM encRawMonomial encInt Prod.fst := splitEncInt.fst_concat
  have g : PolyTM encRawMonomial encExponents Prod.snd := splitEncInt.snd_concat
  exact (PolyTM.comp₂ (PolyTM.fst.comp h) (PolyTM.snd.comp h) PolyTM.intMul).concat
    (PolyTM.comp₂ (PolyTM.fst.comp g) (PolyTM.snd.comp g) addExponents_tm)

def product (p q : RawPoly) := p.flatMap fun a => q.map (monProduct a)

lemma product_tm : PolyTM (encProd encPoly encPoly) encPoly
    (fun p => product p.1 p.2) := by
  have h : PolyTM (encProd encPoly encRawMonomial) encPoly
      (fun p => p.1.map (monProduct p.2)) :=
    PolyTM.swap.comp (PolyTM.listMap splitEncRawMonomial (f := monProduct) monProduct_tm)
  exact PolyTM.swap.comp (PolyTM.listFlatMap splitEncRawMonomial
    (f := fun (l : RawPoly) a => l.map (monProduct a)) h)

variable {n : ℕ}
def flattenMon (a : SparseMonomial n) : RawMonomial := (a.coeff,List.ofFn a.exps)
def flatten (p : SparsePoly n) := p.map flattenMon

lemma flatten_mulMon (a b : SparseMonomial n) :
    flattenMon (mulMon a b) = monProduct (flattenMon a) (flattenMon b) := by
  unfold flattenMon monProduct mulMon addExponents
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.length_ofFn] at hi
    simp [List.getD_eq_getElem?_getD,List.getElem?_ofFn,hi]

lemma flatten_mul (p q : SparsePoly n) : flatten (mulPoly p q) = product (flatten p) (flatten q) := by
  induction p with
  | nil => simp [flatten,mulPoly,product]
  | cons a p ih =>
    change flatten (q.map (mulMon a) ++ mulPoly p q) =
      (flatten q).map (monProduct (flattenMon a)) ++ product (flatten p) (flatten q)
    rw [← ih]
    simp [flatten,List.map_map,Function.comp_def,flatten_mulMon]

lemma enc_flatten (p : SparsePoly n) : encPoly (flatten p) = encSparsePoly p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change true :: (encSparseMonomial a ++ encPoly (flatten p)) = _
    rw [ih]; rfl
end Hull.QF
#print axioms Hull.QF.product_tm
