import ContextTM

open ConnLean
open private PolyTM.ratNum PolyTM.ratDen from ConnLean.TM2Std
namespace Hull.QF
variable {D : Type} {e : Context D} {n : D → ℕ}

def Arity (e : Context D) (n : D → ℕ) :=
  Fast e (encList encNat) (fun d => List.range (n d))
def Builds (e : Context D) {n : D → ℕ} (a : ∀ d, Term (n d)) :=
  Fast e encPoly (fun d => flatten (a d).p) ∧ Fast e encNat (fun d => (a d).d)
def Writes (e : Context D) {n : D → ℕ} (a : ∀ d, QFFormula (n d)) :=
  Fast e _root_.id (fun d => encQFFormula (a d))

lemma Arity.litTM (h : Arity e n) {z : D → ℤ} (hz : Fast e encInt z) :
    Fast e encPoly (fun d => flatten (lit (n := n d) (z d))) := by
  refine ((Fast.two h hz rawSmConstR_polyTM).sing).of_eq fun d => ?_
  simp [lit,flatten,flattenMon,rawSmConstR,List.ofFn_const]

namespace Builds
variable {a b : ∀ d, Term (n d)}

lemma rat (h : Arity e n) {z : D → ℚ} (hz : Fast e encRat z) :
    Builds e (fun d => Term.rat (n := n d) (z d)) :=
  ⟨h.litTM (hz.comp PolyTM.ratNum),hz.comp PolyTM.ratDen⟩

lemma var (h : Arity e n) {z : ∀ d, Fin (n d)} (hz : Fast e encNat (fun d => (z d).val)) :
    Builds e (fun d => Term.var (z d)) := by
  refine ⟨?_, Fast.const _ _ 1⟩
  refine ((Fast.two h ((Fast.const e encInt 1).pair hz) rawSmLinearR_polyTM).sing).of_eq
    fun d => ?_
  change [rawSmLinearR (List.range (n d)) 1 (z d).val] =
    [(1, List.ofFn (fun i : Fin (n d) => if i = z d then 1 else 0))]
  unfold rawSmLinearR
  congr 2
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [Fin.ext_iff]

lemma mul (ha : Builds e a) (hb : Builds e b) : Builds e (fun d => a d * b d) :=
  ⟨(ha.1.two hb.1 product_tm).of_eq (fun _ => (flatten_mul _ _).symm),
   ha.2.two hb.2 PolyTM.natMul⟩

lemma neg (h : Arity e n) (ha : Builds e a) : Builds e (fun d => -a d) :=
  ⟨((h.litTM (Fast.const _ _ (-1))).two ha.1 product_tm).of_eq
    (fun _ => (flatten_mul _ _).symm),ha.2⟩

lemma add (h : Arity e n) (ha : Builds e a) (hb : Builds e b) :
    Builds e (fun d => a d + b d) := by
  refine ⟨?_,ha.2.two hb.2 PolyTM.natMul⟩
  have l := (h.litTM (hb.2.comp PolyTM.intOfNat)).two ha.1 product_tm
  have r := (h.litTM (ha.2.comp PolyTM.intOfNat)).two hb.1 product_tm
  refine (l.two r (PolyTM.listAppend _)).of_eq fun d => ?_
  change _ = flatten (mulPoly (lit (b d).d) (a d).p ++ mulPoly (lit (a d).d) (b d).p)
  have hh (p q : SparsePoly (n d)) : flatten (p ++ q) = flatten p ++ flatten q :=
    List.map_append
  rw [hh,flatten_mul,flatten_mul]

lemma sub (h : Arity e n) (ha : Builds e a) (hb : Builds e b) :
    Builds e (fun d => a d - b d) := ha.add h (hb.neg h)

lemma eq (h : Arity e n) (ha : Builds e a) (hb : Builds e b) :
    Writes e (fun d => (a d).eq (b d)) := by
  refine (((ha.sub h hb).1.comp rawAtomEqZeroBits_polyTM).comp bits_of_encBits).of_eq fun d => ?_
  simp only [rawAtomEqZeroBits, id,enc_flatten]
  rfl

lemma le (h : Arity e n) (ha : Builds e a) (hb : Builds e b) :
    Writes e (fun d => (a d).le (b d)) := by
  refine (((hb.sub h ha).1.comp rawAtomGeZeroBits_polyTM).comp bits_of_encBits).of_eq fun d => ?_
  simp only [rawAtomGeZeroBits, id,enc_flatten]
  rfl

end Builds
end Hull.QF
#print axioms Hull.QF.Builds.le
