import PackSystem
open ConnLean
namespace Hull

lemma enc_nat_bound {x k : ℕ} (h : x ≤ 2^k) : (encNat x).length ≤ 2*k+3 := by
  have t := natBitLen_mono h
  rw [natBitLen_two_pow] at t
  have := encNat_length_le x
  omega

lemma enc_int_bound {x : ℤ} {k : ℕ} (h : |x| ≤ 2^k) : (encInt x).length ≤ 2*k+4 := by
  have b : x.natAbs ≤ 2^k := by
    have g : (x.natAbs:ℤ) ≤ 2^k := by simpa using h
    exact_mod_cast g
  simp only [encInt,List.length_cons]
  have := enc_nat_bound b
  omega

lemma Short.length {x : GaussianInt} {k : ℕ} (h : Short k x) :
    (encGaussianInt x).length ≤ 4*k+8 := by
  rw [encGaussianInt,List.length_append]
  have := enc_int_bound h.1
  have := enc_int_bound h.2
  omega

lemma fin_length {α : Type} (e : α → List Bool) {n M : ℕ} {v : Fin n → α}
    (h : ∀ i, (e (v i)).length ≤ M) :
    (encFinFun e v).length ≤ 1+n*(M+1) := by
  have t := encList_length_le_of_bound e (List.ofFn v) M (by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact h i)
  simpa [encFinFun] using t

def systemLength (r c k : ℕ) :=
  c+1+(1+r*(1+c*(4*k+8+1)+1))+(1+r*(4*k+8+1))+(2*k+3)

lemma IntCBP.length {p : IntCBP} {k : ℕ} (h : p.short k) :
    p.code.length ≤ systemLength p.rows p.cols k := by
  have m := fin_length (encFinFun encGaussianInt) (v := p.mat) fun r =>
    fin_length encGaussianInt (v := p.mat r) fun i => (h.1 r i).length
  have b := fin_length encGaussianInt (v := p.rhs) fun r => (h.2.1 r).length
  have a := enc_nat_bound h.2.2
  simp only [code,List.length_append,encUnary,List.length_replicate,List.length_cons,
    List.length_nil,systemLength]
  omega

namespace Tensor

def answers {a : ℕ} (q : Fin a → SLP × Bool) := encFinFun (encProd encodeSLP encBool) q

lemma answer_bound {a : ℕ} (q : Fin a → SLP × Bool) :
    a + ∑ i, (q i).1.numGates ≤ (answers q).length := by
  let e := encProd encodeSLP encBool
  have gate (x : SLP × Bool) : x.1.numGates ≤ (e x).length := by
    have t := encList_length_ge (fun k : Fin x.1.numGates => encSLPGate (x.1.gates k))
      (List.finRange x.1.numGates)
    rw [List.length_finRange] at t
    simp only [e,encProd,encPair_length,encodeSLP,List.length_append]
    omega
  have len (l : List (SLP × Bool)) :
      l.length + (l.map fun x => x.1.numGates).sum ≤ (encList e l).length := by
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [encList,List.length_cons,List.length_append,List.map_cons,List.sum_cons]
      have := gate x
      omega
  simpa only [answers,encFinFun,e,List.length_ofFn,List.map_ofFn,List.sum_ofFn,Function.comp_apply]
    using len (List.ofFn q)

def groupsMax (s : ℕ) := (18*s+36)*s+144*s

lemma size_bound {a : ℕ} (q : Fin a → SLP × Bool) :
    sizeBound q ≤ groupsMax (answers q).length := by
  let s := (answers q).length
  have h : a + ∑ i, (q i).1.numGates ≤ s := answer_bound q
  have b : ∑ i, (q i).1.numGates ≤ s := by omega
  calc
    _ ≤ ∑ i, ((18*s+36)*(q i).1.numGates+144) := by
      apply Finset.sum_le_sum
      intro i hi
      have t := (Finset.single_le_sum (f := fun j => (q j).1.numGates)
        (fun _ _ => Nat.zero_le _) hi).trans b
      unfold groupBound
      nlinarith
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,smul_eq_mul,mul_comm a]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ b) (Nat.mul_le_mul_left _ (by omega))

end Hull.Tensor
#print axioms Hull.Tensor.size_bound
