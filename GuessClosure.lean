import Guess
open ConnLean
namespace Hull.Guess

variable {a b c o : Problem}

lemma post (g : Guess b a) (r : Reduces b c) : Guess c a := by
  obtain ⟨p,f,h,t⟩ := g
  obtain ⟨m⟩ := r
  have u : PolyTM b.code c.code m.map := ⟨m.polyTime⟩
  refine ⟨p,_,h.comp u,fun x => ?_⟩
  simp only [t,Function.comp_apply,m.correct]

lemma polynomialTM (p : Polynomial ℕ) : PolyTM encNat encNat (fun n => p.eval n) := by
  induction p using Polynomial.induction_on with
  | C a => simpa using PolyTM.const encNat encNat a
  | add p q hp hq => simpa using PolyTM.comp₂ hp hq PolyTM.natAdd
  | monomial n a h =>
    apply PolyTM.of_eq _ (PolyTM.comp₂ h (PolyTM.id encNat) PolyTM.natMul)
    intro i
    simp [pow_succ,mul_assoc]

lemma lengthTM (a : Problem) (p : Polynomial ℕ) :
    PolyTM a.code encNat (fun x => p.eval (a.code x).length) := by
  have h : PolyTM a.code id a.code := PolyTM.reindex fun _ => rfl
  exact h.comp (PolyTM.listLength.comp (polynomialTM p))

lemma raw : PolyTM (encList encBool) id id :=
  (PolyTM.reindex (eb:=encBits) (f:=id) (fun x => (WeakRowNP.encBits_eq_encList_bool x).symm)).comp
    bits_of_encBits

lemma takeTM : PolyTM (encProd id encNat) id (fun p => p.1.take p.2) :=
  (PolyTM.prodMap WeakRowNP.bits_to_boolList (PolyTM.id encNat)).comp
    ((PolyTM.listTake splitEncBool).comp raw)

lemma dropTM : PolyTM (encProd id encNat) id (fun p => p.1.drop p.2) :=
  (PolyTM.prodMap WeakRowNP.bits_to_boolList (PolyTM.id encNat)).comp
    ((PolyTM.listDrop splitEncBool).comp raw)

theorem pre (r : Reduces a b) (g : Guess o b) : Guess o a := by
  obtain ⟨p,f,h,t⟩ := g
  obtain ⟨m⟩ := r
  have u : PolyTM a.code b.code m.map := ⟨m.polyTime⟩
  obtain ⟨q,hq⟩ := u.output_poly
  have v : PolyTM (encProd a.code id) b.code (fun d => m.map d.1) := PolyTM.fst.comp u
  have y := PolyTM.comp₂ PolyTM.snd (v.comp (lengthTM b p)) takeTM
  refine ⟨p.comp q,_,(v.pair y).comp h,fun x => ?_⟩
  rw [m.correct,t,Polynomial.eval_comp]
  let n := p.eval (b.code (m.map x)).length
  let N := p.eval (q.eval (a.code x).length)
  have le : n ≤ N := poly_eval_mono p (hq x)
  change (∃ w : List Bool, w.length = n ∧ o.accepts (f (m.map x,w))) ↔
    ∃ w : List Bool, w.length = N ∧ o.accepts (f (m.map x,w.take n))
  constructor
  · rintro ⟨w,e,hw⟩
    refine ⟨w ++ List.replicate (N-n) false,by simp; omega,?_⟩
    rwa [← e,List.take_left]
  rintro ⟨w,e,hw⟩
  exact ⟨w.take n,by simp [e,le],hw⟩

end Hull.Guess
#print axioms Hull.Guess.pre
