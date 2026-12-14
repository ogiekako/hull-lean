import PointEntry
open ConnLean
namespace Hull.QF.Fast

variable {D : Type} {e : Context D} {a b : D → ℤ} {z w : D → GaussianInt}

lemma gaussian (ha : Fast e encInt a) (hb : Fast e encInt b) :
    Fast e encGaussianInt (fun d => ⟨a d,b d⟩) := by
  obtain ⟨u,hu,eu⟩ := ha
  obtain ⟨v,hv,ev⟩ := hb
  exact ⟨_,(PolyTM.concat hu hv).comp (PolyTM.reindex (f:=fun p => GaussianInt.mk p.1 p.2)
    (eb:=encGaussianInt) (fun _ => rfl)),fun d => by simp only [Function.comp_apply,eu,ev]⟩

lemma scalar (ha : Fast e encInt a) : Fast e encGaussianInt (fun d => Hoffman.scalar (a d)) :=
  gaussian ha (Fast.const _ _ 0)

lemma parts (h : Fast e encGaussianInt z) :
    Fast e encInt (fun d => (z d).re) ∧ Fast e encInt (fun d => (z d).im) := by
  have t : PolyTM encGaussianInt (encCat encInt encInt) (fun x => (x.re,x.im)) :=
    PolyTM.reindex fun _ => rfl
  exact ⟨h.comp (t.comp (splitEncInt.fst_concat (eb:=encInt))),
    h.comp (t.comp (splitEncInt.snd_concat (eb:=encInt)))⟩

lemma gaussianNeg (h : Fast e encGaussianInt z) :
    Fast e encGaussianInt (fun d => -z d) :=
  gaussian (h.parts.1.comp PolyTM.intNeg) (h.parts.2.comp PolyTM.intNeg)

lemma gaussianConj (h : Fast e encGaussianInt z) :
    Fast e encGaussianInt (fun d => (z d).conj) :=
  gaussian h.parts.1 (h.parts.2.comp PolyTM.intNeg)

lemma gaussianSub (h : Fast e encGaussianInt z) (g : Fast e encGaussianInt w) :
    Fast e encGaussianInt (fun d => z d - w d) :=
  gaussian (h.parts.1.two g.parts.1 PolyTM.intSub) (h.parts.2.two g.parts.2 PolyTM.intSub)

end Hull.QF.Fast
namespace Hull.Difference.Joined
open QF
variable {D : Type} {e : Context D} {a b i j : D → ℕ} {d : D → Joined}

lemma rawDiffTM (ha : Fast e encNat a) (hb : Fast e encNat b) (hj : Fast e encNat j)
    (k t : Fin 2) : Fast e encInt (fun x => rawDiff (a x,b x) k (j x) t) := by
  apply (((Lookup.equal ha hj).pair (Lookup.equal hb hj)).table encInt (fun p =>
    (if p.1 ∧ k = t then 1 else 0) - (if p.2 ∧ k = t then 1 else 0))).of_eq
  intro x; simp [rawDiff]

lemma unitTM (hi : Fast e encNat i) (hj : Fast e encNat j)
    (s : Bool) (k t : Fin 2) : Fast e encInt (fun x => unit s (i x) (j x) k t) := by
  apply ((Lookup.equal hj hi).table encInt
    (fun p => if p ∧ t = k then (if s then 1 else -1) else 0)).of_eq
  intro x; simp [unit]

lemma rowTM (hd : Fast e encJoined d) (hi : Fast e encNat i) :
    Fast e encR (fun x => row (d x) (i x)) :=
  (hd.comp rowsList).two hi (PolyTM.listGetD splitR (0,0,0,0,0))

lemma rawCutTM (hd : Fast e encJoined d) (hi : Fast e encNat i) (hj : Fast e encNat j)
    (t : Fin 2) : Fast e encInt (fun x => rawCut (P (d x)) (row (d x) (i x)) (j x) t) := by
  have r := rowTM hd hi
  have u := r.comp PolyTM.fst
  have v := (r.comp PolyTM.snd).comp PolyTM.fst
  have z := (r.comp PolyTM.snd).comp PolyTM.snd
  have a := z.comp PolyTM.fst
  have b := (z.comp PolyTM.snd).comp PolyTM.fst
  have c := (z.comp PolyTM.snd).comp PolyTM.snd
  have g := (cutXTM a b c).two (rawDiffTM u v hj 0 t) PolyTM.intMul
  have h := (cutXTM b a c).two (rawDiffTM u v hj 1 t) PolyTM.intMul
  exact (hd.comp (pTM.comp PolyTM.intOfNat)).two (g.two h PolyTM.intAdd) PolyTM.intMul

end Hull.Difference.Joined
#print axioms Hull.Difference.Joined.rawCutTM
