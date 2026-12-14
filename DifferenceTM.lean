import RowTM
open ConnLean
namespace Hull.Difference
open QF

lemma splitR : HasPolySplitter encR :=
  HasPolySplitter.prod (HasPolySplitter.prod (HasPolySplitter.prod (HasPolySplitter.prod splitEncRat)))
lemma splitClause : HasPolySplitter encClause := splitEncList (splitEncList splitR)

variable {D : Type} {e : Context D} {d : D → ConnInstance} {i : D → ℕ}

lemma anchorTM (h : Fast e encNat i) : Fast e encNat (fun x => anchor (i x)) :=
  h.comp (PolyTM.natMulConst 3)
lemma topTM (h : Fast e encNat i) : Fast e encNat (fun x => top (i x)) :=
  (anchorTM h).comp (PolyTM.natAddConst 1)
lemma botTM (h : Fast e encNat i) : Fast e encNat (fun x => bot (i x)) :=
  (anchorTM h).comp (PolyTM.natAddConst 2)

lemma betweenTM {v : ∀ x, Index (d x)} (h : Ready e d)
    (hv : Fast e encVid (fun x => vid (d x) (v x))) (hi : Fast e encNat i) :
    Fast e (encList encR) (fun x => between (d x) (v x) (i x)) := by
  have t := hv.comp PolyTM.fst
  have a := (RatPair.raw (hv.comp PolyTM.snd)).sub (originTM (i:=fun x => (v x).1) h t)
  exact (belowTM (botTM hi) (anchorTM t) (RatPair.zero e) a).appendList
    (belowTM (anchorTM t) (topTM hi) a (RatPair.zero e))

variable {f : Family}
lemma rangeTM (k : ℕ) : Fast (root f) (encList encNat)
    (fun x => List.range (count x.data+k)) := by
  apply fast_root
  have t := (data_tm (f:=f)).comp vertexCount_tm
  obtain ⟨p,hp⟩ := (variableCount_tm (f:=f)).output_poly
  refine PolyTM.listRange (t.comp (PolyTM.natAddConst k)) (p + Polynomial.C (k+1)) ?_
  intro x
  have b := hp x
  simp [encUnary] at b
  unfold QF.count at b
  simp only [Polynomial.eval_add,Polynomial.eval_C,count]
  have t : Fintype.card (Index x.data) ≤ Fintype.card (Index x.data)^2 :=
    Nat.le_self_pow (by decide) _
  omega

lemma coverTM : Fast (root f) (encList encClause) (fun x => cover x.data) := by
  let j := ids (@Input.data f)
  let E := (root f).extend encVid j
  let g := fun (x : Input f) (v : Index x.data) => (List.range (count x.data+1)).map (between x.data v)
  apply Fast.map (g:=g) (j:=j) (ready f).vertices (HasPolySplitter.prod splitEncRawRatPt)
  let idn := fun (_ : (x : Input f) × Index x.data) (i : ℕ) => i
  apply Fast.map (e:=E) (j:=idn) (l:=fun x => List.range (count x.1.data+1))
    (g:=fun x => between x.1.data x.2) _ splitEncNat
  · exact betweenTM (v:=fun x => x.1.2) (((ready f).lift encVid j).lift encNat idn)
      ((Fast.bound _ encVid j).weaken encNat idn) (Fast.bound _ _ _)
  exact ((rangeTM (f:=f) 1).weaken encVid j).of_eq fun _ => by simp [idn]

abbrev encLink := encProd encNat encNat

lemma linksTM : Fast (root f) (encList encLink) (fun x => links (count x.data)) := by
  have n := fast_root ((data_tm (f:=f)).comp vertexCount_tm)
  have r := rangeTM (f:=f) 0
  have i : Fast (QF.Context.extend (root f) encNat (fun _ (i : ℕ) => i)) encNat (fun p => p.2) :=
    Fast.bound _ _ _
  have j := i.comp (PolyTM.natAddConst 1)
  have a := Fast.map (j:=fun _ (i : ℕ) => i) (l:=fun x : Input f => List.range (count x.data))
    (g:=fun _ k => (top k,top (k+1))) (r.of_eq fun _ => by simp) splitEncNat ((topTM i).pair (topTM j))
  have b := Fast.map (j:=fun _ (i : ℕ) => i) (l:=fun x : Input f => List.range (count x.data))
    (g:=fun _ k => (bot k,bot (k+1))) (r.of_eq fun _ => by simp) splitEncNat ((botTM i).pair (botTM j))
  exact (a.appendList b).appendList (((topTM n).pair (botTM n)).consList
    (Fast.const _ _ [(top 0,bot 0)]))

end Hull.Difference
#print axioms Hull.Difference.coverTM
#print axioms Hull.Difference.linksTM
