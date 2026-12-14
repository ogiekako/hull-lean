import ChooseRows
import Guess
open ConnLean
noncomputable section
namespace Hull.Difference

abbrev Joined := ℕ × List Row × Links × ℚ
abbrev encJoined := encProd encUnary (encProd (encList encR) (encProd (encList encLink) encRat))
def valid (d : Joined) := 0 ≤ d.2.2.2 ∧ meets d.1 d.2.1 d.2.2.1 d.2.2.2
def joinedProblem : Problem := ⟨Joined,encJoined,valid⟩

abbrev encGuess := encProd encFinite id
abbrev encWork := encProd encNat (encList encBool)
abbrev encTagged := encCat encClause encNat
abbrev encOpt := encCat (encList encR) encNat

lemma chooseTM : PolyTM (encProd encWork encTagged) (encList encR)
    (fun p => chooseRows p.1.1 p.1.2 p.2) := by
  let E := encProd encWork encTagged
  have i : PolyTM E encNat (fun p => p.2.2) :=
    PolyTM.snd.comp (splitClause.snd_concat (eb:=encNat))
  have c : PolyTM E encClause (fun p => p.2.1) :=
    PolyTM.snd.comp (splitClause.fst_concat (eb:=encNat))
  have t := PolyTM.comp₂ (PolyTM.fst.comp (PolyTM.fst (ec:=encList encBool))) i PolyTM.natMul
  have w : PolyTM E (encList encBool) (fun p => p.1.2) := PolyTM.fst.comp PolyTM.snd
  have j : PolyTM (encProd E encOpt) encNat (fun p => p.2.2) :=
    PolyTM.snd.comp ((splitEncList splitR).snd_concat (eb:=encNat))
  have idx := PolyTM.comp₂ (PolyTM.fst.comp t) j PolyTM.natAdd
  have flag := PolyTM.comp₂ (PolyTM.fst.comp w) idx (PolyTM.listGetD splitEncBool false)
  have sp : HasPolySplitter encOpt := (splitEncList splitR).append splitEncNat
  have f := PolyTM.listFilter sp
    (pred:=fun p a => p.1.2.getD (p.1.1 * p.2.2 + a.2) false) (ea:=E) flag
  have u := PolyTM.comp₂ (PolyTM.id E) (c.comp (PolyTM.listZipIdx (splitEncList splitR))) f
  exact (u.comp (PolyTM.listHeadD sp (impossible,0))).comp
    ((splitEncList splitR).fst_concat (eb:=encNat))

def selectInput (p : FiniteData × List Bool) : Joined :=
  (p.1.1,flatten (encFinite p.1).length p.2 p.1.2.1,p.1.2.2)

lemma selectTM : PolyTM encGuess encJoined selectInput := by
  have d : PolyTM encGuess encFinite Prod.fst := PolyTM.fst
  have r : PolyTM encFinite id encFinite := PolyTM.reindex fun _ => rfl
  have g := (d.comp (r.comp PolyTM.listLength)).pair (PolyTM.snd.comp WeakRowNP.bits_to_boolList)
  have z := (d.comp (PolyTM.snd.comp PolyTM.fst)).comp (PolyTM.listZipIdx splitClause)
  have h := PolyTM.comp₂ g z (PolyTM.listFlatMap (splitClause.append splitEncNat)
    (f:=fun p => chooseRows p.1 p.2) chooseTM)
  exact (d.comp PolyTM.fst).pair (h.pair (d.comp (PolyTM.snd.comp PolyTM.snd)))

theorem guess_rows : Guess joinedProblem finiteProblem := by
  refine ⟨Polynomial.X^2,selectInput,selectTM,?_⟩
  intro d
  change FiniteData at d
  change finiteYes d ↔ ∃ w, w.length = Polynomial.eval (encFinite d).length (Polynomial.X^2) ∧
    valid (selectInput (d,w))
  simp only [Polynomial.eval_pow,Polynomial.eval_X,valid,selectInput,finiteYes,meets]
  constructor
  · rintro ⟨h,v,b,u,p⟩
    have t := (left_le_encProd_length (encList encClause) _ d.2).trans
      (right_le_encProd_length encUnary encData d)
    have a := (Nat.le_of_succ_le (encList_length_ge encClause d.2.1)).trans t
    have z (c) (hc : c ∈ d.2.1) : c.length ≤ (encFinite d).length :=
      (Nat.le_of_succ_le (encList_length_ge (encList encR) c)).trans
        ((encList_mem_length_le encClause hc).trans t)
    exact ⟨flags (encFinite d).length d.2.1 (full v),by simp [flags],h,v,b,complete_choice u a z,p⟩
  rintro ⟨w,_,h,v,b,u,p⟩
  exact ⟨h,v,b,sound_choice u,p⟩

end Hull.Difference
#print axioms Hull.Difference.guess_rows
