import LengthFormula
open ConnLean
namespace Hull.QF.Fast
variable {D α β : Type} {e : Context D} {a : α → List Bool} {b : β → List Bool}

lemma consList {f : D → α} {l : D → List α} (h : Fast e a f) (k : Fast e (encList a) l) :
    Fast e (encList a) (fun x => f x :: l x) := h.two k (PolyTM.listCons _)

lemma appendList {l m : D → List α} (h : Fast e (encList a) l) (k : Fast e (encList a) m) :
    Fast e (encList a) (fun x => l x ++ m x) := h.two k (PolyTM.listAppend _)

lemma mapFixed {l : List α} {f : D → α → β} (h : ∀ i, Fast e b (fun d => f d i)) :
    Fast e (encList b) (fun d => l.map (f d)) := by
  induction l with
  | nil => exact const _ _ []
  | cons i l ih => exact (h i).consList ih

lemma flat {ι : D → Type} {j : ∀ d, ι d → α} {l : ∀ d, List (ι d)}
    {g : ∀ d, ι d → List β} (hl : Fast e (encList a) (fun d => (l d).map (j d)))
    (sa : HasPolySplitter a) (sb : HasPolySplitter b)
    (hg : Fast (e.extend a j) (encList b) (fun p => g p.1 p.2)) :
    Fast e (encList b) (fun d => (l d).flatMap (g d)) := by
  exact ((map (g:=g) hl sa hg).flattenList sb).of_eq fun _ => List.flatMap_def.symm

end Hull.QF.Fast
namespace Hull.Difference
open QF
variable {D : Type} {e : Context D} {d : D → ConnInstance}

def RatPair (e : Context D) (a : D → ℚ × ℚ) :=
  Fast e encRat (fun x => (a x).1) ∧ Fast e encRat (fun x => (a x).2)

lemma RatPair.raw {a : D → ℚ × ℚ} (h : Fast e encRawRatPt a) : RatPair e a :=
  ⟨h.comp (splitEncRat.fst_concat (eb:=encRat)),h.comp (splitEncRat.snd_concat (eb:=encRat))⟩

lemma RatPair.zero (e : Context D) : RatPair e (fun _ => 0) :=
  ⟨Fast.const _ _ 0,Fast.const _ _ 0⟩

lemma RatPair.sub {a b : D → ℚ × ℚ} (h : RatPair e a) (k : RatPair e b) :
    RatPair e (fun x => a x-b x) :=
  ⟨h.1.two k.1 PolyTM.ratSub,h.2.two k.2 PolyTM.ratSub⟩

lemma originTM {i : ∀ x, Fin (d x).n} (h : Ready e d) (hi : Fast e encNat (fun x => (i x).val)) :
    RatPair e (fun x => origin (d x) (i x)) := by
  let poly := fun x (j : Fin (d x).n) =>
    ((d x).pieces j).m
  let l := fun x (j : Fin (d x).n) =>
    (List.finRange (poly x j + 3)).map fun k => ((d x).pieces j).verts k.val
  have a := Fast.get (d:=d) (i:=i) (l:=fun x j => (poly x j,l x j)) h.rawVertices splitEncRawRatPoly (0,[]) hi
  have b := a.comp (splitEncNat.snd_concat (eb:=encList encRawRatPt))
  apply RatPair.raw
  refine (b.two (Fast.const e encNat 0) (PolyTM.listGetD splitEncRawRatPt (0,0))).of_eq fun x => ?_
  simp [l,origin]

variable {a b : D → ℚ × ℚ} {i j : D → ℕ} {r u v : D → ℚ}

lemma testTM (hr : Fast e encRat r) (hi : Fast e encNat i) (hj : Fast e encNat j)
    (ha : RatPair e a) (hb : RatPair e b) (hu : Fast e encRat u) (hv : Fast e encRat v) :
    Fast e encR (fun x => test (r x) (i x) (j x) (a x) (b x) (u x) (v x)) := by
  have c := hb.sub ha
  have w := (hu.two c.1 PolyTM.ratMul).two (hv.two c.2 PolyTM.ratMul) PolyTM.ratAdd
  exact hi.pair (hj.pair ((hr.two hu PolyTM.ratMul).pair ((hr.two hv PolyTM.ratMul).pair w)))

lemma belowTM (hi : Fast e encNat i) (hj : Fast e encNat j) (ha : RatPair e a) (hb : RatPair e b) :
    Fast e (encList encR) (fun x => below (i x) (j x) (a x) (b x)) := by
  have one := Fast.const e encRat 1
  have z := Fast.const e encRat 0
  exact (testTM one hi hj ha hb one z).consList ((testTM one hj hi hb ha one z).consList
    (testTM one hi hj ha hb z one).sing)

end Hull.Difference
#print axioms Hull.Difference.belowTM
