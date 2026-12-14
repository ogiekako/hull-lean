import PointKey
open ConnLean
open scoped Classical
noncomputable section
namespace Hull.Difference.Joined
open Hoffman

def rawDiff (a : ℕ × ℕ) (k : Fin 2) (j : ℕ) (t : Fin 2) : ℤ :=
  (if a.1 = j ∧ k = t then 1 else 0) - (if a.2 = j ∧ k = t then 1 else 0)

def row (d : Joined) (i : ℕ) := d.2.1.getD i (0,0,0,0,0)
def edge (d : Joined) (i : ℕ) := d.2.2.1.getD i (0,0)

def rawCut (D : ℕ) (r : Row) (j : ℕ) (t : Fin 2) : ℤ :=
  let (u,v,a,b,c) := r
  (D:ℤ) * (cutX a b c * rawDiff (u,v) 0 j t + cutX b a c * rawDiff (u,v) 1 j t)

def unit (s : Bool) (i j : ℕ) (k t : Fin 2) : ℤ :=
  if j = i ∧ t = k then (if s then 1 else -1) else 0

def value (d : Joined) (i j : ℕ) (t : Fin 2) : Mode → GaussianInt
  | .edge => ⟨rawDiff (edge d i) 0 j t,rawDiff (edge d i) 1 j t⟩
  | .coord s k => scalar (unit s i j k t)
  | .cut _ => scalar (rawCut (P d) (row d i) j t)
  | .bound _ b k => scalar (P d * unit b i j k t)

def rhsInt (d : Joined) (i : ℕ) : Mode → ℤ
  | .edge => 0
  | .coord _ _ => S d
  | .cut s =>
    let (_,_,a,b,c) := row d i
    P d * ((if s then ((S d ^ 3 : ℕ):ℤ) else 0) + cutRhs (den d) a b c)
  | .bound s _ _ => P d * ((if s then ((S d ^ 3 : ℕ):ℤ) else 0) + -(T d : ℤ))

def offset (d : Joined) (r : Label) : Label → GaussianInt
  | (true,j,.coord s t) =>
    let z := value d r.2.1 j t r.2.2
    let a := if r.1 then z else z.conj
    if s then a else -a
  | _ => 0

def item (d : Joined) (r c : Label) :=
  (if r = c then scalar 2 else (0 : GaussianInt)) - offset d r c

def rightItem (d : Joined) (r : Label) := scalar (2 * rhsInt d r.2.1 r.2.2)

abbrev A (d : Joined) := system d.1 (den d) (T d) d.2.1
abbrev B (d : Joined) := edges (n:=d.1) d.2.2.1

variable {d : Joined}

lemma label_inj : Function.Injective (label (d:=d)) := by
  rintro ⟨b,i|⟨s,i,k⟩|⟨s,i|⟨t,i,k⟩⟩⟩ ⟨b',j|⟨s',j,k'⟩|⟨s',j|⟨t',j,k'⟩⟩⟩ <;>
    simp [label,Fin.val_inj] <;> tauto

lemma value_eq (r : Id d) (j : Axis d.1) :
    value d (label r).2.1 j.1.val j.2 (label r).2.2 = entry (A d) (B d) (P d) r.2 j := by
  rcases r with ⟨b,i|⟨s,i,k⟩|⟨s,i|⟨t,i,k⟩⟩⟩
  · simp only [value,label,edge,List.getD_eq_getElem _ _ i.isLt]
    rfl
  · simp only [value,label,entry,unit,Fin.val_inj,Prod.ext_iff]
    split_ifs <;> rfl
  · simp only [value,label,row,List.getD_eq_getElem _ _ i.isLt]
    rfl
  simp [value,label,entry,A,system,boxRow,unit,Fin.val_inj,Prod.ext_iff]

lemma item_eq (r c : Id d) :
    item d (label r) (label c) = cell (A d) (B d) (P d) r c := by
  simp only [item,cell, label_inj.eq_iff]
  congr 1
  · split_ifs <;> rfl
  rcases c with ⟨_|_,i|⟨s,j,k⟩|⟨s,i|⟨t,i,k⟩⟩⟩ <;> try rfl
  have u : (label r).1 = r.1 := by
    rcases r with ⟨b,i|i|⟨s,i|i⟩⟩ <;> rfl
  change offset d (label r) (true,j.val,.coord s k) = _
  simp only [offset,adjust,u,← value_eq r (j,k)]

lemma right_eq (r : Id d) :
    rightItem d (label r) = right (A d) (S d) (S d ^ 3) (P d) r := by
  rcases r with ⟨b,i|⟨s,i,k⟩|⟨s,i|⟨t,i,k⟩⟩⟩ <;> try rfl
  simp only [rightItem,label,rhsInt,row,List.getD_eq_getElem _ _ i.isLt]
  rfl

end Hull.Difference.Joined
#print axioms Hull.Difference.Joined.item_eq
