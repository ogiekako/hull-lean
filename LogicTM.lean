import TermTM

open ConnLean
namespace Hull.QF
variable {D α β : Type} {e : Context D} {n : D → ℕ} {a : α → List Bool}
  {ι : D → Type} {j : ∀ d, ι d → α}

lemma Fast.flattenList {l : D → List (List α)} (h : Fast e (encList (encList a)) l)
    (sp : HasPolySplitter a) : Fast e (encList a) (fun d => (l d).flatten) := by
  have ht := (Fast.const e encBool true).two h (PolyTM.listFlatMap
    (f := fun (_ : Bool) l => l) (splitEncList sp) PolyTM.snd)
  exact ht.of_eq fun d => by simp

lemma Fast.consBit {f : D → List Bool} (h : Fast e id f) (b : Bool) :
    Fast e id (fun d => b :: f d) := h.comp (PolyTM.cons b)

lemma Fast.append {f g : D → List Bool} (h : Fast e id f) (k : Fast e id g) :
    Fast e id (fun d => f d ++ g d) :=
  h.two k (PolyTM.append_bits PolyTM.fst PolyTM.snd)

namespace Writes
variable {p q : ∀ d, QFFormula (n d)}

lemma and (h : Writes e p) (k : Writes e q) : Writes e (fun d => (p d).and (q d)) :=
  (((Fast.append h k).consBit true).consBit false).consBit true
lemma or (h : Writes e p) (k : Writes e q) : Writes e (fun d => (p d).or (q d)) :=
  ((Fast.append h k).consBit true).consBit true
lemma neg (h : Writes e p) : Writes e (fun d => (p d).not) :=
  ((Fast.consBit h false).consBit false).consBit true

lemma loop {l : ∀ d, List (ι d)} {f : ∀ d, ι d → QFFormula (n d)}
    (hl : Fast e (encList a) (fun d => (l d).map (j d))) (sp : HasPolySplitter a)
    (body : Writes (e.extend a j) (n := fun p => n p.1) (fun p => f p.1 p.2)) :
    Writes e (fun d => all (l d) (f d)) := by
  have g := Fast.map (g := fun d i => encQFFormula (f d i)) hl sp (Fast.comp body encBits_of_bits)
  refine (g.comp rawBigAndBits_polyTM).of_eq fun d => ?_
  dsimp only
  generalize l d = xs
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.map_cons,rawBigAndBits_cons,ih]
    rfl

lemma everyTM [∀ d, Listed (ι d)] {f : ∀ d, ι d → QFFormula (n d)}
    (hl : Fast e (encList a) (fun d => Listed.elems.map (j d))) (sp : HasPolySplitter a)
    (body : Writes (e.extend a j) (n := fun p => n p.1) (fun p => f p.1 p.2)) :
    Writes e (fun d => every (f d)) :=
  loop (l := fun _ => Listed.elems) (f := f) hl sp body

lemma someTM [∀ d, Listed (ι d)] {f : ∀ d, ι d → QFFormula (n d)}
    (hl : Fast e (encList a) (fun d => Listed.elems.map (j d))) (sp : HasPolySplitter a)
    (body : Writes (e.extend a j) (n := fun p => n p.1) (fun p => f p.1 p.2)) :
    Writes e (fun d => someOf (f d)) :=
  (everyTM (f := fun d i => (f d i).not) hl sp body.neg).neg

lemma finite {m : ℕ} {g : ∀ d, Fin m → QFFormula (n d)}
    (h : ∀ i, Writes e (fun d => g d i)) : Writes e (fun d => every (g d)) := by
  unfold every
  generalize (Listed.elems : List (Fin m)) = xs
  induction xs with
  | nil => exact Fast.const e id [false,true,true]
  | cons i l ih => exact (h i).and ih

end Writes

lemma Builds.totalTM {m : D → ℕ} {f : ∀ d, Fin (m d) → Term (n d)}
    (hl : Fast e (encList encNat) (fun d => (List.finRange (m d)).map Fin.val))
    (h : Builds (e.extend (ι := fun d => Fin (m d)) encNat (fun _ => Fin.val))
      (n := fun p => n p.1) (fun p => f p.1 p.2)) :
    Builds e (fun d => total (f d)) := by
  have ht := Fast.map (ι := fun d => Fin (m d)) (l := fun d => List.finRange (m d))
    (j := fun _ => Fin.val) (g := fun d i => flatten (f d i).p) hl splitEncNat h.1
  refine ⟨(ht.flattenList splitEncRawMonomial).of_eq ?_,Fast.const _ _ 1⟩
  intro d
  simp only [total,flatten,List.flatMap_def,List.map_flatten,List.map_map,Function.comp_def]

end Hull.QF
