import LookupTM
import ProgramSystem
open ConnLean
open scoped Classical ComplexConjugate
noncomputable section
namespace Hull.Tensor.Local
open QF

abbrev RTag := Σ k, Row k
abbrev CTag := Σ k, Col k

variable {D : Type} {e : Context D} {i j : D → ℕ} {r : D → RTag} {t : D → CTag}

structure SourceTM (e : Context D) (s : D → Source) : Prop where
  addr : Fast e encNat (fun x => (s x).1)
  sign : Lookup e (fun x => (s x).2)

structure CmdTM (e : Context D) (c : D → Cmd) : Prop where
  mode : Lookup e (fun d => (c d).mode)
  left : SourceTM e (fun d => (c d).x)
  right : SourceTM e (fun d => (c d).y)

lemma routeTM {s : D → Source} {u : D → Pair → ℂ}
    (hs : SourceTM e s) (hj : Fast e encNat j) (hu : Lookup e u) (ht : Lookup e t) :
    Lookup e (fun d => route (u d) (s d) (j d) (t d).1 (t d).2) := by
  have test := Lookup.equal hs.addr (hj.comp (PolyTM.natAddConst 1))
  apply (((hu.pair hs.sign).pair (test.pair ht)).map (fun p =>
    route p.1.1 (if p.2.1 then 1 else 0,p.1.2) 0 p.2.2.1 p.2.2.2)).of_eq
  intro d
  simp only [route,beq_iff_eq]
  split <;> simp only [Nat.zero_add,ite_true,ite_false,zero_ne_one]

lemma entryTM {c : D → Cmd} (hc : CmdTM e c) (hi : Fast e encNat i) (hj : Fast e encNat j)
    (hr : Lookup e r) (ht : Lookup e t) :
    Lookup e (fun d => entry (c d) (i d) (r d).1 (r d).2 (j d) (t d).1 (t d).2) := by
  have f := (hc.mode.pair hr).map fun p => line p.1 p.2.1 p.2.2
  have x := routeTM hc.left hj (f.map Line.x) ht
  have y := routeTM hc.right hj (f.map Line.y) ht
  have z := ((hc.mode.pair hr).pair (ht.pair (Lookup.equal hi hj))).map fun p =>
    if p.2.2 then localCol p.1.1 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2 else (0 : ℂ)
  apply (((x.pair y).pair z).map (fun p => p.1.1 + p.1.2 + p.2)).of_eq
  intro d
  simp only [entry,Pi.add_apply,beq_iff_eq]
  split <;> rfl

lemma clearTM {u : D → ℂ} {b : D → Bool} (hu : Lookup e u) (hb : Lookup e b) :
    Fast e encGaussianInt (fun d => integral ((if b d then conj (u d) else u d) * factor 10)) :=
  (hu.pair hb).table encGaussianInt fun p => integral ((if p.2 then conj p.1 else p.1) * factor 10)

end Hull.Tensor.Local
#print axioms Hull.Tensor.Local.entryTM
