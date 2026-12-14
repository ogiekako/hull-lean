import MultiplierTM
import IdentifierTM
open ConnLean
open scoped Classical
noncomputable section
namespace Hull.Difference.Joined
open Tensor.Local

inductive Mode where
  | edge
  | coord (s : Bool) (k : Fin 2)
  | cut (s : Bool)
  | bound (s b : Bool) (k : Fin 2)
  deriving Fintype, DecidableEq

abbrev Label := Bool × ℕ × Mode
abbrev Id (d : Joined) := Key d.1 d.2.1 d.2.2.1

def label {d : Joined} : Id d → Label
  | (b,.inl i) => (b,i.val,.edge)
  | (b,.inr (.inl (s,i,k))) => (b,i.val,.coord s k)
  | (b,.inr (.inr (s,.inl i))) => (b,i.val,.cut s)
  | (b,.inr (.inr (s,.inr (t,i,k)))) => (b,i.val,.bound s t k)

def modes (d : Joined) :=
  indexed d.2.2.1.length [Mode.edge] ++
  (indexed d.1 (labels (fun p : Bool × Fin 2 => Mode.coord p.1 p.2)) ++
  (indexed d.2.1.length (labels Mode.cut) ++
   indexed d.1 (labels (fun p : Bool × Bool × Fin 2 => Mode.bound p.1 p.2.1 p.2.2))))

def keys (d : Joined) := (labels (id : Bool → Bool)).flatMap fun b => (modes d).map (Prod.mk b)

lemma listed (d : Joined) : Lists (label (d:=d)) (keys d) := by
  let slot := Hoffman.Slot (Fin d.2.2.1.length) (TestId d.1 d.2.1.length) (Axis d.1)
  let name := fun a : slot => (label (d:=d) (true,a)).2
  have edges : Lists (fun i : Fin d.2.2.1.length => (i.val,Mode.edge))
      (indexed d.2.2.1.length [Mode.edge]) := by
    have h : Lists (fun _ : Unit => Mode.edge) [Mode.edge] := ⟨1,finOneEquiv,by simp⟩
    exact ((address _).product h).transport (Equiv.prodPUnit _) _ (fun _ => rfl)
  have coords := (address d.1).product (Lists.fixed (fun p : Bool × Fin 2 => Mode.coord p.1 p.2))
  have cuts := (address d.2.1.length).product (Lists.fixed Mode.cut)
  have bounds := (address d.1).product
    (Lists.fixed (fun p : Bool × Bool × Fin 2 => Mode.bound p.1 p.2.1 p.2.2))
  let rearrange (X : Type) : Fin d.1 × X × Fin 2 ≃ X × Axis d.1 :=
    ⟨fun (i,b,k) => (b,i,k),fun (b,i,k) => (i,b,k),fun _ => rfl,fun _ => rfl⟩
  let box : Fin d.1 × Bool × Bool × Fin 2 ≃ Bool × Bool × Axis d.1 :=
    ⟨fun (i,s,b,k) => (s,b,i,k),fun (s,b,i,k) => (i,s,b,k),fun _ => rfl,fun _ => rfl⟩
  let eq := Equiv.sumCongr (Equiv.refl (Fin d.2.2.1.length)) (Equiv.sumCongr (rearrange Bool)
    ((Equiv.sumCongr (Equiv.prodComm (Fin d.2.1.length) Bool) box).trans
      (Equiv.prodSumDistrib Bool (Fin d.2.1.length) (Bool × Axis d.1)).symm))
  have aux : Lists name (modes d) := by
    apply (edges.sum (coords.sum (cuts.sum bounds))).transport eq
    rintro (i|i|i|i) <;> rfl
  apply ((Lists.fixed (id : Bool → Bool)).product aux).transport (Equiv.refl _)
  rintro ⟨b,i|i|⟨s,i|i⟩⟩ <;> rfl

end Hull.Difference.Joined
#print axioms Hull.Difference.Joined.listed
