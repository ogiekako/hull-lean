import EntryTM
open ConnLean
open scoped Classical
noncomputable section
namespace Hull.Tensor.Local
open QF

abbrev Tag (α : Type) := Option Bool ⊕ α
abbrev Key (α : Type) := ℕ × Tag α

variable {n a : ℕ}

def rowKey : Eqn (Fin a) n → Key CTag
  | none => (0,.inl none)
  | some (.inr (i,b)) => (i.val,.inl (some b))
  | some (.inl ⟨j,t⟩) => ((decode j).1.val,.inr ⟨(decode j).2,t⟩)

def varKey : Var (Fin a) n → Key RTag
  | .inr none => (0,.inl none)
  | .inl (i,b) => (i.val,.inl (some b))
  | .inr (some ⟨j,t⟩) => ((decode j).1.val,.inr ⟨(decode j).2,t⟩)

def scalar (c : Cmd) (s : Source) (j i : ℕ) : Tag CTag → Tag RTag → ℂ
  | .inl none, .inr r => (line c.mode r.1 r.2).a
  | .inl none, _ => 1
  | .inl (some b), .inl (some u) =>
    checkEntry (K := Unit) j b (.inl (i,u))
  | .inr t, .inl (some true) => route readCol s j t.1 t.2
  | .inr t, .inr r => entry c i r.1 r.2 j t.1 t.2
  | _, _ => 0

lemma scalar_eq (c : Fin n → Cmd) (out : Fin a → Source)
    (C : ℕ → Cmd) (S : ℕ → Source) (hc : ∀ i, C i.val = c i) (hs : ∀ i, S i.val = out i)
    (r : Eqn (Fin a) n) (v : Var (Fin a) n) :
    scalar (C (varKey v).1) (S (varKey v).1) (rowKey r).1 (varKey v).1
      (rowKey r).2 (varKey v).2 = raw c out r v := by
  rcases r with _ | (⟨j,t⟩|⟨x,b⟩) <;> rcases v with ⟨i,u⟩|(_|⟨l,w⟩) <;>
    try cases u
  all_goals simp only [scalar,rowKey,varKey,raw,offset,coef,checkEntry,hc,hs,Fin.val_inj]
  all_goals split_ifs <;> rfl

variable {D : Type} {e : Context D} {c : D → Cmd} {s : D → Source}
  {i j : D → ℕ} {t : D → Tag CTag} {r : D → Tag RTag}

lemma scalarTM (hc : CmdTM e c) (hs : SourceTM e s)
    (hj : Fast e encNat j) (hi : Fast e encNat i) (ht : Lookup e t) (hr : Lookup e r) :
    Lookup e (fun d => scalar (c d) (s d) (j d) (i d) (t d) (r d)) := by
  intro β _ b f hf
  apply ht β b (fun x d => f (scalar (c d) (s d) (j d) (i d) x (r d)) d)
  intro x
  apply hr β b (fun y d => f (scalar (c d) (s d) (j d) (i d) x y) d)
  intro y
  rcases x with (_|u)|t <;> rcases y with (_|v)|r
  · exact hf 1
  · exact hf 1
  · exact hc.mode β b (fun m => f (line m r.1 r.2).a) (fun _ => hf _)
  · exact hf 0
  · have h := (Lookup.equal hi hj).map fun z =>
      if z then (if u then (if v then (1:ℂ) else 0) else (if v then Complex.I else -1)) else 0
    apply (h β b f hf).of_eq
    intro d
    simp [scalar,checkEntry]
    split_ifs <;> rfl
  · exact hf 0
  · exact hf 0
  · cases v
    · exact hf 0
    exact routeTM hs hj (Lookup.const e readCol) (Lookup.const e t) β b f hf
  exact entryTM hc hi hj (Lookup.const e r) (Lookup.const e t) β b f hf

lemma matrixTM {v : D → Bool}
    (hc : CmdTM e c) (hs : SourceTM e s)
    (hj : Fast e encNat j) (hi : Fast e encNat i) (ht : Lookup e t) (hr : Lookup e r)
    (hv : Lookup e v) :
    Fast e encGaussianInt (fun d =>
      let w := scalar (c d) (s d) (j d) (i d) (t d) (r d)
      integral ((if v d then star w else w) * factor 10)) :=
  clearTM (scalarTM hc hs hj hi ht hr) hv

end Hull.Tensor.Local
#print axioms Hull.Tensor.Local.matrixTM
