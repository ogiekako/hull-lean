import ContextTM
open ConnLean
open scoped Classical
noncomputable section
namespace Hull.QF

variable {D α β γ : Type} {e : Context D} {b : β → List Bool}

lemma Fast.branch {p : D → Bool} {u v : D → β}
    (hp : Fast e encBool p) (hu : Fast e b u) (hv : Fast e b v) :
    Fast e b (fun d => if p d then u d else v d) := by
  obtain ⟨_,hx,ex⟩ := hp
  obtain ⟨_,hy,ey⟩ := hu
  obtain ⟨_,hz,ez⟩ := hv
  exact ⟨_,PolyTM.ite hx hy hz,fun d => by simp only [ex,ey,ez]⟩

/-- A table index can be used without fixing an encoding for its values. -/
def Lookup (e : Context D) (u : D → α) :=
  ∀ (β : Type) [Nonempty β] (b : β → List Bool) (f : α → D → β),
    (∀ i, Fast e b (f i)) → Fast e b (fun d => f (u d) d)

namespace Lookup
variable {u : D → α} {v : D → β}

lemma const (e : Context D) (a : α) : Lookup e (fun _ => a) :=
  fun _ _ _ _ hf => hf a

lemma of_eq {w : D → α} (h : Lookup e u) (t : ∀ d, u d = w d) : Lookup e w :=
  (funext t) ▸ h

lemma table (h : Lookup e u) [Nonempty β] (b : β → List Bool) (f : α → β) :
    Fast e b (fun d => f (u d)) :=
  h _ b (fun i _ => f i) fun _ => Fast.const _ _ _

lemma map (h : Lookup e u) (f : α → β) : Lookup e (fun d => f (u d)) :=
  fun _ _ _ g hg => h _ _ (fun i => g (f i)) fun i => hg (f i)

lemma pair (h : Lookup e u) (k : Lookup e v) : Lookup e (fun d => (u d,v d)) :=
  fun _ _ _ g hg => h _ _ (fun i d => g (i,v d) d) fun i =>
    k _ _ (fun j => g (i,j)) fun j => hg (i,j)

lemma bit {p : D → Bool} (hp : Fast e encBool p) : Lookup e p := by
  intro β _ b f hf
  exact (hp.branch (hf true) (hf false)).of_eq fun d => by cases p d <;> rfl

lemma equal {x y : D → ℕ} (a : Fast e encNat x) (b : Fast e encNat y) :
    Lookup e (fun d => x d == y d) := bit (a.two b PolyTM.natBeq)

def number [Fintype α] (i : α) := (Fintype.equivFin α i).val

lemma finite [Fintype α] (h : Fast e encNat (fun d => number (u d))) : Lookup e u := by
  intro β nb b f hf
  let z := Classical.choice nb
  have aux (s : Finset α) :
      Fast e b (fun d => if u d ∈ s then f (u d) d else z) := by
    induction s using Finset.induction_on with
    | empty => simpa using Fast.const e b z
    | @insert i s _ ih =>
      apply ((h.two (Fast.const e encNat (number i)) PolyTM.natBeq).branch (hf i) ih).of_eq
      intro d
      simp only [beq_iff_eq,number,Fin.val_inj,Equiv.apply_eq_iff_eq,Finset.mem_insert]
      by_cases he : u d = i <;> simp [he]
  simpa using aux Finset.univ

end Lookup
end Hull.QF
#print axioms Hull.QF.Lookup.finite
