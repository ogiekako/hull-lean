import SparseTM

open ConnLean
namespace Hull.QF

/-- D records the mathematical indices. Only the raw representation is read by the machine. -/
structure Context (D : Type) where
  Raw : Type
  enc : Raw → List Bool
  repr : D → Raw

variable {D α β γ : Type} {e : Context D} {a : α → List Bool} {b : β → List Bool}
  {c : γ → List Bool}

def Fast (e : Context D) (a : α → List Bool) (f : D → α) : Prop :=
  ∃ g, PolyTM e.enc a g ∧ ∀ d, g (e.repr d) = f d

namespace Fast
variable {f : D → α} {g : D → β}

lemma const (e : Context D) (a : α → List Bool) (v : α) : Fast e a (fun _ => v) :=
  ⟨_,PolyTM.const _ _ _,fun _ => rfl⟩
lemma of_eq {h : D → α} (hf : Fast e a f) (he : ∀ d, f d = h d) : Fast e a h :=
  (funext he) ▸ hf
lemma comp (hf : Fast e a f) {h : α → β} (hh : PolyTM a b h) :
    Fast e b (fun d => h (f d)) := by
  obtain ⟨u,hu,eu⟩ := hf
  exact ⟨_,hu.comp hh,fun d => congrArg h (eu d)⟩
lemma pair (hf : Fast e a f) (hg : Fast e b g) :
    Fast e (encProd a b) (fun d => (f d,g d)) := by
  obtain ⟨u,hu,eu⟩ := hf
  obtain ⟨v,hv,ev⟩ := hg
  exact ⟨_,hu.pair hv,fun d => Prod.ext (eu d) (ev d)⟩
lemma two (hf : Fast e a f) (hg : Fast e b g) {h : α × β → γ}
    (hh : PolyTM (encProd a b) c h) : Fast e c (fun d => h (f d,g d)) :=
  (hf.pair hg).comp hh

lemma sing (hf : Fast e a f) : Fast e (encList a) (fun d => [f d]) :=
  hf.two (const e (encList a) []) (PolyTM.listCons a)

lemma realize {ed : D → List Bool} (hf : Fast e a f) (he : PolyTM ed e.enc e.repr) :
    PolyTM ed a f := by
  obtain ⟨u,hu,eu⟩ := hf
  exact PolyTM.of_eq eu (he.comp hu)

end Fast

def Context.extend (e : Context D) {ι : D → Type} (a : α → List Bool)
    (j : ∀ d, ι d → α) : Context (Sigma ι) :=
  ⟨e.Raw × α,encProd e.enc a,fun p => (e.repr p.1,j p.1 p.2)⟩

variable {ι : D → Type} {j : ∀ d, ι d → α}

lemma Fast.weaken {g : D → β} (hg : Fast e b g) (a : α → List Bool) (j : ∀ d, ι d → α) :
    Fast (e.extend a j) b (fun p => g p.1) := by
  obtain ⟨v,hv,ev⟩ := hg
  exact ⟨_,(PolyTM.fst (ec := a)).comp hv,fun p => ev p.1⟩

lemma Fast.bound (e : Context D) (a : α → List Bool) (j : ∀ d, ι d → α) :
    Fast (e.extend a j) a (fun p => j p.1 p.2) :=
  ⟨_,PolyTM.snd,fun _ => rfl⟩

lemma Fast.map {l : ∀ d, List (ι d)} {g : ∀ d, ι d → β}
    (hl : Fast e (encList a) (fun d => (l d).map (j d))) (sp : HasPolySplitter a)
    (hg : Fast (e.extend a j) b (fun p => g p.1 p.2)) :
    Fast e (encList b) (fun d => (l d).map (g d)) := by
  obtain ⟨u,hu,eu⟩ := hl
  obtain ⟨v,hv,ev⟩ := hg
  have h := ((PolyTM.id e.enc).pair hu).comp
    (PolyTM.listMap sp (f := fun x y => v (x,y)) hv)
  refine ⟨_,h,fun d => ?_⟩
  change (u (e.repr d)).map (fun x => v (e.repr d,x)) = _
  rw [eu,List.map_map]
  exact List.map_congr_left fun i _ => ev ⟨d,i⟩

end Hull.QF
