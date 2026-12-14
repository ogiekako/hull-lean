import Stitch
open ConnLean
noncomputable section
namespace Hull.Tensor.Local

variable {n : ℕ} {c : Fin n → Cmd} {a b : Fin n → ℝ}

abbrev decode : Fin (n*4) ≃ Fin n × Kind := finProdFinEquiv.symm

lemma decode_index (j : Fin (n*4)) :
    (decode j).2.val + 4*(decode j).1.val = j.val := by
  rw [← finProdFinEquiv_apply_val (decode j)]
  exact congrArg Fin.val (finProdFinEquiv.apply_symm_apply j)

def Runs.layout (h : Runs c a b) (j : Fin (n*4)) : Block :=
  group (c (decode j).1).mode (h.smallX (decode j).1) (h.smallY (decode j).1) (decode j).2

lemma apply_flat (h : Runs c a b) (f : Fin n → ∀ k, Col k → ℂ) :
    (∑ j, ∑ t, f (decode j).1 (decode j).2 t * (h.layout j).y t) =
    applyCols c a b f := by
  let g := fun p : Fin n × Kind =>
    dot (f p.1 p.2) (val (c p.1).mode (a p.1) (b p.1) p.2)
  change (∑ j, g (decode j)) = _
  rw [Equiv.sum_comp decode g,Fintype.sum_prod_type]
  rfl

def Runs.cell (h : Runs c a b) (i : Fin (n*4)) (r : (h.layout i).R) : Expansion h.layout 9 where
  a := (line (c (decode i).1).mode (decode i).2 r).a
  c j := entry (c (decode i).1) (decode i).1.val (decode i).2 r (decode j).1.val (decode j).2
  qa := (line_good _ _ _).1.mono (by decide)
  qc _ _ := entry_box _ _ _ _ _ _ _

lemma Runs.cell_eval (h : Runs c a b) (i : Fin (n*4)) (r : (h.layout i).R) :
    (h.cell i r).eval = (h.layout i).u r := by
  let f := fun j : Fin n => entry (c (decode i).1) (decode i).1.val (decode i).2 r j.val
  have t := h.eval (decode i).1 (decode i).2 r
  rw [Expansion.eval]
  simp only [cell]
  erw [apply_flat h f]
  exact t

lemma Runs.cell_stops (h : Runs c a b) (i : Fin (n*4)) (r : (h.layout i).R) :
    (h.cell i r).stops (i.val+1) := by
  intro j hj t
  have lt : (decode i).2.val + 4*(decode i).1.val < (decode j).2.val + 4*(decode j).1.val := by
    rw [decode_index,decode_index]; exact hj
  exact congrFun (h.triangular (decode i).1 (decode i).2 r (decode j).1 (decode j).2 lt) t

def readCol : Pair → ℂ := ![1,Complex.I]

lemma read_good (t : Pair) : Box 7 (readCol t) := by
  fin_cases t
  · exact one_box _
  exact ⟨Grid.zero _,Grid.one _⟩

def Runs.port (h : Runs c a b) (s : Source) : Expansion h.layout 9 where
  a := 1
  c j := route readCol s (decode j).1.val (decode j).2
  qa := one_box _
  qc j t := (route_good _ read_good _ _ _ t).mono (by decide)

lemma Runs.port_eval (h : Runs c a b) (s : Source) :
    (h.port s).eval = fetch (wires c a b) s := by
  simp only [Expansion.eval,port]
  erw [apply_flat h (fun j => route readCol s j.val),apply_route]
  generalize fetch _ _ = x
  apply Complex.ext <;> simp [dot,readCol,disp,Fin.sum_univ_succ]

open Calibration
variable {A : Type} {q : A → SLP × Bool}

def Runs.matrix (h : Runs c a b) (out : A → Source) : Slots A h.layout → Expansion h.layout 9
  | .inl (i,true) => h.port (out i)
  | .inl (_,false) => constant _ _
  | .inr none => constant _ _
  | .inr (some ⟨j,i⟩) => h.cell j i

theorem Runs.calibrated (h : Runs c a b) (out : A → Source)
    (ok : ∀ i, fetch (wires c a b) (out i) = z (query q i)) :
    Calibrated q h.layout (h.matrix out) := by
  refine ⟨?_,fun j i => h.diagonal (decode j).1 (decode j).2 i,h.cell_stops,rfl⟩
  rintro (⟨i,b⟩|(_|⟨j,i⟩))
  · cases b
    · simp [matrix,targetDir,constant,Expansion.eval]
    exact (h.port_eval _).trans (ok i)
  · simp [matrix,targetDir,constant,Expansion.eval]
  exact h.cell_eval j i

end Hull.Tensor.Local
#print axioms Hull.Tensor.Local.Runs.calibrated
