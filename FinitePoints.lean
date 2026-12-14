import LengthTM
open ConnLean Schoenflies
noncomputable section
namespace Hull.Difference

abbrev FiniteData := ℕ × Data
abbrev encFinite := encProd encUnary encData

def finiteYes (d : FiniteData) := 0 ≤ d.2.2.2 ∧ ∃ v : Fin d.1 → Plane,
  (∀ i, Walk.Box d.2.2.2 (v i)) ∧ all (full v) d.2.1 ∧
    (d.2.2.1.map (price (full v))).sum ≤ d.2.2.2

def finiteProblem : Problem := ⟨FiniteData,encFinite,finiteYes⟩

def size (d : ConnInstance) := QF.count d + 1

def restrict (d : ConnInstance) (w : ℕ → Plane) (i : Fin (size d)) := w i

lemma restrict_eq (d : ConnInstance) (w : ℕ → Plane) :
    let v := full (restrict d w)
    T d v = T d w ∧ P d v = P d w ∧ Q d v = Q d w := by
  have a : 3*d.n ≤ size d := by unfold size QF.count; omega
  have b : 3*(count d+1) ≤ size d := by
    have := Nat.le_self_pow (by decide : 2 ≠ 0) (count d)
    unfold size QF.count; unfold count at *
    omega
  have h (i : ℕ) (hi : i < size d) : full (restrict d w) i = w i := dif_pos hi
  refine ⟨funext fun i => h (anchor i.val) ?_,funext fun i => h (top i.val) ?_,
    funext fun i => h (bot i.val) ?_⟩
  · unfold anchor; omega
  · unfold top; have : i.val < count d + 1 := i.isLt; omega
  · unfold bot; have : i.val < count d + 1 := i.isLt; omega

variable {f : Family}

def finiteBuild (x : Input f) : FiniteData := (size x.data,build x)

theorem finite_iff (x : Input f) : Yes .translation .perimeter x ↔ finiteYes (finiteBuild x) := by
  rw [build_iff]
  simp only [finiteYes,finiteBuild,yes,build]
  apply and_congr_right
  intro h
  constructor
  · rintro ⟨w,u,t,p⟩
    refine ⟨restrict x.data w,fun _ => u _,?_⟩
    obtain ⟨a,b,c⟩ := restrict_eq x.data w
    have split (y) : all y (separate x.data ++ cover x.data) ↔
        all y (separate x.data) ∧ all y (cover x.data) := by simp only [all,List.forall_mem_append]
    simp only [split,separate_iff,cover_iff,links_eq,motion,a,b,c] at t p ⊢
    exact ⟨t,p⟩
  rintro ⟨v,u,t,p⟩
  exact ⟨full v,full_box (by exact_mod_cast h) u,t,p⟩

lemma finiteTM : PolyTM (@encode f) encFinite finiteBuild :=
  (PolyTM.comp₂ variableCount_tm (PolyTM.const _ encUnary 1) QF.unaryAdd_tm).pair (buildTM f)

end Hull.Difference

namespace Hull
theorem perimeter_to_finite (f : Family) :
    Reduces (problem .translation .perimeter f) Difference.finiteProblem :=
  ⟨⟨Difference.finiteBuild,Difference.finite_iff,Classical.choice Difference.finiteTM⟩⟩
end Hull
#print axioms Hull.perimeter_to_finite
