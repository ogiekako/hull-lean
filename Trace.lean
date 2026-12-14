import Compiler
open scoped ComplexConjugate
noncomputable section
namespace Hull.Tensor.Local

structure Trace where
  n : ℕ
  cmd : Fin n → Cmd
  x : Fin n → ℝ
  y : Fin n → ℝ
  run : Runs cmd x y

namespace Trace
def code (p : Trace) := List.ofFn p.cmd
def read (p : Trace) (s : Source) (v : ℂ) :=
  s.1 ≤ p.n ∧ fetch (wires p.cmd p.x p.y) s = v

structure Adds (p : Trace) (l : List Cmd) (q : Trace) : Prop where
  code : q.code = p.code ++ l
  keep : ∀ {s v}, p.read s v → q.read s v

variable {p q r : Trace} {l m : List Cmd}

lemma Adds.length (h : p.Adds l q) : q.n = p.n+l.length := by
  simpa [Trace.code] using congrArg List.length h.code

lemma Adds.trans (h : p.Adds l q) (k : q.Adds m r) : p.Adds (l++m) r :=
  ⟨by rw [k.code,h.code,List.append_assoc],fun x => k.keep (h.keep x)⟩

lemma Adds.nil (p : Trace) : p.Adds [] p := ⟨by simp,fun x => x⟩

def empty : Trace where
  n := 0
  cmd := Fin.elim0
  x := Fin.elim0
  y := Fin.elim0
  run := by constructor <;> intro i <;> exact Fin.elim0 i

def reg (i : ℕ) : Source := (i,true)
def flip (s : Source) : Source := (s.1,!s.2)

lemma zero (p : Trace) : p.read (reg 0) (z 0) :=
  ⟨Nat.zero_le _,by rw [reg,fetch_zero]; apply Complex.ext <;> norm_num [z,circle]⟩

lemma read.neg {s : Source} {a : ℝ} (h : p.read s (z a)) : p.read (flip s) (z (-a)) := by
  refine ⟨h.1,?_⟩
  rw [← z_neg,← h.2]
  rcases s with ⟨i,b⟩
  cases b <;> simp [flip,fetch,twist] <;> split <;> simp

def push {n : ℕ} {α : Type} (v : Fin n → α) (x : α) : Fin (n+1) → α :=
  Fin.snoc v x

@[simp] lemma old {n : ℕ} {α : Type} (v : Fin n → α) (x : α) (i : Fin n) :
    push v x i.castSucc = v i := Fin.snoc_castSucc _ _ _
@[simp] lemma new {n : ℕ} {α : Type} (v : Fin n → α) (x : α) :
    push v x (Fin.last n) = x := Fin.snoc_last _ _

lemma preserve {n : ℕ} {v : Fin n → ℂ} {w : Fin (n+1) → ℂ}
    (e : ∀ i, w (Fin.castSucc i) = v i) (s : Source) (h : s.1 ≤ n) :
    fetch w s = fetch v s := by
  rcases s with ⟨_|i,b⟩
  · rw [fetch_zero,fetch_zero]
  have t : i < n := h
  exact (fetch_at w (Fin.castSucc ⟨i,t⟩) b).trans ((congrArg (twist b) (e ⟨i,t⟩)).trans (fetch_at v ⟨i,t⟩ b).symm)

theorem step (p : Trace) (d : Cmd) {a b : ℝ}
    (ha : Small a) (hb : Small b) (x : p.read d.x (z a)) (y : p.read d.y (z b)) :
    ∃ q, p.Adds [d] q ∧ q.read (reg (p.n+1)) (result d.mode a b) := by
  let c := push p.cmd d
  let u := push p.x a
  let v := push p.y b
  have e (i : Fin p.n) : wires c u v i.castSucc = wires p.cmd p.x p.y i := by
    simp [wires,c,u,v]
  have run : Runs c u v := by
    constructor <;> intro i <;> induction i using Fin.lastCases <;> simp only [c,u,v,new,old]
    · exact ha
    · exact p.run.smallX _
    · exact hb
    · exact p.run.smallY _
    · exact x.1
    · exact p.run.earlierX _
    · exact y.1
    · exact p.run.earlierY _
    · exact (preserve e _ x.1).trans x.2
    · exact (preserve e _ ((p.run.earlierX _).trans (Fin.isLt _).le)).trans (p.run.readX _)
    · exact (preserve e _ y.1).trans y.2
    · exact (preserve e _ ((p.run.earlierY _).trans (Fin.isLt _).le)).trans (p.run.readY _)
  refine ⟨⟨_,c,u,v,run⟩,⟨?_,?_⟩,le_rfl,?_⟩
  · simp only [new,old,code,List.ofFn_succ',c,List.concat_eq_append]
  · intro s w h
    exact ⟨Nat.le_succ_of_le h.1,(preserve e s h.1).trans h.2⟩
  change fetch (wires c u v) ((Fin.last p.n).val+1,true) = _
  rw [fetch_at]
  simp [twist,wires,c,u,v]

end Trace
end Hull.Tensor.Local
#print axioms Hull.Tensor.Local.Trace.step
