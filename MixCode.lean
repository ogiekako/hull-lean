import Trace
open scoped ComplexConjugate
noncomputable section
namespace Hull.Tensor.Local.Trace

def product (x y : Source) : Cmd := ⟨.product,x,y⟩
def helper (x : Source) : Cmd := ⟨.helper,x,reg 0⟩

def mixer (k : ℕ) (x y : Source) : List Cmd :=
  [product x y, helper (reg (k+1)), helper x, helper y,
   product (reg (k+3)) (reg (k+4)), product (reg (k+2)) (flip (reg (k+5)))]

lemma smallZero : Small 0 := small16 (by norm_num [radius])

lemma smallRadius {a : ℝ} (ha : |a| ≤ radius) : Small a :=
  small16 (by linarith [abs_nonneg a])

lemma plusBound {a b : ℝ} (ha : |a| ≤ radius) (hb : |b| ≤ radius) : |plus a b| ≤ 16*radius :=
  by linarith [(plus_error ha hb (by norm_num [radius])).1,abs_nonneg a]

lemma positive {a b : ℝ} (ha : |a| ≤ radius) (hb : |b| ≤ radius) : 0 < 1-a*b := by
  linarith [(chart_bounds ha hb (by norm_num [radius])).1]

variable {p : Trace} {a b : ℝ} {x y : Source}

lemma mulStep (u : p.read x (z a)) (v : p.read y (z b)) (ha : |a| ≤ radius)
    (hb : |b| ≤ radius) :
    ∃ q, p.Adds [product x y] q ∧ q.read (reg (p.n+1)) (z (plus a b)) := by
  rw [← z_plus (positive ha hb)]
  exact p.step _ (smallRadius ha) (smallRadius hb) u v

lemma auxStep (u : p.read x (z a)) (ha : Small a) :
    ∃ q, p.Adds [helper x] q ∧ q.read (reg (p.n+1)) (z (argAux a)) := by
  rw [← (aux_arg ha).1]
  exact p.step _ ha smallZero u p.zero

theorem mixStep (u : p.read x (z a)) (v : p.read y (z b)) (ha : |a| ≤ radius)
    (hb : |b| ≤ radius) :
    ∃ q, p.Adds (mixer p.n x y) q ∧ q.read (reg (p.n+6)) (z (mix a b)) := by
  have sa := smallRadius ha
  have sb := smallRadius hb
  have sc := small16 (plusBound ha hb)
  have ra := (aux_arg sa).2.trans ha
  have rb := (aux_arg sb).2.trans hb
  obtain ⟨p₁,h₁,t⟩ := mulStep u v ha hb
  obtain ⟨p₂,h₂,w⟩ := auxStep t sc
  have h12 := h₁.trans h₂
  obtain ⟨p₃,h₃,l⟩ := auxStep (h12.keep u) sa
  obtain ⟨p₄,h₄,r⟩ := auxStep ((h12.trans h₃).keep v) sb
  rw [h12.length] at l
  rw [(h12.trans h₃).length] at r
  obtain ⟨p₅,h₅,d⟩ := mulStep (h₄.keep l) r ra rb
  have h14 := (h12.trans h₃).trans h₄
  rw [h14.length] at d
  rw [h₁.length] at w
  have sw := small16 ((aux_arg sc).2.trans (plusBound ha hb))
  have sd : Small (-(plus (argAux a) (argAux b))) :=
    small16 (by rw [abs_neg]; exact plusBound ra rb)
  obtain ⟨q,h₆,out⟩ := p₅.step (product (reg (p.n+2)) (flip (reg (p.n+5)))) sw sd
    (((h₃.trans h₄).trans h₅).keep w) d.neg
  have h15 := h14.trans h₅
  refine ⟨q,h15.trans h₆,?_⟩
  rw [h15.length] at out
  have hd := (chart_bounds ha hb (by norm_num [radius])).2.1
  rw [← mix_value (positive ha hb) (by linarith),(aux_arg sc).1,(aux_arg sa).1,
    (aux_arg sb).1,z_plus (positive ra rb),z_neg]
  exact out

end Hull.Tensor.Local.Trace
#print axioms Hull.Tensor.Local.Trace.mixStep
