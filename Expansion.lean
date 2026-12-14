import PrefixSpan
open Set
noncomputable section
namespace Hull.Tensor

variable {n k : ℕ} {p : Fin n → Block} {r : ℕ}

lemma expand_real {x : ℝ} (h : Aff (before p r) k x) :
    ∃ (a : ℝ) (c : ∀ j, (p j).D → ℝ), Grid k a ∧ (∀ j i, Grid k (c j i)) ∧
      (∀ j : Fin n, r ≤ j.val → ∀ i, c j i = 0) ∧
      x = a + ∑ j, ∑ i, c j i * (p j).y i := by
  classical
  induction h with
  | atom hx =>
    obtain ⟨j,hj,i,rfl⟩ := hx
    let c : ∀ l, (p l).D → ℝ :=
      fun l t => if (⟨l,t⟩ : Σ u, (p u).D) = ⟨j,i⟩ then 1 else 0
    refine ⟨0,c,Grid.zero _,fun l t => ?_,fun l hl t => ?_,?_⟩
    · unfold c; split
      · exact Grid.one _
      exact Grid.zero _
    · have ne : l ≠ j := by rintro rfl; omega
      simp [c,ne]
    · rw [zero_add,Finset.sum_eq_single j]
      · simp [c]
      · intro l _ ne; simp [c,ne]
      · simp
  | fixed ha => exact ⟨_,fun _ _ => 0,ha,fun _ _ => Grid.zero _,fun _ _ _ => rfl,by simp⟩
  | add _ _ hx hy =>
    obtain ⟨a,c,ha,hc,hz,rfl⟩ := hx
    obtain ⟨b,d,hb,hd,hw,rfl⟩ := hy
    refine ⟨a+b,fun j i => c j i+d j i,ha.add hb,fun j i => (hc j i).add (hd j i),
      fun j hj i => by simp only [hz j hj,hw j hj,add_zero],?_⟩
    simp only [add_mul,Finset.sum_add_distrib]
    abel
  | neg _ hx =>
    obtain ⟨b,c,hb,hc,hz,rfl⟩ := hx
    refine ⟨-b,fun j i => -c j i,hb.neg,fun j i => (hc j i).neg,
      fun j hj i => by simp only [hz j hj,neg_zero],?_⟩
    simp only [neg_mul,Finset.sum_neg_distrib]; abel
  | @mul _ _ a _ ha _ hx =>
    obtain ⟨b,c,hb,hc,hz,rfl⟩ := hx
    refine ⟨a*b,fun j i => a*c j i,ha.mul hb,fun j i => ha.mul (hc j i),
      fun j hj i => by simp only [hz j hj,mul_zero],?_⟩
    simp only [mul_add,Finset.mul_sum,mul_assoc]
  | pad _ le hx =>
    obtain ⟨a,c,ha,hc,hz,e⟩ := hx
    exact ⟨a,c,ha.mono le,fun j i => (hc j i).mono le,hz,e⟩

structure Expansion (p : Fin n → Block) (k : ℕ) where
  a : ℂ
  c : ∀ j, (p j).D → ℂ
  qa : Box k a
  qc : ∀ j i, Box k (c j i)

def Expansion.eval (e : Expansion p k) := e.a + ∑ j, ∑ i, e.c j i * (p j).y i
def Expansion.stops (e : Expansion p k) (r : ℕ) := ∀ j : Fin n, r ≤ j.val → ∀ i, e.c j i = 0

lemma expand_complex {x : ℂ} (h : Known (before p r) k x) :
    ∃ e : Expansion p k, e.eval = x ∧ e.stops r := by
  obtain ⟨a,c,ha,hc,hz,ex⟩ := expand_real h.1
  obtain ⟨b,d,hb,hd,hw,ey⟩ := expand_real h.2
  refine ⟨⟨⟨a,b⟩,fun j i => ⟨c j i,d j i⟩,⟨ha,hb⟩,fun j i => ⟨hc j i,hd j i⟩⟩,?_,?_⟩
  · apply Complex.ext
    · simpa [Expansion.eval,Complex.re_sum,Complex.mul_re] using ex.symm
    · simpa [Expansion.eval,Complex.im_sum,Complex.mul_im] using ey.symm
  · intro j hj i
    exact Complex.ext (hz j hj i) (hw j hj i)

end Hull.Tensor
#print axioms Hull.Tensor.expand_complex
