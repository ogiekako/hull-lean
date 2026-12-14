import Grid
open Set
open scoped ComplexConjugate
noncomputable section
namespace Hull.Tensor

abbrev Span := Set ℝ

/-- A real affine expression of bounded arithmetic depth over the available columns. -/
inductive Aff (V : Span) : ℕ → ℝ → Prop where
  | atom {x} : x ∈ V → Aff V 0 x
  | fixed {k x} : Grid k x → Aff V k x
  | add {k x y} : Aff V k x → Aff V k y → Aff V (k+1) (x+y)
  | neg {k x} : Aff V k x → Aff V k (-x)
  | mul {k l a x} : Grid l a → Aff V k x → Aff V (l+k) (a*x)
  | pad {k l x} : Aff V k x → k ≤ l → Aff V l x

lemma Aff.mono {V W : Span} {k x} (h : Aff V k x) (le : V ≤ W) : Aff W k x := by
  induction h with
  | atom h => exact .atom (le h)
  | fixed h => exact .fixed h
  | add _ _ u v => exact u.add v
  | neg _ u => exact u.neg
  | mul a _ u => exact .mul a u
  | pad _ le u => exact u.pad le

def Known (V : Span) (k : ℕ) (x : ℂ) := Aff V k x.re ∧ Aff V k x.im
def Gaussian (x : ℂ) := x.re ∈ Q ∧ x.im ∈ Q

lemma Box.gaussian {k x} (h : Box k x) : Gaussian x := ⟨h.1.rational,h.2.rational⟩

lemma Box.twisted {k x} (h : Box k x) (s : Bool) : Box k (twist s x) := by
  cases s
  · exact ⟨h.1,h.2.neg⟩
  exact h

lemma coeff_grid (k : Index) (a : I × I) : Box 3 (coeff k a) := by
  obtain ⟨i,j,s⟩ := k
  have h := U_grid i a.1
  have g := (U_grid j a.2).twisted s
  exact ⟨(h.1.mul g.1).add (h.2.mul g.2).neg,(h.1.mul g.2).add (h.2.mul g.1)⟩

lemma Gaussian.mul {x y : ℂ} (hx : Gaussian x) (hy : Gaussian y) : Gaussian (x*y) :=
  ⟨Q.sub_mem (Q.mul_mem hx.1 hy.1) (Q.mul_mem hx.2 hy.2),
    Q.add_mem (Q.mul_mem hx.1 hy.2) (Q.mul_mem hx.2 hy.1)⟩

lemma Gaussian.twisted {x : ℂ} (h : Gaussian x) (s : Bool) : Gaussian (twist s x) := by
  cases s
  · exact ⟨h.1,Q.neg_mem h.2⟩
  exact h

namespace Known
variable {V W : Span} {k l : ℕ} {x y : ℂ}

lemma mono (h : Known V k x) (le : V ≤ W) : Known W k x := ⟨h.1.mono le,h.2.mono le⟩

lemma pad (h : Known V k x) (le : k ≤ l) : Known V l x := ⟨h.1.pad le,h.2.pad le⟩

lemma add (hx : Known V k x) (hy : Known V k y) : Known V (k+1) (x+y) :=
  ⟨hx.1.add hy.1,hx.2.add hy.2⟩

lemma conjugate (h : Known V k x) : Known V k (star x) := ⟨h.1,h.2.neg⟩

lemma twisted (h : Known V k x) (s : Bool) : Known V k (twist s x) := by
  cases s
  · exact h.conjugate
  exact h

lemma one (V : Span) (k : ℕ) : Known V k 1 := ⟨.fixed (Grid.one k),.fixed (Grid.zero k)⟩

lemma term {r : ℝ} (hx : Box l x) (hr : Aff V k r) : Known V (l+k) (x*r) := by
  simpa [Known,Complex.mul_re,Complex.mul_im] using
    And.intro (Aff.mul hx.1 hr) (Aff.mul hx.2 hr)

lemma total {ι : Type} [Fintype ι] {f : ι → ℂ} (h : ∀ i, Known V k (f i)) :
    Known V (k+Fintype.card ι) (∑ i, f i) := by
  classical
  suffices ∀ s : Finset ι, Known V (k+s.card) (∑ i ∈ s, f i) by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨.fixed (Grid.zero _),.fixed (Grid.zero _)⟩
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi,Finset.sum_insert hi,← Nat.add_assoc]
    exact ((h i).pad (by omega : k ≤ k+s.card)).add ih

end Known

def normal {D : Type} (c : D → ℂ) (x : ℂ) : EuclideanSpace ℝ D :=
  WithLp.toLp 2 (fun a => (conj x * c a).re)

abbrev eta : ℝ := (2:ℝ)⁻¹ ^ 20

/-- Data of one group, with only its own columns exposed. -/
structure Block where
  D : Type
  R : Type
  [cols : Fintype D]
  [rows : Fintype R]
  dims : Fintype.card D ≤ 16 ∧ Fintype.card R ≤ 32
  y : D → ℝ
  u : R → ℂ
  c : R → D → ℂ
  bounded : ∀ i a, Box 3 (c i a)
  unit : ∀ i, ‖u i‖ = 1
  ball : Metric.closedBall (0 : EuclideanSpace ℝ D) eta ⊆
    convexHull ℝ (range fun i => normal (c i) (u i))

attribute [instance] Block.cols Block.rows

def Block.offset (b : Block) (i : b.R) := b.u i - ∑ a, b.c i a * b.y a
def Block.ready (b : Block) (V : Span) (k : ℕ) := ∀ i, Known V k (b.offset i)

end Hull.Tensor
#print axioms Hull.Tensor.coeff_grid
