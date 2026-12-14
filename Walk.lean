import WidthUpper
open ConnLean Schoenflies Set
noncomputable section
namespace Hull.Walk

variable {n : ℕ}

abbrev Chain (n : ℕ) := Fin (n+1) → Plane
abbrev Link (n : ℕ) := (Fin n ⊕ Fin n) ⊕ Bool

def ends (p q : Chain n) : Link n → Plane × Plane
  | .inl (.inl i) => (p i.castSucc,p i.succ)
  | .inl (.inr i) => (q i.castSucc,q i.succ)
  | .inr false => (p 0,q 0)
  | .inr true => (p (Fin.last n),q (Fin.last n))

def vec (p q : Chain n) (i : Link n) := (ends p q i).1 - (ends p q i).2
def length (p q : Chain n) := ∑ i, ‖vec p q i‖
def up := Plane.mk 0 1
def Below (x y : Plane) := x 0 = y 0 ∧ x 1 ≤ y 1
def Encloses (V : Set Plane) (p q : Chain n) :=
  ∀ x ∈ V, ∃ i, Below (q i) x ∧ Below x (p i)

lemma vertical {x y : Plane} (h : x 0 = y 0) : y = x + (y 1-x 1) • up := by
  ext i
  fin_cases i <;> simp [up,h]

lemma Below.mono {x y : Plane} (h : Below x y) {l : Plane →L[ℝ] ℝ} (hpos : 0 ≤ l up) :
    l x ≤ l y := by
  have e := congrArg l (vertical h.1)
  rw [map_add,map_smul,smul_eq_mul] at e
  linarith [mul_nonneg (sub_nonneg.mpr h.2) hpos]

def variation (x : Fin (n+1) → ℝ) := ∑ i : Fin n, |x i.castSucc - x i.succ|

lemma peak (x : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    |x i-x 0| + |x i-x (Fin.last n)| ≤ variation x := by
  induction n with
  | zero => simp [variation,show i = 0 by omega]
  | succ n ih =>
    let y := fun j : Fin (n+1) => x j.succ
    have eq : variation x = |x 0-y 0| + variation y := by
      unfold variation
      rw [Fin.sum_univ_succ]
      rfl
    rw [eq]
    have last : x (Fin.last (n+1)) = y (Fin.last n) := rfl
    rw [last]
    induction i using Fin.cases with
    | zero =>
      have h := ih y 0
      rw [sub_self,abs_zero,zero_add] at h ⊢
      exact (abs_sub_le _ (y 0) _).trans (by gcongr)
    | succ i =>
      change |y i - x 0| + |y i - y (Fin.last n)| ≤ _
      linarith [ih y i,abs_sub_le (y i) (y 0) (x 0),abs_sub_comm (x 0) (y 0)]

lemma across (p q : Chain n) (l : Plane →L[ℝ] ℝ) (i j : Fin (n+1)) :
    2*(l (p i)-l (q j)) ≤ ∑ t, |l (vec p q t)| := by
  have a := peak (fun k => l (p k)) i
  have b := peak (fun k => l (q k)) j
  simp only [vec,Fintype.sum_sum_type,Fintype.sum_bool,ends,map_sub]
  unfold variation at a b
  have step (k : Fin (n+1)) : l (p i)-l (q j) ≤
      |l (p i)-l (p k)| + |l (q j)-l (q k)| + |l (p k)-l (q k)| := by
    linarith [le_abs_self (l (p i)-l (p k)),neg_le_abs (l (q j)-l (q k)),
      le_abs_self (l (p k)-l (q k))]
  linarith [step 0,step (Fin.last n)]

variable {V : Set Plane} {p q : Chain n}

lemma Encloses.project (h : Encloses V p q) (l : Plane →L[ℝ] ℝ) (hl : 0 ≤ l up)
    {x y : Plane} (hx : x ∈ V) (hy : y ∈ V) :
    2*(l x-l y) ≤ ∑ t, |l (vec p q t)| := by
  obtain ⟨i,_,a⟩ := h x hx
  obtain ⟨j,b,_⟩ := h y hy
  exact le_trans (by linarith [a.mono hl,b.mono hl]) (across p q l i j)

theorem sound (hv : V.Finite) (hn : (interior (convexHull ℝ V)).Nonempty)
    (h : Encloses V p q) :
    Cost.perimeter.measure (convexHull ℝ V) ≤ ENNReal.ofReal (length p q) := by
  apply Side.majorant hv hn (vec p q)
  intro l x hx y hy
  rcases le_total 0 (l up) with pos|neg
  · exact h.project l pos hx hy
  have t := h.project (-l) (by simp [neg]) hy hx
  simpa only [neg_apply,abs_neg,neg_sub_neg] using t

end Hull.Walk
#print axioms Hull.Walk.sound
