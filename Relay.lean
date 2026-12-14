import LocalLine
open Set
noncomputable section
namespace Hull.Tensor.Local

def feedback (i : Three) : ℂ →ₗ[ℝ] ℂ where
  toFun w := -(U (pick i) 2 * w.re + U (pick i) 3 * w.im)
  map_add' := by intros; simp; ring
  map_smul' := by intros; simp [Complex.real_smul]; ring

lemma feedback_dot {α : Type} [Fintype α] (i : Three) (c : α → ℂ) (x : α → ℝ) :
    dot (feedback i ∘ c) x = feedback i (dot c x) := by
  rw [dot,dot,map_sum]
  exact Finset.sum_congr rfl fun a _ => by
    simpa [Complex.real_smul,mul_comm] using (map_smul (feedback i) (x a) (c a)).symm

def relay (i : Three) (f : Line) : Line :=
  ⟨1 + feedback i (f.a - 1),feedback i ∘ f.x,feedback i ∘ f.y,
    feedback i ∘ f.h,feedback i ∘ f.g,feedback i ∘ f.t⟩

lemma relay_eval (i : Three) (f : Line) (a b : ℝ) :
    (relay i f).eval a b + dot (last (pick i)) (disp (f.eval a b)) = 1 := by
  have h (w : ℂ) : dot (last (pick i)) (disp w) = -feedback i (w-1) := by
    simp [dot,last,disp,feedback,Fin.sum_univ_succ]
  rw [h]
  simp only [relay,Line.eval,feedback_dot,map_add,map_sub]
  abel

def relayBlock (v : ℂ) : Block where
  D := Pair
  R := Three
  dims := by simp [Pair,Three]
  y := disp v
  u := fun _ => 1
  c := fun i => last (pick i)
  bounded := by intro i a; fin_cases a <;> exact (U_grid _ _).mono (by decide)
  unit := by simp
  ball := by
    have e : (fun i => normal (last (pick i)) 1) = center := by
      funext i; apply PiLp.ext; intro a
      fin_cases a <;> simp [normal,last,center,U]
    rw [e]
    exact (Metric.closedBall_subset_closedBall (by norm_num [eta])).trans center_ball

lemma Box_add {k : ℕ} {u v : ℂ} (x : Box k u) (y : Box k v) : Box (k+1) (u+v) :=
  ⟨x.1.add y.1,x.2.add y.2⟩

lemma Box_neg {k : ℕ} {u : ℂ} (x : Box k u) : Box k (-u) := ⟨x.1.neg,x.2.neg⟩

lemma feedback_grid {k : ℕ} {x : ℂ} (hx : Box k x) (i : Three) : Box (k+2) (feedback i x) := by
  have t (a : I) {y : ℝ} (hy : Grid k y) : Box (k+1) (U (pick i) a * y) := by
    have p := U_grid (pick i) a
    simpa [Box,Complex.mul_re,Complex.mul_im,add_comm] using
      And.intro (p.1.mul hy) (p.2.mul hy)
  exact Box_neg (Box_add (t 2 hx.1) (t 3 hx.2))

def Line.good (f : Line) (k : ℕ) := Box k f.a ∧ (∀ j, Box k (f.x j)) ∧
  (∀ j, Box k (f.y j)) ∧ (∀ j, Box k (f.h j)) ∧ (∀ j, Box k (f.g j)) ∧
  (∀ j, Box k (f.t j))

lemma zero_box (k : ℕ) : Box k 0 := ⟨Grid.zero _,Grid.zero _⟩
lemma one_box (k : ℕ) : Box k 1 := ⟨Grid.one _,Grid.zero _⟩

lemma Line.good.mono {f : Line} {k l : ℕ} (h : f.good k) (le : k ≤ l) : f.good l :=
  ⟨h.1.mono le,fun j => (h.2.1 j).mono le,fun j => (h.2.2.1 j).mono le,
    fun j => (h.2.2.2.1 j).mono le,fun j => (h.2.2.2.2.1 j).mono le,
    fun j => (h.2.2.2.2.2 j).mono le⟩

lemma relay_good (i : Three) {f : Line} (h : f.good 3) : (relay i f).good 7 :=
  ⟨Box_add (one_box _) (feedback_grid (Box_add h.1 (Box_neg (one_box _))) i),
    fun j => (feedback_grid (h.2.1 j) i).mono (by decide),
    fun j => (feedback_grid (h.2.2.1 j) i).mono (by decide),
    fun j => (feedback_grid (h.2.2.2.1 j) i).mono (by decide),
    fun j => (feedback_grid (h.2.2.2.2.1 j) i).mono (by decide),
    fun j => (feedback_grid (h.2.2.2.2.2 j) i).mono (by decide)⟩

end Hull.Tensor.Local
#print axioms Hull.Tensor.Local.relay_eval
#print axioms Hull.Tensor.Local.relay_good
