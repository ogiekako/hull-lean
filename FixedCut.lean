import FreeCut

open ConnLean Schoenflies Schoenflies.Plane Set
noncomputable section
namespace Hull.Cuts

def Ps (e : ℝ) := {x ∈ T | x 1 ≤ x 0 ∧ e ≤ x 0}
def Qs (e : ℝ) := {x ∈ T | x 0 ≤ x 1 ∧ e ≤ x 1}

def err (g : PlaneRigidMotion) := |g.trans 0| + |g.trans 1| + |g.rot 1|
variable {g f : PlaneRigidMotion} {b : ℝ}

structure Small (g : PlaneRigidMotion) (b : ℝ) : Prop where
  rot : 0 ≤ g.rot 0
  bound : err g ≤ b
  tiny : b ≤ 1/100000

lemma Small.coords (h : Small g b) :
    |g.trans 0| ≤ b ∧ |g.trans 1| ≤ b ∧ |g.rot 1| ≤ b ∧ |g.rot 0-1| ≤ b/100000 := by
  have hs := h.bound
  unfold err at hs
  have p : |g.rot 1| ≤ b := by linarith [abs_nonneg (g.trans 0),abs_nonneg (g.trans 1)]
  refine ⟨by linarith [abs_nonneg (g.trans 1),abs_nonneg (g.rot 1)],
    by linarith [abs_nonneg (g.trans 0),abs_nonneg (g.rot 1)],p,?_⟩
  have le : g.rot 0 ≤ 1 := by nlinarith [g.rot_unit,sq_nonneg (g.rot 1)]
  rw [abs_of_nonpos (by linarith : g.rot 0-1 ≤ 0)]
  nlinarith [g.rot_unit,sq_abs (g.rot 1),mul_nonneg h.rot (sub_nonneg.mpr le),
    mul_le_mul_of_nonneg_left (p.trans h.tiny) (abs_nonneg (g.rot 1))]

lemma Small.pos (h : Small g b) : 0 ≤ b := (abs_nonneg _).trans h.coords.1

lemma Small.move (h : Small g b) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 5/4) :
    let x := g.apply (Plane.mk t t)
    |x 0-t| ≤ 3*b ∧ |x 1-t| ≤ 3*b := by
  have rot : |(g.rot 0-1)*t| ≤ b/100000*(5/4) := by
    rw [abs_mul,abs_of_nonneg ht]
    exact mul_le_mul h.coords.2.2.2 hu ht (by have := h.pos; positivity)
  have sin : |g.rot 1*t| ≤ b*(5/4) := by
    rw [abs_mul,abs_of_nonneg ht]
    exact mul_le_mul h.coords.2.2.1 hu ht h.pos
  simp [PlaneRigidMotion.apply]
  constructor <;> apply abs_le.mpr <;> constructor <;>
    linarith [abs_le.mp rot,abs_le.mp sin,abs_le.mp h.coords.1,abs_le.mp h.coords.2.1,h.pos]

lemma inverse_est (h : Small g b) {x : Plane} {t : ℝ} (ht : 1/2 ≤ t) (hu : t ≤ 5/4)
    (hx : |x 0-t| ≤ 3*b ∧ |x 1-t| ≤ 3*b) :
    let y := g.inv.apply x
    |y 0-(x 0-g.trans 0+g.rot 1*t)| ≤ b/10000 ∧
    |y 1-(x 1-g.trans 1-g.rot 1*t)| ≤ b/10000 := by
  have prod (i : Fin 2) (hi : |x i-t| ≤ 3*b) (tr : |g.trans i| ≤ b) :
      |(g.rot 0-1)*(x i-g.trans i)| ≤ 2*b/100000 ∧
      |g.rot 1*(x i-g.trans i-t)| ≤ 4*b/100000 := by
    rw [abs_mul,abs_mul]
    constructor
    · apply le_trans (mul_le_mul h.coords.2.2.2 (show |x i-g.trans i| ≤ 2 from
        abs_le.mpr ⟨by linarith [abs_le.mp hi,abs_le.mp tr,h.tiny],
          by linarith [abs_le.mp hi,abs_le.mp tr,h.tiny]⟩) (abs_nonneg _) (by have := h.pos; positivity))
      linarith
    · have ht' : |x i-g.trans i-t| ≤ 4*b := abs_le.mpr
        ⟨by linarith [abs_le.mp hi,abs_le.mp tr],by linarith [abs_le.mp hi,abs_le.mp tr]⟩
      linarith [mul_le_mul (h.coords.2.2.1.trans h.tiny) ht' (abs_nonneg _) (by norm_num)]
  obtain ⟨a,d⟩ := prod 0 hx.1 h.coords.1
  obtain ⟨c,e⟩ := prod 1 hx.2 h.coords.2.1
  simp [PlaneRigidMotion.apply,PlaneRigidMotion.inv]
  constructor <;> apply abs_le.mpr <;> constructor <;>
    linarith [abs_le.mp a,abs_le.mp d,abs_le.mp c,abs_le.mp e,h.pos]

lemma fixed_seam {e : ℝ} (he : e ≤ 1/4) (hf : Small f b) (hg : Small g b)
    (hd : Disjoint (f.apply '' Ps e) (g.apply '' interior (Qs e)))
    {t : ℝ} (ht : 1/2 ≤ t) (hu : t ≤ 5/4) :
    f.trans 1-f.trans 0+2*t*f.rot 1 - (g.trans 1-g.trans 0+2*t*g.rot 1) ≤ b/5000 := by
  let x := f.apply (Plane.mk t t)
  let y := g.inv.apply x
  have hx := hf.move (by linarith : 0 ≤ t) hu
  have est := inverse_est hg ht hu hx
  have sin : |g.rot 1*t| ≤ b*(5/4) := by
    rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ t)]
    exact mul_le_mul hg.coords.2.2.1 hu (by linarith) hg.pos
  have sep : y 1 ≤ y 0 := by
    by_contra! bad
    have xp : x ∈ f.apply '' Ps e := by
      refine ⟨_,?_,rfl⟩
      simp [Ps,T]; constructor <;> repeat' first | constructor | linarith
    refine disjoint_left.mp hd xp ⟨y,?_,g.right_inv x⟩
    let S := {z : Plane | 1/4 < z 0 ∧ z 0 < z 1 ∧ z 1 < 3/2}
    have ho : IsOpen S := by
      have k (i : Fin 2) : Continuous (fun z : Plane => z i) := by fun_prop
      exact (isOpen_lt continuous_const (k 0)).inter
        ((isOpen_lt (k 0) (k 1)).inter (isOpen_lt (k 1) continuous_const))
    have inc : S ⊆ Qs e := by
      rintro z ⟨h₁,h₂,h₃⟩
      exact ⟨⟨by linarith,by linarith,by linarith⟩,h₂.le,by linarith⟩
    refine interior_maximal inc ho ⟨?_,bad,?_⟩ <;> unfold y x <;>
      linarith [abs_le.mp est.1,abs_le.mp est.2,abs_le.mp hx.1,abs_le.mp hx.2,
        abs_le.mp sin,abs_le.mp hg.coords.1,abs_le.mp hg.coords.2.1,hg.tiny]
  have lo := abs_le.mp est.1
  have hi := abs_le.mp est.2
  unfold y x at sep
  simp [PlaneRigidMotion.apply] at lo hi sep
  linarith


set_option maxHeartbeats 1500000 in
lemma fixed_bounds {u v s x y r b : ℝ} (hb : 0 ≤ b)
    (p₁ : 0 ≤ s+v) (p₂ : 0 ≤ 3*s+v)
    (p₃ : 4*u+3*v+9*s ≤ b/5000) (p₄ : 4*u+3*v-12/7*s ≤ b/5000)
    (q₁ : 0 ≤ x-r) (q₂ : 0 ≤ x-4*r)
    (q₃ : 4*x+3*y-16*r ≤ b/5000) (q₄ : 4*x+3*y-12/7*r ≤ b/5000)
    (a : v-u+s - (y-x+r) ≤ b/5000) :
    |u| + |v| + |s| ≤ b/2 ∧ |x| + |y| + |r| ≤ b/2 := by
  have ub : |u| ≤ b/6 := abs_le.mpr ⟨by linarith,by linarith⟩
  have vb : |v| ≤ b/6 := abs_le.mpr ⟨by linarith,by linarith⟩
  have sb : |s| ≤ b/6 := abs_le.mpr ⟨by linarith,by linarith⟩
  have xb : |x| ≤ b/6 := abs_le.mpr ⟨by linarith,by linarith⟩
  have yb : |y| ≤ b/6 := abs_le.mpr ⟨by linarith,by linarith⟩
  have rb : |r| ≤ b/6 := abs_le.mpr ⟨by linarith,by linarith⟩
  constructor <;> linarith

lemma Small.zero (h : Small g b) (he : err g ≤ 0) : ∀ x, g.apply x = x := by
  unfold err at he
  have zero : |g.trans 0| = 0 ∧ |g.trans 1| = 0 ∧ |g.rot 1| = 0 := by
    have := abs_nonneg (g.trans 0)
    have := abs_nonneg (g.trans 1)
    have := abs_nonneg (g.rot 1)
    exact ⟨by linarith,by linarith,by linarith⟩
  simp only [abs_eq_zero] at zero
  obtain ⟨u,v,s⟩ := zero
  have c : g.rot 0 = 1 := by nlinarith [g.rot_unit,h.rot]
  intro x
  ext i; fin_cases i <;> simp [PlaneRigidMotion.apply,c,s,u,v]

theorem fixed_local {e : ℝ} (he : e ≤ 1/4)
    (hf : Small f (max (err f) (err g))) (hg : Small g (max (err f) (err g)))
    (hd : Disjoint (f.apply '' Ps e) (g.apply '' interior (Qs e)))
    (hp : f.apply '' Ps e ⊆ T) (hq : g.apply '' Qs e ⊆ T) :
    (∀ x, f.apply x = x) ∧ (∀ x, g.apply x = x) := by
  have pf (x) (hx : x ∈ Ps e) : f.apply x ∈ T := hp ⟨_,hx,rfl⟩
  have qg (x) (hx : x ∈ Qs e) : g.apply x ∈ T := hq ⟨_,hx,rfl⟩
  have p₁ := (pf (Plane.mk 1 0) (by norm_num [Ps,T]; linarith)).2.1
  have p₂ := pf (Plane.mk 3 0) (by norm_num [Ps,T]; linarith)
  have p₃ := (pf (Plane.mk (12/7) (12/7)) (by norm_num [Ps,T]; linarith)).2.2
  have q₁ := (qg (Plane.mk 0 1) (by norm_num [Qs,T]; linarith)).1
  have q₂ := qg (Plane.mk 0 4) (by norm_num [Qs,T]; linarith)
  have q₃ := (qg (Plane.mk (12/7) (12/7)) (by norm_num [Qs,T]; linarith)).2.2
  simp [T,PlaneRigidMotion.apply] at p₁ p₂ p₃ q₁ q₂ q₃
  have a := fixed_seam he hf hg hd (le_refl (1/2)) (by norm_num)
  have cf := abs_le.mp hf.coords.2.2.2
  have cg := abs_le.mp hg.coords.2.2.2
  have lim : err f ≤ max (err f) (err g)/2 ∧ err g ≤ max (err f) (err g)/2 := by
    unfold err at *
    apply fixed_bounds hf.pos <;> linarith [hf.pos]
  have z := max_le lim.1 lim.2
  exact ⟨hf.zero (by linarith [lim.1]),hg.zero (by linarith [lim.2])⟩

end Hull.Cuts
#print axioms Hull.Cuts.fixed_local
