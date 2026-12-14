import CBPSeed
noncomputable section
namespace Hull.IntCBP
open Newton

variable (p : IntCBP) (δ : ℝ) (d : Fin p.cols → ℝ) (n k : ℕ)

def correction (s : Finset p.Axes) (y : p.Data) : Vec p.Axes :=
  let w := p.weights δ n k y
  solve (p.formAt δ d w y) (p.forceAt δ d w y) s

def update (s : Finset p.Axes) (y : p.Data) : p.Data :=
  p.trial d y (p.correction δ d n k s y)

def run (l : List (Finset p.Axes)) (y : p.Data) :=
  l.foldl (fun t s => (p.update δ d n k s)^[k] t) y

def centered (z : p.Data) (s : Finset p.Axes) (x : Vec p.Axes) :=
  x + p.correction δ d n k s (p.trial d z x)

lemma run_eq (l : List (Finset p.Axes)) (z : p.Data) (x : Vec p.Axes) :
    p.run δ d n k l (p.trial d z x) =
      p.trial d z (l.foldl (fun t s => (p.centered δ d n k z s)^[k] t) x) := by
  have eq (s : Finset p.Axes) : Function.Semiconj (p.trial d z)
      (p.centered δ d n k z s) (p.update δ d n k s) := by
    intro t
    unfold centered update
    funext i
    simp only [trial,map_add,add_assoc]
  unfold run
  induction l generalizing x with
  | nil => rfl
  | cons s l ih =>
    rw [List.foldl_cons,List.foldl_cons,← (eq s).iterate_right k x,ih]

structure Precision (m n k : ℕ) (M ε η : ℝ) : Prop where
  bits : M ≤ 2^n
  half : 2 * fraction k ≤ 1/2
  weight : 8*(2 * fraction k)*(4*M^8)^2 ≤ η
  tiny : 129*η ≤ (2*M^4)⁻¹ * ε
  fine : tailError k * (2*M^4) ≤ η
  small : (2+(m:ℝ))^m * (growth m^m*ε) ≤ 1/16777216

variable {p δ d n k} {z : p.Data} {M ε η : ℝ}

theorem Bounds.chain (b : p.Bounds δ z M) (s : p.Scaling δ z d)
    (minim : ∀ y, p.smooth δ z ≤ p.smooth δ y)
    (prec : Precision (Fintype.card p.Axes) n k M ε η)
    (x : Vec p.Axes) (start : ((Fintype.card p.Axes:ℝ)+1)*‖x‖ ≤ ε) :
    ∃ l : List (Finset p.Axes), l.length = Fintype.card p.Axes ∧
      ∀ j, ‖p.run δ d n k l (p.trial d z x) j - z j‖ ≤ M*(2*M^4*(129*η)) := by
  have mp := zero_lt_one.trans_le b.one
  let y := p.trial d z
  let w t := p.weights δ n k (y t)
  have low (h) : (2*M^4)⁻¹ * ‖h‖ ≤ ‖s.model.A h‖ :=
    (inv_mul_le_iff₀ (by positivity)).mpr (b.inverse s (x:=0) (by norm_num) h)
  have high (i) : ‖s.model.A (axis i)‖ ≤ 2*M^4 := by
    simpa only [norm_axis,mul_one] using b.upper s 0 (axis i)
  obtain ⟨l,len,h⟩ := s.model.solve_chain (fun t => p.relativeError δ (w t) (y t))
    (fun t => p.formAt δ d (w t) (y t)) (fun t => p.forceAt δ d (w t) (y t))
    (fun _ h => b.local_bound s h) (fun _ h => b.positive s h)
    (by unfold fraction; positivity) prec.half (fun _ h => b.weights_error prec.bits s h k)
    prec.weight (fun t _ => s.form_eq (w t) t) (fun t _ => s.force_eq (w t) minim t)
    (by positivity) low high prec.tiny prec.fine prec.small x start
  refine ⟨l,len,fun j => ?_⟩
  let t := l.foldl (fun u a => (p.centered δ d n k z a)^[k] u) x
  have ht : ‖t‖ ≤ 2*M^4*(129*η) := (inv_mul_le_iff₀ (by positivity)).mp h
  rw [run_eq]
  change ‖z j + p.dir d j t - z j‖ ≤ _
  rw [add_sub_cancel_left]
  have a := b.motion_le s t j
  change ‖lift (p.dir d j t) 0‖ ≤ _ at a
  rw [lift_zero] at a
  exact a.trans (mul_le_mul_of_nonneg_left ht mp.le)

end Hull.IntCBP
#print axioms Hull.IntCBP.Bounds.chain
