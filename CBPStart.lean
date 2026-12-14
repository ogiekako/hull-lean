import CBPChain
noncomputable section
namespace Hull.IntCBP
open Newton

lemma grid {r : ℝ} (hr : |r| ≤ 2) (q : ℕ) :
    ∃ j : ℕ, j ≤ 4*2^q ∧ |(j:ℝ)/2^q - 2 - r| ≤ ((2:ℝ)^q)⁻¹ := by
  obtain ⟨lo,hi⟩ := abs_le.mp hr
  let u := (r+2)*2^q
  have hu : 0 ≤ u := mul_nonneg (by linarith) (by positivity)
  have l := Nat.floor_le hu
  have h := Nat.lt_floor_add_one u
  refine ⟨⌊u⌋₊,?_,?_⟩
  · have a : (⌊u⌋₊:ℝ) ≤ 4*2^q :=
      l.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    exact_mod_cast a
  rw [← sub_add_eq_sub_sub,div_sub' (by positivity),abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^q),
    ← one_div,div_le_div_iff_of_pos_right (by positivity)]
  unfold u at *
  rw [abs_le]
  constructor <;> linarith

variable (p : IntCBP)
def initialPoint (d : Fin p.cols → ℝ) (q : ℕ) (a : p.Axes → ℕ) : p.Data :=
  fun j => p.dir d j (fun i => (a i:ℝ)/2^q - 2)

def scaledReal (d : Fin p.cols → ℝ) (z : p.Data) (i : p.Axes) : ℝ :=
  (if i.2 then (z i.1).im else (z i.1).re) / d i.1

variable {p} {δ M : ℝ} {z : p.Data} {n : ℕ}

lemma Bounds.start (b : p.Bounds δ z M) (hd : 0 < δ) (bits : M ≤ 2^n) (q : ℕ) :
    let d := p.scalesAt δ n z
    ∃ (a : p.Axes → ℕ) (x : Vec p.Axes), (∀ i, a i ≤ 4*2^q) ∧
      ‖x‖ ≤ ((2:ℝ)^q)⁻¹ ∧ p.initialPoint d q a = p.trial d z x := by
  let d := p.scalesAt δ n z
  have dp (j) : 0 < d j := by
    have u : δ ≤ 2*d j := (b.scaling bits hd).lo j
    linarith
  have r (i) : |p.scaledReal d z i| ≤ 2 := by
    obtain ⟨j,c⟩ := i
    have t := b.seed_range bits hd (lift_lower (z j) hd)
      (by linarith [b.base j,norm_nonneg (lift (z j) δ)])
    have u : ‖z j‖ ≤ 2*d j := by
      have h := (rho_bounds hd.le (z j)).1
      rw [← lift_norm] at h
      unfold d scalesAt
      linarith [t.1]
    cases c <;> simp only [scaledReal,Bool.false_eq_true,if_false,if_true,abs_div,
      abs_of_pos (dp j),div_le_iff₀ (dp j)]
    · exact (Complex.abs_re_le_norm _).trans u
    · exact (Complex.abs_im_le_norm _).trans u
  choose a ha hx using fun i => grid (r i) q
  let v : Vec p.Axes := fun i => (a i:ℝ)/2^q - 2
  refine ⟨a,v - p.scaledReal d z,ha,(pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_,?_⟩
  · intro i
    rw [Real.norm_eq_abs]; exact hx i
  funext j
  change p.dir d j v = z j + p.dir d j (v - p.scaledReal d z)
  rw [map_sub]
  have e : p.dir d j (p.scaledReal d z) = z j := by
    apply Complex.ext <;>
      simp [dir,pair,scaledReal,mul_div_cancel₀ _ (dp j).ne']
  rw [e]; abel

end Hull.IntCBP
#print axioms Hull.IntCBP.Bounds.start
