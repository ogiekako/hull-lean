import CBPGap
open ConnLean Set
noncomputable section
namespace Hull.IntCBP
open Gap

variable (p : IntCBP)
local notation "N" => p.code.length

def defect (z : Fin p.cols → ℂ) := ∑ i, ‖p.error z i‖^2
def charge (z : Fin p.cols → ℂ) := ∑ i, ‖z i‖

def accept (z : Fin p.cols → ℂ) (l : Fin p.cols → ℝ) :=
  (∀ i, 0 ≤ l i ∧ ‖z i‖ ^ 2 ≤ (l i)^2) ∧
    (∑ i, l i) ≤ p.cap + tolerance N / 2 ∧ p.defect z ≤ tolerance N / 2

lemma accept_sound {z : Fin p.cols → ℂ} {l : Fin p.cols → ℝ} (a : p.accept z l) : p.yes := by
  obtain ⟨t,h,u⟩ := a
  have b : p.charge z ≤ p.cap + tolerance N / 2 := by
    apply le_trans _ h
    exact Finset.sum_le_sum fun i _ =>
      (sq_le_sq₀ (norm_nonneg _) (t i).1).mp (t i).2
  have pos := tolerance_pos N
  have one := tolerance_le N
  have r : (p.radius:ℝ) = p.cap + 1 := by simp [radius]
  let s := max ((p.cap:ℝ) - p.charge z) 0
  have c : 0 ≤ p.charge z := by unfold charge; positivity
  have hs : s ≤ p.radius := by unfold s; rw [r]; exact max_le (by linarith) (by positivity)
  obtain ⟨x,hx,e⟩ := p.represent z (b.trans (by linarith)) (le_max_right _ _) hs
  apply p.small_residual hx
  rw [e]
  have k : (p.charge z + s - p.cap)^2 ≤ tolerance N / 2 := by
    unfold s
    rw [pow_two]
    have d := le_max_left ((p.cap:ℝ) - p.charge z) 0
    have w : max ((p.cap:ℝ) - p.charge z) 0 ≤ p.cap + tolerance N / 2 - p.charge z :=
      max_le (by linarith) (by linarith)
    apply (mul_le_of_le_one_left (by linarith) (by linarith)).trans
    linarith
  change p.defect z + (p.charge z + s - p.cap)^2 ≤ tolerance N
  linarith

def rho (δ : ℝ) (z : ℂ) := Real.sqrt (δ^2 + ‖z‖^2)
def smooth (δ : ℝ) (z : Fin p.cols → ℂ) := (∑ i, rho δ (z i)) + p.defect z / δ

lemma rho_bounds {δ : ℝ} (h : 0 ≤ δ) (z : ℂ) : ‖z‖ ≤ rho δ z ∧ rho δ z ≤ ‖z‖ + δ := by
  unfold rho
  constructor
  · exact Real.le_sqrt_of_sq_le (by nlinarith)
  exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [norm_nonneg z]⟩

lemma charge_le {δ : ℝ} (h : 0 < δ) (z : Fin p.cols → ℂ) :
    p.charge z ≤ p.smooth δ z := by
  apply le_trans _ (le_add_of_nonneg_right (div_nonneg
    (show 0 ≤ p.defect z by unfold defect; positivity) h.le))
  exact Finset.sum_le_sum (fun i _ => (rho_bounds h.le (z i)).1)

lemma smooth_small (h : p.yes) {δ : ℝ} (hd : 0 < δ) :
    ∃ z, p.smooth δ z ≤ p.cap + p.cols*δ := by
  obtain ⟨z,hz,b⟩ := h
  refine ⟨z,?_⟩
  have t : p.defect z = 0 := by simp [defect,error,hz]
  rw [smooth,t,zero_div,add_zero]
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (rho_bounds hd.le (z i)).2)).trans
  simpa [Finset.sum_add_distrib] using add_le_add b (le_refl ((p.cols:ℝ)*δ))

end Hull.IntCBP
#print axioms Hull.IntCBP.accept_sound
