import FormOps
import InputBound
open ConnLean
noncomputable section
namespace Hull.IntCBP
open Gap

abbrev Vars (p : IntCBP) := Option (Fin p.cols × Option Bool)
abbrev Assignment (p : IntCBP) := Point p.Vars

variable (p : IntCBP)

def radius := p.cap + 1
def coord (x : p.Assignment) (i : Fin p.cols) (s : Bool) : ℝ :=
  2 * (p.radius:ℝ) * x (some (i,some s)) - p.radius
def point (x : p.Assignment) (i : Fin p.cols) : ℂ := ⟨p.coord x i false,p.coord x i true⟩
def len (x : p.Assignment) (i : Fin p.cols) := p.radius * x (some (i,none))
def slack (x : p.Assignment) := p.radius * x none

def error (z : Fin p.cols → ℂ) (i : Fin p.rows) :=
  (∑ j, (p.mat i j).toComplex * z j) - (p.rhs i).toComplex

def residual (x : p.Assignment) :=
  (∑ i, ‖p.error (p.point x) i‖^2) +
  (∑ i, ((p.len x i)^2 - ‖p.point x i‖^2)^2) +
  ((∑ i, p.len x i) + p.slack x - p.cap)^2

lemma residual_nonneg (x : p.Assignment) : 0 ≤ p.residual x := by unfold residual; positivity

lemma residual_zero {x : p.Assignment} (hx : x ∈ cube p.Vars) (h : p.residual x = 0) : p.yes := by
  unfold residual at h
  rw [add_eq_zero_iff_of_nonneg (by positivity) (by positivity),
      add_eq_zero_iff_of_nonneg (by positivity) (by positivity),sq_eq_zero_iff] at h
  obtain ⟨⟨ha,hb⟩,hc⟩ := h
  have a := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp ha
  refine ⟨p.point x,fun i => ?_,?_⟩
  · exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (a i (Finset.mem_univ _))))
  have e (i) : ‖p.point x i‖ = p.len x i := by
    have u := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hb i
      (Finset.mem_univ i)
    exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hx.1 _))).mp
      (sub_eq_zero.mp (sq_eq_zero_iff.mp u)).symm
  simp_rw [e]
  have s : 0 ≤ p.slack x := mul_nonneg (Nat.cast_nonneg _) (hx.1 _)
  linarith only [hc,s]

lemma represent (z : Fin p.cols → ℂ)
    (b : (∑ i, ‖z i‖) ≤ p.radius) {s : ℝ} (hs : 0 ≤ s) (u : s ≤ p.radius) :
    ∃ x ∈ cube p.Vars, p.residual x = (∑ i, ‖p.error z i‖^2) + ((∑ i, ‖z i‖) + s - p.cap)^2 := by
  let R : ℝ := p.radius
  have r : 0 < R := by unfold R radius; positivity
  have t (i) : ‖z i‖ ≤ R := (Finset.single_le_sum (f:=fun j => ‖z j‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans b
  let x : p.Assignment
    | none => s/R
    | some (i,none) => ‖z i‖/R
    | some (i,some false) => ((z i).re+R)/(2*R)
    | some (i,some true) => ((z i).im+R)/(2*R)
  have bound (j : p.Vars) : 0 ≤ x j ∧ x j ≤ 1 := by
    have g {a : ℝ} (ha : |a| ≤ R) : 0 ≤ (a+R)/(2*R) ∧ (a+R)/(2*R) ≤ 1 := by
      rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
      constructor <;> linarith [(abs_le.mp ha).1,(abs_le.mp ha).2]
    rcases j with _|⟨i,_|(_|_)⟩
    · exact ⟨div_nonneg hs r.le,(div_le_one r).mpr u⟩
    · exact ⟨div_nonneg (norm_nonneg _) r.le,(div_le_one r).mpr (t i)⟩
    · exact g ((Complex.abs_re_le_norm _).trans (t i))
    exact g ((Complex.abs_im_le_norm _).trans (t i))
  refine ⟨x,⟨fun j => (bound j).1,fun j => (bound j).2⟩,?_⟩
  have e : p.point x = z := by
    funext i
    apply Complex.ext <;> simp only [point,coord,x,← show R = (p.radius:ℝ) by rfl] <;>
      field_simp <;> ring
  have l (i) : p.len x i = ‖z i‖ := mul_div_cancel₀ _ r.ne'
  have a : p.slack x = s := mul_div_cancel₀ _ r.ne'
  simp [residual,e,l,a]

lemma witness {z : Fin p.cols → ℂ} (h : ∀ i, p.error z i = 0)
    (b : (∑ i, ‖z i‖) ≤ p.radius) {s : ℝ} (hs : 0 ≤ s) (u : s ≤ p.radius) :
    ∃ x ∈ cube p.Vars, p.residual x = ((∑ i, ‖z i‖) + s - p.cap)^2 := by
  simpa [h] using p.represent z b hs u

end Hull.IntCBP
#print axioms Hull.IntCBP.residual_zero
#print axioms Hull.IntCBP.witness
