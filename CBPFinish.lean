import CBPStart
noncomputable section
namespace Hull.IntCBP
open Newton

def lengthEstimate (δ : ℝ) (n k : ℕ) (u : ℂ) :=
  (heron (‖u‖^2+δ^2))^[k] (seedValue n ‖lift u δ‖) - δ/2

variable {p : IntCBP} {z : p.Data} {δ M : ℝ} {n k : ℕ}

lemma Bounds.length_error (b : p.Bounds δ z M) (hd : 0 < δ) (bits : M ≤ 2^n)
    (fine : 2*fraction k*M ≤ δ/4) (j : Fin p.cols) {u : ℂ} (close : ‖u-z j‖ ≤ δ/4) :
    |lengthEstimate δ n k u - ‖z j‖| ≤ δ := by
  have a := abs_le.mp (abs_norm_sub_norm_le u (z j))
  have c := rho_bounds hd.le u
  rw [← lift_norm] at c
  have e := abs_le.mp (abs_norm_sub_norm_le (lift u δ) (lift (z j) δ))
  have eq : lift u δ - lift (z j) δ = lift (u-z j) 0 := by
    change lift (u-z j) (δ-δ) = _
    rw [sub_self]
  rw [eq,lift_zero] at e
  have hi : ‖lift u δ‖ ≤ M := by linarith [b.base j,lift_lower (z j) hd]
  obtain ⟨l,h⟩ := b.seed_range bits hd (lift_lower u hd) hi
  obtain ⟨v,w⟩ := heron_error (hd.trans_le (lift_lower u hd)) l h k
  have t := (mul_le_mul_of_nonneg_left hi
    (by unfold fraction; positivity : 0 ≤ 2*fraction k)).trans fine
  rw [lengthEstimate,← lift_sq,abs_le]
  constructor <;> linarith

variable (p)
local notation "N" => p.code.length

def candidate (n k : ℕ) (y : p.Data) (j : Fin p.cols) :=
  lengthEstimate (smoothing N) n k (y j) + 2*smoothing N

theorem witness_of_close (small : p.smooth (smoothing N) z ≤ p.cap + p.cols*smoothing N)
    (bits : magnitude N ≤ 2^n) (fine : 2*fraction k*magnitude N ≤ smoothing N/4)
    {y : p.Data} (close : ∀ j, ‖y j-z j‖ ≤ accuracy N/4) :
    p.accept y (p.candidate n k y) := by
  have r : 0 ≤ accuracy N := (accuracy_pos N).le
  apply p.approximate (l:=fun j => lengthEstimate (smoothing N) n k (y j)) small
  · intro j; linarith [close j]
  intro j
  exact (p.bounds_of_small small).length_error (smoothing_pos N) bits fine j
    ((close j).trans (by linarith [accuracy_le N]))

end Hull.IntCBP
#print axioms Hull.IntCBP.witness_of_close
