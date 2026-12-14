import CBPLocal
import RootIteration
open scoped Classical
noncomputable section
namespace Hull.IntCBP
open Newton

def seedIndex (n : ℕ) (r : ℝ) : ℕ :=
  if h : ∃ j ≤ 2*n, r ≤ dyadic n j ∧ dyadic n j ≤ 2*r then h.choose else 0

lemma seed_bound (n : ℕ) (r : ℝ) : seedIndex n r ≤ 2*n := by
  unfold seedIndex
  split
  · rename_i h; exact h.choose_spec.1
  · omega

def seedValue (n : ℕ) (r : ℝ) := dyadic n (seedIndex n r)

lemma seed_spec {n : ℕ} {r : ℝ} (lo : ((2:ℝ)^n)⁻¹ ≤ r) (hi : r ≤ 2^n) :
    r ≤ seedValue n r ∧ seedValue n r ≤ 2*r := by
  have e := bracket lo hi
  unfold seedValue seedIndex
  rw [dif_pos e]
  exact e.choose_spec.2

variable (p : IntCBP)
def weights (δ : ℝ) (n k : ℕ) (y : p.Data) (i : Fin p.cols) :=
  inverseRoot (‖y i‖^2 + δ^2) (seedValue n ‖lift (y i) δ‖) k

def scalesAt (δ : ℝ) (n : ℕ) (z : p.Data) (i : Fin p.cols) :=
  seedValue n ‖lift (z i) δ‖ / 2

namespace Bounds
variable {p} {δ M : ℝ} {d : Fin p.cols → ℝ} {z : p.Data} {n : ℕ}
    (b : p.Bounds δ z M) (bits : M ≤ 2^n)
include b bits

lemma seed_range (hd : 0 < δ) {r : ℝ} (lo : δ ≤ r) (hi : r ≤ M) :
    r ≤ seedValue n r ∧ seedValue n r ≤ 2*r := by
  apply seed_spec _ (hi.trans bits)
  exact le_trans (by simpa using inv_anti₀ (inv_pos.mpr hd) (b.inv.trans bits)) lo

lemma scaling (hd : 0 < δ) : p.Scaling δ z (p.scalesAt δ n z) := by
  have a i := b.seed_range bits hd (lift_lower (z i) hd)
    (by linarith [b.base i,norm_nonneg (lift (z i) δ)])
  refine ⟨hd,fun i => ?_,fun i => ?_⟩ <;> unfold scalesAt <;>
    linarith [(a i).1,(a i).2,lift_lower (z i) hd]

lemma weights_error (s : p.Scaling δ z d) {x : Vec p.Axes} (hx : ‖x‖ ≤ 1/8)
    (k : ℕ) (i : Fin p.cols) :
    |p.relativeError δ (p.weights δ n k (p.trial d z x)) (p.trial d z x) i| ≤
      2 * fraction k := by
  have hi := b.block_le s hx i
  rw [s.block] at hi
  have lo := lift_lower (p.trial d z x i) s.pos
  obtain ⟨a,c⟩ := b.seed_range bits s.pos lo hi
  rw [relativeError,weights,← lift_sq]
  exact inverseRoot_error (s.pos.trans_le lo) a c k

end Bounds
end Hull.IntCBP
#print axioms Hull.IntCBP.Bounds.scaling
#print axioms Hull.IntCBP.Bounds.weights_error
