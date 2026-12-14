import InitialBits
noncomputable section
namespace Hull.IntCBP
open Newton

def depth (N m : ℕ) := 20 + seedBits N * 24 + gridBits m
def noise (N k : ℕ) := 256 * fraction k * magnitude N ^ 16

lemma fraction_pos (k : ℕ) : 0 < fraction k := by unfold fraction; positivity

lemma magnitude_lo (N : ℕ) : 1 ≤ magnitude N ∧ (radial N:ℝ) ≤ magnitude N ∧
    (smoothing N)⁻¹ ≤ magnitude N := by
  have hr : 1 ≤ (radial N:ℝ) := by simp [radial]
  have h := inv_pos.mpr (smoothing_pos N)
  unfold magnitude
  constructor
  · linarith
  constructor <;> linarith

lemma depth_est {N m k : ℕ} (hk : depth N m ≤ 2^k) :
    1048576*fraction k*magnitude N^24 ≤ initialError m := by
  have t := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk
  rw [depth,pow_add,pow_add,pow_mul 2 (seedBits N) 24] at t
  have a := zero_le_one.trans (magnitude_lo N).1
  have f := fraction_pos k
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a (magnitude_bound N) 24)
    (by positivity : 0 ≤ 1048576*fraction k)).trans
  rw [fraction,one_div,inv_pow,initialError,← div_eq_mul_inv,div_mul_eq_mul_div,
    ← one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  norm_num at t ⊢
  exact t

lemma noise_precision {N m k : ℕ} (hk : depth N m ≤ 2^k) :
    Precision m (seedBits N) k (magnitude N) (initialError m) (noise N k) := by
  have hm := (magnitude_lo N).1
  have mp := zero_lt_one.trans_le hm
  have f := fraction_pos k
  have u := depth_est hk
  have e : initialError m ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  refine ⟨magnitude_bound N,?_,?_,?_,?_,grid_small m⟩
  · linarith only [u,e,mul_le_mul_of_nonneg_left (one_le_pow₀ hm (n:=24)) f.le]
  · unfold noise; exact le_of_eq (by ring)
  · rw [le_inv_mul_iff₀ (by positivity)]
    unfold noise
    apply le_trans _ u
    have a := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm (by decide : 20 ≤ 24)) f.le
    linarith only [a,show 0 ≤ fraction k*magnitude N^24 by positivity]
  · change fraction k / 16384 * (2*magnitude N^4) ≤ _
    unfold noise
    have a := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm (by decide : 4 ≤ 16)) f.le
    linarith only [a,show 0 ≤ fraction k*magnitude N^16 by positivity]

variable (p : IntCBP)
local notation "N" => p.code.length
local notation "D" => Fintype.card p.Axes
local notation "M" => magnitude N

theorem parameters {k : ℕ} (hk : depth N D ≤ 2^k) :
    p.Parameters (seedBits N) k (gridSize D) (initialError D) (noise N k) := by
  have e : initialError D ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have u := (depth_est hk).trans e
  obtain ⟨hm,hr,hi⟩ := magnitude_lo N
  have mp := zero_lt_one.trans_le hm
  have f := fraction_pos k
  have hd := smoothing_pos N
  have a : 1 ≤ M * smoothing N := (inv_le_iff_one_le_mul₀ hd).mp hi
  have r : 0 < (radial N:ℝ) := by unfold radial; positivity
  refine ⟨noise_precision hk,grid_start D,?_,?_⟩
  · apply (mul_le_mul_iff_right₀ mp).mp
    have v := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm (by decide : 2 ≤ 24)) f.le
    linarith only [u,v,a,show 0 ≤ fraction k*M^24 by positivity]
  · rw [accuracy,le_div_iff₀ (by norm_num),le_div_iff₀ (by positivity)]
    apply (mul_le_mul_iff_right₀ mp).mp
    unfold noise
    have v := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r.le hr 2)
      (by positivity : 0 ≤ fraction k*M^22)
    linarith only [v,u,a,show 0 ≤ fraction k*M^24 by positivity]

end Hull.IntCBP
#print axioms Hull.IntCBP.parameters
