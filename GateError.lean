import Phase
noncomputable section
namespace Hull.Tensor

variable {H s e a b A B C E : ℝ}

structure Stage (H s e : ℝ) : Prop where
  large : 1 ≤ H
  pos : 0 < s
  small : 8*H*s ≤ 1/64
  error : 0 ≤ e
  safe : e ≤ 1

def Tracks (s e a A : ℝ) := |a-s*A| ≤ s*e

def nextError (H s e : ℝ) := 4*H*e + 8192*H^3*s

namespace Stage

lemma size (h : Stage H s e) (ha : Tracks s e a A) (hA : |A| ≤ H) :
    |a| ≤ 2*H*s := by
  have sp := h.pos
  have hh := h.large
  have t := abs_add_le (a-s*A) (s*A)
  rw [sub_add_cancel,abs_mul,abs_of_pos sp] at t
  unfold Tracks at ha
  linarith [mul_le_mul_of_nonneg_left hA sp.le,mul_le_mul_of_nonneg_left h.safe sp.le,
    mul_le_mul_of_nonneg_right hh sp.le]

lemma transfer (h : Stage H s e) (ha : |a| ≤ 8*H*s) (hb : |b| ≤ 8*H*s)
    (hc : |a*b-s^2*C| ≤ s^2*E) :
    Tracks (mix s s) (E+6144*H^3*s) (mix a b) C := by
  have sp := h.pos
  have hp : 0 < H := by linarith [h.large]
  have ss : |s| ≤ 8*H*s := by
    rw [abs_of_pos sp]; nlinarith [h.large]
  have g := (chart_bounds ss ss h.small).2.2
  have gd : |gain a b - gain s s| ≤ 48*H*s := by
    linarith [abs_sub_le (gain a b) (4/5) (gain s s),abs_sub_comm (4/5) (gain s s),
      (chart_bounds ha hb h.small).2.2]
  have gp : 1/2 ≤ gain s s := by linarith [abs_le.mp g,h.small]
  have t : |a*b*(gain a b-gain s s)| ≤ s^2/2*(6144*H^3*s) := by
    rw [abs_mul,abs_mul,show s^2/2*(6144*H^3*s) = 8*H*s*(8*H*s)*(48*H*s) by ring]
    gcongr
  have u := mul_le_mul_of_nonneg_right hc (show 0 ≤ gain s s by linarith)
  have v := mul_le_mul_of_nonneg_left gp (show 0 ≤ s^2*(6144*H^3*s) by positivity)
  unfold Tracks
  rw [mix_eq,mix_eq,show a*b*gain a b - s*s*gain s s*C =
    a*b*(gain a b-gain s s)+(a*b-s^2*C)*gain s s by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul (a*b-s^2*C),abs_of_nonneg (show 0 ≤ gain s s by linarith)]
  linarith

lemma step (h : Stage H s e) (ha : |a| ≤ 8*H*s) (hb : |b| ≤ 8*H*s)
    (hc : |a*b-s^2*C| ≤ s^2*(4*H*e+32*H^3*s)) :
    Tracks (mix s s) (nextError H s e) (mix a b) C := by
  have hp : 0 < H := by linarith [h.large]
  have sp := h.pos
  have ss : s ≤ 1/64 := by nlinarith [h.large,h.small]
  have nn : 0 ≤ mix s s := (by positivity : 0 ≤ s^2/2).trans (scale_step sp ss).1
  apply (h.transfer ha hb hc).trans
  apply mul_le_mul_of_nonneg_left _ nn
  unfold nextError
  linarith [show 0 ≤ H^3*s by positivity]

lemma mul (h : Stage H s e) (ha : Tracks s e a A) (hb : Tracks s e b B)
    (hA : |A| ≤ H) (hB : |B| ≤ H) :
    Tracks (mix s s) (nextError H s e) (mix a b) (A*B) := by
  have hp : 0 < H := by linarith [h.large]
  have sp := h.pos
  have ep := h.error
  have sa := h.size ha hA
  have sb := h.size hb hB
  apply h.step (by linarith [abs_nonneg a]) (by linarith [abs_nonneg b])
  rw [show a*b-s^2*(A*B) = a*(b-s*B)+(a-s*A)*s*B by ring]
  apply (abs_add_le _ _).trans
  simp only [abs_mul,abs_of_pos sp]
  unfold Tracks at ha hb
  apply le_trans (b := 2*H*s*(s*e)+s*e*s*H)
  · gcongr
  linarith [show 0 ≤ H*s^2*e by positivity, show 0 ≤ H^3*s^3 by positivity]

lemma add (h : Stage H s e) (ha : Tracks s e a A) (hb : Tracks s e b B)
    (hA : |A| ≤ H) (hB : |B| ≤ H) :
    Tracks (mix s s) (nextError H s e) (mix (plus a b) s) (A+B) := by
  have sp := h.pos
  have hp : 0 < H := by linarith [h.large]
  have ss : s ≤ 8*H*s := by nlinarith [h.large]
  have p := plus_error (h.size ha hA) (h.size hb hB) (by linarith [h.small])
  apply h.step (by linarith [p.1]) (by rwa [abs_of_pos sp])
  rw [show plus a b*s-s^2*(A+B) =
    ((plus a b-(a+b))+((a-s*A)+(b-s*B)))*s by ring,abs_mul,abs_of_pos sp]
  apply le_trans (b := (4*(2*H*s)^3+(s*e+s*e))*s)
  · exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans
      (add_le_add p.2 ((abs_add_le _ _).trans (add_le_add ha hb)))) sp.le
  have l : 2*e ≤ 4*H*e := by nlinarith [h.large,h.error]
  have u : s ≤ 1 := by linarith [h.small]
  linarith [mul_le_mul_of_nonneg_left l (sq_nonneg s),
    mul_le_mul_of_nonneg_left u (show 0 ≤ H^3*s^3 by positivity)]

lemma sub (h : Stage H s e) (ha : Tracks s e a A) (hb : Tracks s e b B)
    (hA : |A| ≤ H) (hB : |B| ≤ H) :
    Tracks (mix s s) (nextError H s e) (mix (plus a (-b)) s) (A-B) := by
  rw [sub_eq_add_neg]
  exact h.add ha (by unfold Tracks; rw [mul_neg,neg_sub_neg,abs_sub_comm]; exact hb)
    hA (by rwa [abs_neg])

lemma copy (h : Stage H s e) (ha : Tracks s e a A) (hA : |A| ≤ H) :
    Tracks (mix s s) (nextError H s e) (mix a s) A := by
  have hz : Tracks s e 0 0 := by simpa [Tracks] using mul_nonneg h.pos.le h.error
  simpa [plus] using h.add ha hz hA (by rw [abs_zero]; linarith [h.large])

end Stage
end Hull.Tensor
#print axioms Hull.Tensor.Stage.mul
#print axioms Hull.Tensor.Stage.sub
#print axioms Hull.Tensor.Stage.copy
