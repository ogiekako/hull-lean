import Cham.SlabW

/-!
# Trapezoid sums of short chains

The trapezoid sum of three points against its nominal value when the points are displaced: the
first order terms with the actual abscissae, and an error linear in the horizontal displacements
of the two ends. A middle point `p` adds the triangle `crs o p q / 2` to the chain `o, q`.
-/

namespace Hull.Cham

theorem trap2 (a b : ℝ × ℝ) : trap [a, b] = (b.1 - a.1) * (a.2 + b.2) / 2 := by
  simp [trap]

theorem trap3 (a b c : ℝ × ℝ) :
    trap [a, b, c] = (b.1 - a.1) * (a.2 + b.2) / 2 + (c.1 - b.1) * (b.2 + c.2) / 2 := by
  simp [trap]

/-- The signed doubled area of the triangle `o, p, q`, positive when `p` is above `oq`. -/
def crs (o p q : ℝ × ℝ) : ℝ := (q.1 - o.1) * (p.2 - o.2) - (q.2 - o.2) * (p.1 - o.1)

theorem trap4 (o p q e : ℝ × ℝ) : trap [o, p, q, e] = trap [o, q, e] + crs o p q / 2 := by
  simp only [trap, crs]; ring

theorem abs_mul_le_of {a b A C : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ C) : |a * b| ≤ A * C := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

/-- **A block of three points.** The ends `o, e` move by `(a₁, a₂)`, `(d₁, d₂)` with `a₂, d₂ ≥ 0`
and `|a₁|, |d₁| ≤ 2B`; the middle point moves by `(c₁, c₂)`. -/
theorem trap3_ge {o1 o2 a1 a2 q1 q2 c1 c2 e1 e2 d1 d2 h B δ : ℝ}
    (hw1 : 4 ≤ q1 - o1) (hw2 : 4 ≤ e1 - q1)
    (ha1 : |a1| ≤ 2 * B) (hd1 : |d1| ≤ 2 * B) (hc1 : |c1| ≤ 1) (hB : 2 * B ≤ 1)
    (ha2 : 0 ≤ a2) (hd2 : 0 ≤ d2) (hc2 : |c2| ≤ δ)
    (ho : |o2| ≤ h) (hq : |q2| ≤ h) (he : |e2| ≤ h) :
    trap [(o1, o2), (q1, q2), (e1, e2)] + (o2 - e2) / 2 * c1 + (e1 - o1) / 2 * c2 + a2 + d2 -
        (4 * h + 2 * δ) * B ≤
      trap [(o1 + a1, o2 + a2), (q1 + c1, q2 + c2), (e1 + d1, e2 + d2)] := by
  rw [trap3, trap3]
  dsimp only
  have b1 := le_abs_self (a1 * (o2 + q2))
  have b1' := abs_mul_le_of ha1 ((abs_add_le _ _).trans (add_le_add ho hq))
  have b2 := neg_abs_le (d1 * (q2 + e2))
  have b2' := abs_mul_le_of hd1 ((abs_add_le _ _).trans (add_le_add hq he))
  have b5 := neg_abs_le (c2 * (d1 - a1))
  have b5' := abs_mul_le_of hc2 ((abs_sub _ _).trans (add_le_add hd1 ha1))
  have hc1' := abs_le.1 hc1
  have ha1' := abs_le.1 ha1
  have hd1' := abs_le.1 hd1
  have b3 : 2 * a2 ≤ (q1 - o1 + c1 - a1) * a2 := mul_le_mul_of_nonneg_right (by linarith) ha2
  have b4 : 2 * d2 ≤ (e1 - q1 + d1 - c1) * d2 := mul_le_mul_of_nonneg_right (by linarith) hd2
  have e : (q1 + c1 - (o1 + a1)) * (o2 + a2 + (q2 + c2)) / 2 +
      (e1 + d1 - (q1 + c1)) * (q2 + c2 + (e2 + d2)) / 2 -
      ((q1 - o1) * (o2 + q2) / 2 + (e1 - q1) * (q2 + e2) / 2) =
      (c1 * (o2 - e2) - a1 * (o2 + q2) + d1 * (q2 + e2) + (q1 - o1 + c1 - a1) * a2 +
        (e1 - q1 + d1 - c1) * d2 + c2 * (e1 - o1) + c2 * (d1 - a1)) / 2 := by ring
  linarith

/-- A segment from a moved point to a point moved by `(c₁, c₂)` with `c₂ ≥ 0`. -/
theorem trap2_ge {o1 o2 a1 a2 e1 e2 c1 c2 h K : ℝ} (hw : 1 / 2 ≤ e1 - o1)
    (ha1 : |a1| ≤ K) (hc1 : |c1| ≤ K) (hK : 2 * K ≤ 1 / 4)
    (ha2 : 0 ≤ a2) (hc2 : 0 ≤ c2) (ho : |o2| ≤ h) (he : |e2| ≤ h) :
    trap [(o1, o2), (e1, e2)] + (a2 + c2) / 8 - 2 * h * K ≤
      trap [(o1 + a1, o2 + a2), (e1 + c1, e2 + c2)] := by
  rw [trap2, trap2]
  dsimp only
  have b1 := neg_abs_le ((c1 - a1) * (o2 + e2))
  have b1' := abs_mul_le_of ((abs_sub _ _).trans (add_le_add hc1 ha1))
    ((abs_add_le _ _).trans (add_le_add ho he))
  have ha1' := abs_le.1 ha1
  have hc1' := abs_le.1 hc1
  have b3 : (1 / 4) * (a2 + c2) ≤ (e1 - o1 + c1 - a1) * (a2 + c2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have e : (e1 + c1 - (o1 + a1)) * (o2 + a2 + (e2 + c2)) / 2 - (e1 - o1) * (o2 + e2) / 2 =
      ((c1 - a1) * (o2 + e2) + (e1 - o1 + c1 - a1) * (a2 + c2)) / 2 := by ring
  linarith

end Hull.Cham
