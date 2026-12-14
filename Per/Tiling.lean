import Per.Roof

/-!
# The calibration as a tiling of the circle of directions

A clockwise list of *windows* `(hi, lo, z)`: the point `z` is charged with the directions in
`[lo, hi]`, and the windows are consecutive (`Chained`). Integrating the support inequality over each
window bounds the weighted sum `twt l = ∑ (direction hi - direction lo) · z` by the integral of the
support function over the union of the windows (`twt_le`), hence by `W` when they cover a full turn
(`twt_le_W`). This is the weight form of the calibration `cal_weight`, indexed by windows instead of
by a cyclic list of points: sums split along `++` (`twt_append`), and moving all points of a chained
list by the same vector `c` changes the sum by `(direction a - direction b) · c` (`twt_shift`).
-/

open ConnLean Schoenflies Real

namespace Hull.Per

/-- The windows of `l` run clockwise from the direction `a` to the direction `b`. -/
def Chained : ℝ → List (ℝ × ℝ × Plane) → ℝ → Prop
  | a, [], b => a = b
  | a, e :: l, b => e.1 = a ∧ e.2.1 ≤ e.1 ∧ Chained e.2.1 l b

/-- The weighted sum of the points of the windows. -/
noncomputable def twt (l : List (ℝ × ℝ × Plane)) : ℝ :=
  (l.map fun e => dotp (direction e.1 - direction e.2.1) e.2.2).sum

@[simp] theorem twt_nil : twt [] = 0 := rfl

theorem twt_cons (e : ℝ × ℝ × Plane) (l : List (ℝ × ℝ × Plane)) :
    twt (e :: l) = dotp (direction e.1 - direction e.2.1) e.2.2 + twt l := by
  simp [twt]

theorem twt_append (l l' : List (ℝ × ℝ × Plane)) : twt (l ++ l') = twt l + twt l' := by
  simp [twt]

theorem chained_le : ∀ {a : ℝ} {l : List (ℝ × ℝ × Plane)} {b : ℝ}, Chained a l b → b ≤ a
  | _, [], _, h => le_of_eq h.symm
  | _, _ :: _, _, ⟨h1, h2, h3⟩ => (chained_le h3).trans (h1 ▸ h2)

theorem chained_append : ∀ {a : ℝ} {l : List (ℝ × ℝ × Plane)} {b : ℝ} {l' : List (ℝ × ℝ × Plane)}
    {c : ℝ}, Chained a l b → Chained b l' c → Chained a (l ++ l') c
  | _, [], _, _, _, h, h' => by rw [h]; exact h'
  | _, _ :: _, _, _, _, ⟨h1, h2, h3⟩, h' => ⟨h1, h2, chained_append h3 h'⟩

/-- **Windows integrate the support.** -/
theorem twt_le {ι : Type} [Fintype ι] [Nonempty ι] (q : ι → Plane) :
    ∀ {a : ℝ} {l : List (ℝ × ℝ × Plane)} {b : ℝ}, Chained a l b → (∀ e ∈ l, ∃ i, q i = e.2.2) →
      twt l ≤ ∫ φ in b..a, supp q φ
  | _, [], _, h, _ => by rw [h]; simp
  | a, e :: l, b, ⟨h1, h2, h3⟩, hq => by
    obtain ⟨i, hi⟩ := hq e (by simp)
    have ih := twt_le q h3 fun e' he' => hq e' (by simp [he'])
    have hs := step_le q i h2
    rw [hi, h1] at hs
    rw [twt_cons, ← intervalIntegral.integral_add_adjacent_intervals (b := e.2.1) (intInt_supp q _ _)
      (intInt_supp q _ _), h1, dotp_sub_left]
    linarith

/-- **The calibration by windows**: a full clockwise turn of windows bounds `W`. -/
theorem twt_le_W {ι : Type} [Fintype ι] [Nonempty ι] (q : ι → Plane) {a : ℝ}
    {l : List (ℝ × ℝ × Plane)} (h : Chained a l (a - 2 * π)) (hq : ∀ e ∈ l, ∃ i, q i = e.2.2) :
    twt l ≤ W q := by
  refine (twt_le q h hq).trans (le_of_eq ?_)
  have := (supp_periodic q).intervalIntegral_add_eq (a - 2 * π) 0
  rw [zero_add, show a - 2 * π + 2 * π = a by ring] at this
  rw [W, this]

/-- Moving the points of the windows. -/
noncomputable def mv (c : Plane) (l : List (ℝ × ℝ × Plane)) : List (ℝ × ℝ × Plane) :=
  l.map fun e => (e.1, e.2.1, e.2.2 + c)

theorem chained_mv (c : Plane) : ∀ {a : ℝ} {l : List (ℝ × ℝ × Plane)} {b : ℝ}, Chained a l b →
    Chained a (mv c l) b
  | _, [], _, h => h
  | _, _ :: _, _, ⟨h1, h2, h3⟩ => ⟨h1, h2, chained_mv c h3⟩

/-- **Moving all points of a chained list by `c`.** -/
theorem twt_shift (c : Plane) : ∀ {a : ℝ} {l : List (ℝ × ℝ × Plane)} {b : ℝ}, Chained a l b →
    twt (mv c l) = twt l + dotp (direction a - direction b) c
  | _, [], _, h => by
    simp only [mv, List.map_nil, twt_nil, zero_add]
    rw [show (_ : ℝ) = _ from h, sub_self]
    simp [dotp]
  | _, e :: l, _, ⟨h1, _, h3⟩ => by
    have ih := twt_shift c h3
    simp only [mv, List.map_cons] at ih ⊢
    rw [twt_cons, twt_cons, ih, dotp_add, ← h1]
    simp only [dotp_sub_left]
    ring

end Hull.Per
