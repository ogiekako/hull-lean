import Cham.CellSides

/-!
# The contact inequalities of the output

A placement of the output pieces by small translations with disjoint interiors satisfies the
contact inequalities along the shared edges of the output.
-/

namespace Hull.Cham.Lay

open Sig Set Matrix

variable {S : Sys} {n : ℕ}

/-- The cell `(s, r)`. -/
def cc (s r : ℕ) (hs : s < W S) (hr : r < H n) : Cell (tmpl S n).D
  | 0 => ⟨s, hs⟩
  | 1 => ⟨r, hr⟩

theorem cc_ne {s r s' r' : ℕ} {hs : s < W S} {hr : r < H n} {hs' : s' < W S} {hr' : r' < H n}
    (h : s ≠ s' ∨ r ≠ r') : (Pc.cell (cc s r hs hr) : Pc (tmpl S n)) ≠ .cell (cc s' r' hs' hr') := by
  intro e
  have e' := Pc.cell.inj e
  rcases h with h | h
  · exact h (congrArg Fin.val (congrFun e' 0))
  · exact h (congrArg Fin.val (congrFun e' 1))

/-- A placement by small translations. -/
structure Plc (hW : WF S n) {τ : ℚ} (hs : Sm S τ τ) (hτ : 0 < τ) (δ : ℝ) where
  t : Pc (tmpl S n) → P
  disj : ∀ k k', k ≠ k' →
    Disjoint (interior (Shift (outV hW hs hτ k).set (t k))) (interior (Shift (outV hW hs hτ k').set (t k')))
  small : ∀ k c, |t k c| ≤ δ
  base : t .base = 0

/-! ## Rational helpers -/

theorem det2_qp (a b c : ℚ × ℚ) :
    det2 (qp a - qp b) (qp c - qp b) = (((a.1 - b.1) * (c.2 - b.2) - (a.2 - b.2) * (c.1 - b.1) : ℚ) : ℝ) := by
  simp only [det2, Pi.sub_apply, qp0, qp1]; push_cast; ring

theorem qp_sub_abs (a b : ℚ × ℚ) {M : ℚ} (h0 : |a.1 - b.1| ≤ M) (h1 : |a.2 - b.2| ≤ M) :
    ∀ c, |qp a c - qp b c| ≤ (M : ℝ) := by
  intro c; fin_cases c
  · show |(a.1 : ℝ) - b.1| ≤ M; exact_mod_cast h0
  · show |(a.2 : ℝ) - b.2| ≤ M; exact_mod_cast h1

theorem qp_sub_abs2 (a b : ℚ × ℚ) (h0 : |a.1 - b.1| ≤ 2) (h1 : |a.2 - b.2| ≤ 2) :
    ∀ c, |qp a c - qp b c| ≤ (2 : ℝ) := by
  intro c
  have := qp_sub_abs a b h0 h1 c
  push_cast at this; exact this

theorem segRow_qp_fst (a b : ℚ × ℚ) :
    (segRow (qp a) (qp b)).1 = ![((b.2 - a.2 : ℚ) : ℝ), ((-(b.1 - a.1) : ℚ) : ℝ)] := by
  funext c; fin_cases c <;> simp [segRow]

/-! ## Shared edges with rational ends -/

/-- **A shared edge with rational ends.** The piece `A` lies to the left of `p₁ → p₂`, `B` to the
right; `a`, `b` are points of `A`, `B` off the edge. -/
theorem qedge {A B : Set P} (hA : Convex ℝ A) (hB : Convex ℝ B) {p1 p2 a b : ℚ × ℚ} {M r : ℚ}
    {ta tb : P} {δ : ℝ} (h1A : qp p1 ∈ A) (h2A : qp p2 ∈ A) (h3A : qp a ∈ A)
    (h1B : qp p1 ∈ B) (h2B : qp p2 ∈ B) (h3B : qp b ∈ B)
    (hM : 0 < M) (hr : 0 < r)
    (ha1 : |a.1 - p1.1| ≤ M ∧ |a.2 - p1.2| ≤ M) (ha2 : |a.1 - p2.1| ≤ M ∧ |a.2 - p2.2| ≤ M)
    (hb1 : |b.1 - p1.1| ≤ M ∧ |b.2 - p1.2| ≤ M) (hb2 : |b.1 - p2.1| ≤ M ∧ |b.2 - p2.2| ≤ M)
    (hDa : 4 * r * M ≤ (p2.1 - p1.1) * (a.2 - p1.2) - (p2.2 - p1.2) * (a.1 - p1.1))
    (hDb : 4 * r * M ≤ (p1.1 - p2.1) * (b.2 - p2.2) - (p1.2 - p2.2) * (b.1 - p2.1))
    (hta : ∀ c, |ta c| ≤ δ) (htb : ∀ c, |tb c| ≤ δ) (hδ : 6 * δ < r)
    (hd : Disjoint (interior (Shift A ta)) (interior (Shift B tb))) :
    ((p2.2 - p1.2 : ℚ) : ℝ) * ta 0 - ((p2.1 - p1.1 : ℚ) : ℝ) * ta 1 ≤
      ((p2.2 - p1.2 : ℚ) : ℝ) * tb 0 - ((p2.1 - p1.1 : ℚ) : ℝ) * tb 1 := by
  have bnd : ∀ x y : ℚ × ℚ, |x.1 - y.1| ≤ M → |x.2 - y.2| ≤ M →
      ∀ c, |qp x c - qp y c| ≤ (M : ℝ) := fun x y h0 h1 => qp_sub_abs x y h0 h1
  have key := edge_contact (r := (r : ℝ)) (M := (M : ℝ)) hA hB h1A h2A h3A h1B h2B h3B
    (fun c => ⟨bnd a p1 ha1.1 ha1.2 c, bnd a p2 ha2.1 ha2.2 c⟩)
    (fun c => ⟨bnd b p1 hb1.1 hb1.2 c, bnd b p2 hb2.1 hb2.2 c⟩)
    (by exact_mod_cast hM)
    (by rw [det2_qp]; exact_mod_cast hDa)
    (by rw [det2_qp]; exact_mod_cast hDb)
    (by exact_mod_cast hr) hta htb hδ hd
  rw [segRow_qp_fst] at key
  simp only [dot_two, cons_val_zero, cons_val_one] at key
  push_cast at key ⊢
  linarith

/-- **Parallel horizontal edges.** The lower piece `A` has its top on `y = yA`, the upper piece `B`
its bottom on `y = yB ≤ yA`: then `B` moves up by at least `yA - yB` relative to `A`. -/
theorem floor_contact {A B : Set P} (hA : Convex ℝ A) (hB : Convex ℝ B) {x1 x2 yA yB xa ya xb yb : ℚ}
    {ta tb : P} {δ : ℝ}
    (h1A : qp (x1, yA) ∈ A) (h2A : qp (x2, yA) ∈ A) (h3A : qp (xa, ya) ∈ A)
    (h1B : qp (x1, yB) ∈ B) (h2B : qp (x2, yB) ∈ B) (h3B : qp (xb, yb) ∈ B)
    (hx : x1 + 1 / 2 ≤ x2) (hx2 : x2 ≤ x1 + 2) (hxa : x1 ≤ xa ∧ xa ≤ x2) (hxb : x1 ≤ xb ∧ xb ≤ x2)
    (hya : ya + 1 / 2 ≤ yA) (hya' : yA ≤ ya + 2) (hyb : yB + 1 / 2 ≤ yb) (hyb' : yb ≤ yB + 2)
    (hAB : |yA - yB| ≤ 1 / 1000)
    (hta : ∀ c, |ta c| ≤ δ) (htb : ∀ c, |tb c| ≤ δ) (hδ : 6 * δ + 4 * |(yA : ℝ) - yB| < 1 / 1000)
    (hd : Disjoint (interior (Shift A ta)) (interior (Shift B tb))) :
    ta 1 + (yA - yB : ℚ) ≤ tb 1 := by
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hta 0)
  have hvn : ‖(![0, 1] : P)‖ = 1 := by
    rw [show (![0, 1] : P) = Pi.single 1 1 by funext c; fin_cases c <;> simp]
    simp [Pi.norm_single]
  obtain ⟨hAB1, hAB2⟩ := abs_le.1 hAB
  have hxR : (x1 : ℝ) + 1 / 2 ≤ x2 := by
    have := (Rat.cast_le (K := ℝ)).2 hx; push_cast at this; exact this
  have hdA : 0 < det2 (qp (x1, yA) - qp (x2, yA)) (qp (xa, ya) - qp (x2, yA)) := by
    rw [det2_qp]
    have : (0 : ℚ) < (x1 - x2) * (ya - yA) - (yA - yA) * (xa - x2) := by nlinarith
    exact_mod_cast this
  have hdB : 0 < det2 (qp (x2, yB) - qp (x1, yB)) (qp (xb, yb) - qp (x1, yB)) := by
    rw [det2_qp]
    have : (0 : ℚ) < (x2 - x1) * (yb - yB) - (yB - yB) * (xb - x1) := by nlinarith
    exact_mod_cast this
  have key := tri_contact (A := A) (B := B) (a1 := qp (x2, yA)) (a2 := qp (x1, yA)) (a3 := qp (xa, ya))
    (b1 := qp (x1, yB)) (b2 := qp (x2, yB)) (b3 := qp (xb, yb)) (p := qp ((x1 + x2) / 2, yA))
    (n := ![0, 1]) (v := ![0, 1]) (ta := ta) (tb := tb) (c := (yA : ℝ)) (c' := (yB : ℝ))
    (r := 1 / 40) hA hB h2A h1A h3A h1B h2B h3B hdA hdB
    ⟨(x2 : ℝ) - x1, by linarith,
      by funext c; fin_cases c <;> simp [segRow, qp],
      by simp [segRow, qp]⟩
    ⟨(x2 : ℝ) - x1, by linarith,
      by funext c; fin_cases c <;> simp [segRow, qp],
      by simp [segRow, qp]; ring⟩
    ?_ ?_ ?_ ?_ (by simp) (by simp [qp]) ?_ hd
  · simp only [dot_two, cons_val_zero, cons_val_one] at key
    push_cast; linarith
  all_goals try simp only [qp, cons_val_zero, cons_val_one]
  · have e1 : |(ya : ℝ) - yA| ≤ 2 := by
      rw [abs_le]; constructor <;> (have := (Rat.cast_le (K := ℝ)).2 hya; have := (Rat.cast_le (K := ℝ)).2 hya'; push_cast at *; linarith)
    have e2 : |(xa : ℝ) - x1| ≤ 2 := by
      rw [abs_le]; constructor <;> (have := (Rat.cast_le (K := ℝ)).2 hxa.1; have := (Rat.cast_le (K := ℝ)).2 hxa.2; have := (Rat.cast_le (K := ℝ)).2 hx; have := (Rat.cast_le (K := ℝ)).2 hx2; push_cast at *; linarith)
    have : (1 / 8 : ℚ) ≤ (xa - x1) * (yA - yA) - (ya - yA) * ((x1 + x2) / 2 - x1) := by nlinarith
    have := (Rat.cast_le (K := ℝ)).2 this; push_cast at this ⊢; linarith
  · have e1 : |(yA : ℝ) - ya| ≤ 2 := by
      rw [abs_le]; constructor <;> (have := (Rat.cast_le (K := ℝ)).2 hya; have := (Rat.cast_le (K := ℝ)).2 hya'; push_cast at *; linarith)
    have e2 : |(x2 : ℝ) - xa| ≤ 2 := by
      rw [abs_le]; constructor <;> (have := (Rat.cast_le (K := ℝ)).2 hxa.1; have := (Rat.cast_le (K := ℝ)).2 hxa.2; have := (Rat.cast_le (K := ℝ)).2 hx; have := (Rat.cast_le (K := ℝ)).2 hx2; push_cast at *; linarith)
    have : (1 / 8 : ℚ) ≤ (x2 - xa) * (yA - ya) - (yA - ya) * ((x1 + x2) / 2 - xa) := by nlinarith
    have := (Rat.cast_le (K := ℝ)).2 this; push_cast at this ⊢; linarith
  · have e1 : |(yb : ℝ) - yB| ≤ 2 := by
      rw [abs_le]; constructor <;> (have := (Rat.cast_le (K := ℝ)).2 hyb; have := (Rat.cast_le (K := ℝ)).2 hyb'; push_cast at *; linarith)
    have e2 : |(xb : ℝ) - x2| ≤ 2 := by
      rw [abs_le]; constructor <;> (have := (Rat.cast_le (K := ℝ)).2 hxb.1; have := (Rat.cast_le (K := ℝ)).2 hxb.2; have := (Rat.cast_le (K := ℝ)).2 hx; have := (Rat.cast_le (K := ℝ)).2 hx2; push_cast at *; linarith)
    have : (1 / 10 : ℚ) ≤ (xb - x2) * (yA - yB) - (yb - yB) * ((x1 + x2) / 2 - x2) := by
      nlinarith [mul_le_mul_of_nonpos_left hAB2 (show xb - x2 ≤ 0 by linarith)]
    have := (Rat.cast_le (K := ℝ)).2 this; push_cast at this ⊢; linarith
  · have e1 : |(yB : ℝ) - yb| ≤ 2 := by
      rw [abs_le]; constructor <;> (have := (Rat.cast_le (K := ℝ)).2 hyb; have := (Rat.cast_le (K := ℝ)).2 hyb'; push_cast at *; linarith)
    have e2 : |(x1 : ℝ) - xb| ≤ 2 := by
      rw [abs_le]; constructor <;> (have := (Rat.cast_le (K := ℝ)).2 hxb.1; have := (Rat.cast_le (K := ℝ)).2 hxb.2; have := (Rat.cast_le (K := ℝ)).2 hx; have := (Rat.cast_le (K := ℝ)).2 hx2; push_cast at *; linarith)
    have : (1 / 10 : ℚ) ≤ (x1 - xb) * (yA - yb) - (yB - yb) * ((x1 + x2) / 2 - xb) := by
      nlinarith [mul_le_mul_of_nonpos_left hAB2 (show x1 - xb ≤ 0 by linarith)]
    have := (Rat.cast_le (K := ℝ)).2 this; push_cast at this ⊢; linarith
  · rw [hvn, mul_one]
    have h1 : ‖ta - tb‖ ≤ 2 * δ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c => ?_
      rw [Pi.sub_apply, Real.norm_eq_abs]
      exact (abs_sub _ _).trans (by linarith [hta c, htb c])
    have h2 : |(![0, 1] : P) ⬝ᵥ ta| ≤ δ := by
      rw [dot_two]; simp only [cons_val_zero, cons_val_one, zero_mul, one_mul, zero_add]
      exact hta 1
    have h3 : |(![0, 1] : P) ⬝ᵥ tb| ≤ δ := by
      rw [dot_two]; simp only [cons_val_zero, cons_val_one, zero_mul, one_mul, zero_add]
      exact htb 1
    linarith [abs_nonneg ((yA : ℝ) - yB)]

/-! ## Axis-parallel shared edges -/

/-- A vertical shared edge `x = const`: the left piece moves left of the right piece. -/
theorem vert_contact {A B : Set P} (hA : Convex ℝ A) (hB : Convex ℝ B) {x y1 y2 : ℚ}
    {a b : ℚ × ℚ} {M r : ℚ} {ta tb : P} {δ : ℝ}
    (h1A : qp (x, y1) ∈ A) (h2A : qp (x, y2) ∈ A) (h3A : qp a ∈ A)
    (h1B : qp (x, y1) ∈ B) (h2B : qp (x, y2) ∈ B) (h3B : qp b ∈ B) (hM : 0 < M) (hr : 0 < r)
    (hy : y1 < y2) (ha1 : |a.1 - x| ≤ M ∧ |a.2 - y1| ≤ M) (ha2 : |a.2 - y2| ≤ M)
    (hb1 : |b.1 - x| ≤ M ∧ |b.2 - y1| ≤ M) (hb2 : |b.2 - y2| ≤ M)
    (hDa : 4 * r * M ≤ (y2 - y1) * (x - a.1)) (hDb : 4 * r * M ≤ (y2 - y1) * (b.1 - x))
    (hta : ∀ c, |ta c| ≤ δ) (htb : ∀ c, |tb c| ≤ δ) (hδ : 6 * δ < r)
    (hd : Disjoint (interior (Shift A ta)) (interior (Shift B tb))) : ta 0 ≤ tb 0 := by
  have key := qedge (p1 := (x, y1)) (p2 := (x, y2)) hA hB h1A h2A h3A h1B h2B h3B hM hr
    ha1 ⟨ha1.1, ha2⟩ hb1 ⟨hb1.1, hb2⟩ (by simp only; nlinarith) (by simp only; nlinarith)
    hta htb hδ hd
  simp only [sub_self, Rat.cast_zero, zero_mul, sub_zero] at key
  have hp : (0 : ℝ) < ((y2 - y1 : ℚ) : ℝ) := by exact_mod_cast sub_pos.2 hy
  exact le_of_mul_le_mul_left key hp

/-- A horizontal shared edge `y = const`: the lower piece `B` moves below the upper piece `A`. -/
theorem horiz_contact {A B : Set P} (hA : Convex ℝ A) (hB : Convex ℝ B) {y x1 x2 : ℚ}
    {a b : ℚ × ℚ} {M r : ℚ} {ta tb : P} {δ : ℝ}
    (h1A : qp (x1, y) ∈ A) (h2A : qp (x2, y) ∈ A) (h3A : qp a ∈ A)
    (h1B : qp (x1, y) ∈ B) (h2B : qp (x2, y) ∈ B) (h3B : qp b ∈ B) (hM : 0 < M) (hr : 0 < r)
    (hx : x1 < x2) (ha1 : |a.1 - x1| ≤ M ∧ |a.2 - y| ≤ M) (ha2 : |a.1 - x2| ≤ M)
    (hb1 : |b.1 - x1| ≤ M ∧ |b.2 - y| ≤ M) (hb2 : |b.1 - x2| ≤ M)
    (hDa : 4 * r * M ≤ (x2 - x1) * (a.2 - y)) (hDb : 4 * r * M ≤ (x2 - x1) * (y - b.2))
    (hta : ∀ c, |ta c| ≤ δ) (htb : ∀ c, |tb c| ≤ δ) (hδ : 6 * δ < r)
    (hd : Disjoint (interior (Shift A ta)) (interior (Shift B tb))) : tb 1 ≤ ta 1 := by
  have key := qedge (p1 := (x1, y)) (p2 := (x2, y)) hA hB h1A h2A h3A h1B h2B h3B hM hr
    ha1 ⟨ha2, ha1.2⟩ hb1 ⟨hb2, hb1.2⟩ (by simp only; nlinarith) (by simp only; nlinarith)
    hta htb hδ hd
  simp only [sub_self, Rat.cast_zero, zero_mul, zero_sub] at key
  have hp : (0 : ℝ) < ((x2 - x1 : ℚ) : ℝ) := by exact_mod_cast sub_pos.2 hx
  nlinarith

/-! ## Segments in convex sets -/

theorem qseg_vert {C : Set P} (hC : Convex ℝ C) {x y1 y2 y : ℚ} (h1 : qp (x, y1) ∈ C)
    (h2 : qp (x, y2) ∈ C) (h0 : y1 ≤ y) (h3 : y ≤ y2) : qp (x, y) ∈ C := by
  rcases (h0.trans h3).lt_or_eq with hlt | heq
  · have hd : (0 : ℝ) < (y2 : ℝ) - y1 := sub_pos.2 (by exact_mod_cast hlt)
    set θ : ℝ := ((y : ℝ) - y1) / ((y2 : ℝ) - y1)
    have hy0 : (y1 : ℝ) ≤ y := by exact_mod_cast h0
    have hy3 : (y : ℝ) ≤ y2 := by exact_mod_cast h3
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hd.le
    have hθ1 : θ ≤ 1 := (div_le_one hd).2 (by linarith)
    have := hC h1 h2 (sub_nonneg.2 hθ1) hθ0 (by ring)
    convert this using 1
    funext c; fin_cases c
    · simp [qp]; ring
    · simp only [qp, Fin.mk_one, cons_val_one, cons_val_zero, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      have : θ * ((y2 : ℝ) - y1) = y - y1 := div_mul_cancel₀ _ hd.ne'
      linarith
  · have : y = y1 := by linarith
    rw [this]; exact h1

theorem qseg_horiz {C : Set P} (hC : Convex ℝ C) {y x1 x2 x : ℚ} (h1 : qp (x1, y) ∈ C)
    (h2 : qp (x2, y) ∈ C) (h0 : x1 ≤ x) (h3 : x ≤ x2) : qp (x, y) ∈ C := by
  rcases (h0.trans h3).lt_or_eq with hlt | heq
  · have hd : (0 : ℝ) < (x2 : ℝ) - x1 := sub_pos.2 (by exact_mod_cast hlt)
    set θ : ℝ := ((x : ℝ) - x1) / ((x2 : ℝ) - x1)
    have hy0 : (x1 : ℝ) ≤ x := by exact_mod_cast h0
    have hy3 : (x : ℝ) ≤ x2 := by exact_mod_cast h3
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hd.le
    have hθ1 : θ ≤ 1 := (div_le_one hd).2 (by linarith)
    have := hC h1 h2 (sub_nonneg.2 hθ1) hθ0 (by ring)
    convert this using 1
    funext c; fin_cases c
    · simp only [qp, Fin.zero_eta, cons_val_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have : θ * ((x2 : ℝ) - x1) = x - x1 := div_mul_cancel₀ _ hd.ne'
      linarith
    · simp [qp]; ring
  · have : x = x1 := by linarith
    rw [this]; exact h1

/-! ## The cells of a placement -/

variable (hW : WF S n) {τ : ℚ} (hs : Sm S τ τ) (hτ : 0 < τ) {δ : ℝ}

/-- The output cell `(s, r)` as a set. -/
theorem cell_set {s r : ℕ} (h1 : s < W S) (h2 : r < H n) :
    (outV hW hs hτ (.cell (cc s r h1 h2))).set =
      ((cg S n τ τ true s r).vl (cg_good hW hs h1 h2 (fun _ => hτ))).set := rfl

namespace Plc

variable {hW hs hτ}

/-- **Rows are nondecreasing**: `X(s, r) ≤ X(s + 1, r)`. -/
theorem row_le (pl : Plc hW hs hτ δ) {s r : ℕ} (hs1 : s + 1 < W S) (hr : r < H n)
    (hδ : 6 * δ < 1 / 40) :
    pl.t (.cell (cc s r (by omega) hr)) 0 ≤ pl.t (.cell (cc (s + 1) r hs1 hr)) 0 := by
  have hsW : s < W S := by omega
  have hd := pl.disj _ _ (cc_ne (hs := hsW) (hr := hr) (hs' := hs1) (hr' := hr) (Or.inl (by omega)))
  rw [cell_set, cell_set] at hd
  set gA := cg S n τ τ true s r
  set gB := cg S n τ τ true (s + 1) r
  have hgA : gA.Good := cg_good hW hs hsW hr (fun _ => hτ)
  have hgB : gB.Good := cg_good hW hs hs1 hr (fun _ => hτ)
  set x := Xq S n r (s + 1)
  have hxA : gA.xR = x := xR_of (h := fun h => by omega)
  have hxB : gB.xL = x := xL_of (h := fun h => by omega)
  obtain ⟨xa1, xa2⟩ := cg_xL (out := true) (s := s) (r := r) hW hs
  obtain ⟨xb1, xb2⟩ := cg_xR (out := true) (s := s + 1) (r := r) hW hs
  have hx := (ctx (n := n) hW hs).1 r (s + 1)
  push_cast at hx xb1 xb2
  have ra0 := cg_r0 (out := true) (s := s) (r := r) hW hs
  have ra1 := cg_r1 (out := true) (s := s) (r := r) hW hs
  have la0 := cg_l0 (out := true) (s := s) (r := r) hW hs
  have la1 := cg_l1 (out := true) (s := s) (r := r) hW hs
  have rb0 := cg_r0 (out := true) (s := s + 1) (r := r) hW hs
  have rb1 := cg_r1 (out := true) (s := s + 1) (r := r) hW hs
  have lb0 := cg_l0 (out := true) (s := s + 1) (r := r) hW hs
  have lb1 := cg_l1 (out := true) (s := s + 1) (r := r) hW hs
  have h1A : qp (x, (r : ℚ) + 1 / 4) ∈ (gA.vl hgA).set := by
    rw [← hxA]; exact CellG.pt_right hgA (by linarith) (by linarith)
  have h2A : qp (x, (r : ℚ) + 3 / 4) ∈ (gA.vl hgA).set := by
    rw [← hxA]; exact CellG.pt_right hgA (by linarith) (by linarith)
  have h3A : qp (gA.xL, (r : ℚ) + 1 / 2) ∈ (gA.vl hgA).set :=
    CellG.pt_left hgA (by linarith) (by linarith)
  have h1B : qp (x, (r : ℚ) + 1 / 4) ∈ (gB.vl hgB).set := by
    rw [← hxB]; exact CellG.pt_left hgB (by linarith) (by linarith)
  have h2B : qp (x, (r : ℚ) + 3 / 4) ∈ (gB.vl hgB).set := by
    rw [← hxB]; exact CellG.pt_left hgB (by linarith) (by linarith)
  have h3B : qp (gB.xR, (r : ℚ) + 1 / 2) ∈ (gB.vl hgB).set :=
    CellG.pt_right hgB (by linarith) (by linarith)
  exact vert_contact (M := 2) (r := 1 / 40) (gA.vl hgA).convex (gB.vl hgB).convex
    h1A h2A h3A h1B h2B h3B (by norm_num) (by norm_num) (by linarith)
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    (abs_le.2 ⟨by linarith, by linarith⟩)
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    (abs_le.2 ⟨by linarith, by linarith⟩)
    (by simp only; nlinarith) (by simp only; nlinarith)
    (pl.small _) (pl.small _) (by push_cast; linarith) hd

theorem cg_roof_none {s r : ℕ} (h : r + 1 ≠ H n) : (cg S n τ τ true s r).roof = none := by
  show (if true = true ∧ r + 1 = H n ∧ top S s ≠ .plain then _ else none) = none
  rw [if_neg (fun h' => h h'.2.1)]

/-- **Columns are nondecreasing**: `Y(s, r) ≤ Y(s, r + 1)`. -/
theorem col_le (pl : Plc hW hs hτ δ) {s r : ℕ} (hsW : s < W S) (hr1 : r + 1 < H n)
    (hδ : 6 * δ < 1 / 40) :
    pl.t (.cell (cc s r hsW (by omega))) 1 ≤ pl.t (.cell (cc s (r + 1) hsW hr1)) 1 := by
  have hr : r < H n := by omega
  have hd := pl.disj _ _ (cc_ne (hs := hsW) (hr := hr1) (hs' := hsW) (hr' := hr) (Or.inr (by omega)))
  rw [cell_set, cell_set] at hd
  set gA := cg S n τ τ true s (r + 1)
  set gB := cg S n τ τ true s r
  have hgA : gA.Good := cg_good hW hs hsW hr1 (fun _ => hτ)
  have hgB : gB.Good := cg_good hW hs hsW hr (fun _ => hτ)
  set y := Yt S n τ (r + 1) s
  have hyA : gA.yB = y := yB_of (h := by omega)
  have hyB : gB.yT = y := yT_of (h := by omega)
  have hroof : gB.roof = none := cg_roof_none (by omega)
  obtain ⟨xa1, xa2⟩ := cg_xL (out := true) (s := s) (r := r + 1) hW hs
  obtain ⟨xb1, xb2⟩ := cg_xL (out := true) (s := s) (r := r) hW hs
  have hy := (ctx (n := n) hW hs).2.1 (r + 1) s
  push_cast at hy
  have ba0 := cg_b0 (out := true) hW hs hsW hr1
  have ba1 := cg_b1 (out := true) (s := s) (r := r + 1) hW hs
  have la0 := cg_l0 (out := true) (s := s) (r := r + 1) hW hs
  have la1 := cg_l1 (out := true) (s := s) (r := r + 1) hW hs
  have tb0 := cg_t0 (out := true) (s := s) (r := r) hW hs
  have tb1 := cg_t1 (out := true) (s := s) (r := r) hW hs
  have lb0 := cg_l0 (out := true) (s := s) (r := r) hW hs
  have lb1 := cg_l1 (out := true) (s := s) (r := r) hW hs
  push_cast at la0 la1
  have h1A : qp ((s : ℚ) + 22 / 100, y) ∈ (gA.vl hgA).set := by
    rw [← hyA]; exact CellG.pt_bot hgA (by linarith) (by linarith)
  have h2A : qp ((s : ℚ) + 78 / 100, y) ∈ (gA.vl hgA).set := by
    rw [← hyA]; exact CellG.pt_bot hgA (by linarith) (by linarith)
  have h3A : qp (gA.xL, (r : ℚ) + 3 / 2) ∈ (gA.vl hgA).set :=
    CellG.pt_left hgA (by linarith) (by linarith)
  have h1B : qp ((s : ℚ) + 22 / 100, y) ∈ (gB.vl hgB).set := by
    rw [← hyB]; exact CellG.pt_top hgB hroof (by linarith) (by linarith)
  have h2B : qp ((s : ℚ) + 78 / 100, y) ∈ (gB.vl hgB).set := by
    rw [← hyB]; exact CellG.pt_top hgB hroof (by linarith) (by linarith)
  have h3B : qp (gB.xL, (r : ℚ) + 1 / 2) ∈ (gB.vl hgB).set :=
    CellG.pt_left hgB (by linarith) (by linarith)
  exact horiz_contact (M := 2) (r := 1 / 40) (gA.vl hgA).convex (gB.vl hgB).convex
    h1A h2A h3A h1B h2B h3B (by norm_num) (by norm_num) (by linarith)
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    (abs_le.2 ⟨by linarith, by linarith⟩)
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    (abs_le.2 ⟨by linarith, by linarith⟩)
    (by simp only; nlinarith) (by simp only; nlinarith)
    (pl.small _) (pl.small _) (by push_cast; linarith) hd

theorem del_zero {hc : ℚ} {r s : ℕ} (h : (step S r s).isSome) : del S hc r s = 0 := by
  unfold del; rw [if_pos h]

theorem sw_diag {hc : ℚ} {out : Bool} {s r : ℕ} :
    (cg S n τ hc out (s + 1) (r + 1)).sw = some (Xq S n r (s + 1) + del S hc (r + 1) (s + 1) /
      lamt S n τ (r + 1) (s + 1), Yt S n τ (r + 1) s + del S hc (r + 1) (s + 1)) := by
  simp only [cg, if_pos (show 1 ≤ r + 1 ∧ 1 ≤ s + 1 from ⟨by omega, by omega⟩),
    Nat.add_sub_cancel]

theorem ne_diag {hc : ℚ} {out : Bool} {s r : ℕ} (hr : r + 1 < H n) (hs : s + 1 < W S) :
    (cg S n τ hc out s r).ne = some (Yt S n τ (r + 1) (s + 1) - del S hc (r + 1) (s + 1),
      Xq S n (r + 1) (s + 1) - del S hc (r + 1) (s + 1) / lamt S n τ (r + 1) (s + 1)) := by
  simp only [cg, if_pos (show r + 1 < H n ∧ s + 1 < W S from ⟨hr, hs⟩)]

theorem b0_diag {hc : ℚ} {out : Bool} {s r : ℕ} (h : (step S (r + 1) (s + 1)).isSome) :
    (cg S n τ hc out (s + 1) (r + 1)).b0 = Xq S n r (s + 1) := by
  rw [CellG.b0, sw_diag, del_zero h]; simp

theorem l1_diag {hc : ℚ} {out : Bool} {s r : ℕ} (h : (step S (r + 1) (s + 1)).isSome) :
    (cg S n τ hc out (s + 1) (r + 1)).l1 = Yt S n τ (r + 1) s := by
  rw [CellG.l1, sw_diag, del_zero h]; simp

theorem r1_diag {hc : ℚ} {out : Bool} {s r : ℕ} (hr : r + 1 < H n) (hs : s + 1 < W S)
    (h : (step S (r + 1) (s + 1)).isSome) :
    (cg S n τ hc out s r).r1 = Yt S n τ (r + 1) (s + 1) := by
  rw [CellG.r1, ne_diag hr hs, del_zero h]; simp

theorem t0_diag {hc : ℚ} {out : Bool} {s r : ℕ} (hr : r + 1 < H n) (hs : s + 1 < W S)
    (h : (step S (r + 1) (s + 1)).isSome) :
    (cg S n τ hc out s r).t0 = Xq S n (r + 1) (s + 1) := by
  rw [CellG.t0, ne_diag hr hs, del_zero h]; simp

/-- **A designated diagonal** at the junction `(r + 1, s + 1)`:
`Y(s+1, r+1) ≥ Y(s, r) + λ (X(s, r) - X(s+1, r+1))`. -/
theorem diag_le (pl : Plc hW hs hτ δ) {s r : ℕ} (hs1 : s + 1 < W S) (hr1 : r + 1 < H n)
    (hst : (step S (r + 1) (s + 1)).isSome)
    (hδ : 120 * δ < par S n (rkL S (r + 1) (s + 1))) :
    (lamt S n τ (r + 1) (s + 1) : ℝ) * pl.t (.cell (cc s r (by omega) (by omega))) 0 +
        pl.t (.cell (cc s r (by omega) (by omega))) 1 ≤
      (lamt S n τ (r + 1) (s + 1) : ℝ) * pl.t (.cell (cc (s + 1) (r + 1) hs1 hr1)) 0 +
        pl.t (.cell (cc (s + 1) (r + 1) hs1 hr1)) 1 := by
  have hsW : s < W S := by omega
  have hr : r < H n := by omega
  have hd := pl.disj _ _ (cc_ne (hs := hs1) (hr := hr1) (hs' := hsW) (hr' := hr) (Or.inl (by omega)))
  rw [cell_set, cell_set] at hd
  have hgA : (cg S n τ τ true (s + 1) (r + 1)).Good := cg_good hW hs hs1 hr1 (fun _ => hτ)
  have hgB : (cg S n τ τ true s r).Good := cg_good hW hs hsW hr (fun _ => hτ)
  have hπ0 : 0 < par S n (rkL S (r + 1) (s + 1)) := par_pos _
  obtain ⟨hl1, hl2⟩ := lamt_bd hW hs (r := r + 1) (s := s + 1) (by omega) hr1 (by omega) hs1
  have eX : Xq S n r (s + 1) - Xq S n (r + 1) (s + 1) = par S n (rkL S (r + 1) (s + 1)) :=
    Xq_step (by omega) hr1 (by omega) hs1
  have eY : Yt S n τ (r + 1) s - Yt S n τ (r + 1) (s + 1) =
      lamt S n τ (r + 1) (s + 1) * par S n (rkL S (r + 1) (s + 1)) :=
    Yt_step τ (by omega) hr1 (by omega) hs1
  have hAxL : (cg S n τ τ true (s + 1) (r + 1)).xL = Xq S n (r + 1) (s + 1) :=
    xL_of (h := fun h => by omega)
  have hAyB : (cg S n τ τ true (s + 1) (r + 1)).yB = Yt S n τ (r + 1) (s + 1) := yB_of (h := by omega)
  have hBxR : (cg S n τ τ true s r).xR = Xq S n r (s + 1) := xR_of (h := fun h => by omega)
  have hByT : (cg S n τ τ true s r).yT = Yt S n τ (r + 1) s := yT_of (h := by omega)
  have hroof : (cg S n τ τ true s r).roof = none := cg_roof_none (by omega)
  have h1A : qp (Xq S n (r + 1) (s + 1), Yt S n τ (r + 1) s) ∈
      ((cg S n τ τ true (s + 1) (r + 1)).vl hgA).set := by
    have := ((cg S n τ τ true (s + 1) (r + 1)).vl hgA).mem_set (CellG.l0_mem (cg S n τ τ true (s + 1) (r + 1)))
    rwa [hAxL, l1_diag hst] at this
  have h2A : qp (Xq S n r (s + 1), Yt S n τ (r + 1) (s + 1)) ∈
      ((cg S n τ τ true (s + 1) (r + 1)).vl hgA).set := by
    have := ((cg S n τ τ true (s + 1) (r + 1)).vl hgA).mem_set (CellG.b0_mem (cg S n τ τ true (s + 1) (r + 1)))
    rwa [b0_diag hst, hAyB] at this
  have h1B : qp (Xq S n (r + 1) (s + 1), Yt S n τ (r + 1) s) ∈
      ((cg S n τ τ true s r).vl hgB).set := by
    have := ((cg S n τ τ true s r).vl hgB).mem_set (CellG.t0_mem hroof)
    rwa [t0_diag hr1 hs1 hst, hByT] at this
  have h2B : qp (Xq S n r (s + 1), Yt S n τ (r + 1) (s + 1)) ∈
      ((cg S n τ τ true s r).vl hgB).set := by
    obtain ⟨k, hk⟩ := CellG.r1_mem hgB
    have := ((cg S n τ τ true s r).vl hgB).mem_set hk
    rwa [hBxR, r1_diag hr1 hs1 hst] at this
  obtain ⟨xa1, xa2⟩ := cg_xR (out := true) (s := s + 1) (r := r + 1) hW hs
  obtain ⟨xb1, xb2⟩ := cg_xL (out := true) (s := s) (r := r) hW hs
  push_cast at xa1 xa2
  have ra0 := cg_r0 (out := true) (s := s + 1) (r := r + 1) hW hs
  have ra1 := cg_r1 (out := true) (s := s + 1) (r := r + 1) hW hs
  have lb0 := cg_l0 (out := true) (s := s) (r := r) hW hs
  have lb1 := cg_l1 (out := true) (s := s) (r := r) hW hs
  push_cast at ra0 ra1
  have h3A : qp ((cg S n τ τ true (s + 1) (r + 1)).xR, (r : ℚ) + 3 / 2) ∈
      ((cg S n τ τ true (s + 1) (r + 1)).vl hgA).set :=
    CellG.pt_right hgA (by linarith) (by linarith)
  have h3B : qp ((cg S n τ τ true s r).xL, (r : ℚ) + 1 / 2) ∈ ((cg S n τ τ true s r).vl hgB).set :=
    CellG.pt_left hgB (by linarith) (by linarith)
  have hX := (ctx (n := n) hW hs).1
  have hY := (ctx (n := n) hW hs).2.1
  have x1 := hX (r + 1) (s + 1); have x2 := hX r (s + 1)
  have y1 := hY (r + 1) s; have y2 := hY (r + 1) (s + 1)
  push_cast at x1 x2 y1 y2
  have ha1 : |(cg S n τ τ true (s + 1) (r + 1)).xR - Xq S n (r + 1) (s + 1)| ≤ 2 ∧
      |(r : ℚ) + 3 / 2 - Yt S n τ (r + 1) s| ≤ 2 :=
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have ha2 : |(cg S n τ τ true (s + 1) (r + 1)).xR - Xq S n r (s + 1)| ≤ 2 ∧
      |(r : ℚ) + 3 / 2 - Yt S n τ (r + 1) (s + 1)| ≤ 2 :=
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have hb1 : |(cg S n τ τ true s r).xL - Xq S n (r + 1) (s + 1)| ≤ 2 ∧
      |(r : ℚ) + 1 / 2 - Yt S n τ (r + 1) s| ≤ 2 :=
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have hb2 : |(cg S n τ τ true s r).xL - Xq S n r (s + 1)| ≤ 2 ∧
      |(r : ℚ) + 1 / 2 - Yt S n τ (r + 1) (s + 1)| ≤ 2 :=
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  generalize par S n (rkL S (r + 1) (s + 1)) = π at eX eY hπ0 hδ
  generalize lamt S n τ (r + 1) (s + 1) = lam at eY hl1 hl2 ⊢
  have eY' : Yt S n τ (r + 1) (s + 1) - Yt S n τ (r + 1) s = -(lam * π) := by
    linarith only [eY]
  have hπ0' : 0 ≤ π := hπ0.le
  have hl0 : 0 ≤ lam := by linarith only [hl1]
  have hDa : 4 * (π / 20) * 2 ≤ (Xq S n r (s + 1) - Xq S n (r + 1) (s + 1)) *
      ((r : ℚ) + 3 / 2 - Yt S n τ (r + 1) s) - (Yt S n τ (r + 1) (s + 1) - Yt S n τ (r + 1) s) *
      ((cg S n τ τ true (s + 1) (r + 1)).xR - Xq S n (r + 1) (s + 1)) := by
    rw [eX, eY']
    have h1 : 0 ≤ (cg S n τ τ true (s + 1) (r + 1)).xR - Xq S n (r + 1) (s + 1) := by
      linarith only [xa1, x1]
    have h3 := mul_nonneg (mul_nonneg hl0 hπ0') h1
    have h4 : π * (1 / 2 - 1 / 2000) ≤ π * ((r : ℚ) + 3 / 2 - Yt S n τ (r + 1) s) :=
      mul_le_mul_of_nonneg_left (by linarith only [y1]) hπ0'
    have e : π * ((r : ℚ) + 3 / 2 - Yt S n τ (r + 1) s) -
        -(lam * π) * ((cg S n τ τ true (s + 1) (r + 1)).xR - Xq S n (r + 1) (s + 1)) =
        π * ((r : ℚ) + 3 / 2 - Yt S n τ (r + 1) s) +
        lam * π * ((cg S n τ τ true (s + 1) (r + 1)).xR - Xq S n (r + 1) (s + 1)) := by ring
    rw [e]; linarith only [h3, h4, hπ0']
  have hDb : 4 * (π / 20) * 2 ≤ (Xq S n (r + 1) (s + 1) - Xq S n r (s + 1)) *
      ((r : ℚ) + 1 / 2 - Yt S n τ (r + 1) (s + 1)) - (Yt S n τ (r + 1) s - Yt S n τ (r + 1) (s + 1)) *
      ((cg S n τ τ true s r).xL - Xq S n r (s + 1)) := by
    rw [eY, show Xq S n (r + 1) (s + 1) - Xq S n r (s + 1) = -π by linarith only [eX]]
    have h1 : 0 ≤ Xq S n r (s + 1) - (cg S n τ τ true s r).xL := by linarith only [xb2, x2]
    have h3 := mul_nonneg (mul_nonneg hl0 hπ0') h1
    have h4 : π * (1 / 2 - 1 / 2000) ≤ π * (Yt S n τ (r + 1) (s + 1) - ((r : ℚ) + 1 / 2)) :=
      mul_le_mul_of_nonneg_left (by linarith only [y2]) hπ0'
    have e : -π * ((r : ℚ) + 1 / 2 - Yt S n τ (r + 1) (s + 1)) -
        lam * π * ((cg S n τ τ true s r).xL - Xq S n r (s + 1)) =
        π * (Yt S n τ (r + 1) (s + 1) - ((r : ℚ) + 1 / 2)) +
        lam * π * (Xq S n r (s + 1) - (cg S n τ τ true s r).xL) := by ring
    rw [e]; linarith only [h3, h4, hπ0']
  have hδ' : 6 * δ < ((π / 20 : ℚ) : ℝ) := by
    rw [Rat.cast_div, Rat.cast_ofNat]; linarith only [hδ]
  have key := qedge (M := 2) (r := π / 20) (p1 := (Xq S n (r + 1) (s + 1), Yt S n τ (r + 1) s))
    (p2 := (Xq S n r (s + 1), Yt S n τ (r + 1) (s + 1)))
    (a := ((cg S n τ τ true (s + 1) (r + 1)).xR, (r : ℚ) + 3 / 2))
    (b := ((cg S n τ τ true s r).xL, (r : ℚ) + 1 / 2))
    ((cg S n τ τ true (s + 1) (r + 1)).vl hgA).convex ((cg S n τ τ true s r).vl hgB).convex
    h1A h2A h3A h1B h2B h3B (by norm_num) (div_pos hπ0 (by norm_num)) ha1 ha2 hb1 hb2
    hDa hDb (pl.small _) (pl.small _) hδ' hd
  rw [eX, eY'] at key
  push_cast at key
  have hπ' : (0 : ℝ) < π := by exact_mod_cast hπ0
  have : (π : ℝ) * ((lam : ℝ) * pl.t (.cell (cc s r hsW hr)) 0 + pl.t (.cell (cc s r hsW hr)) 1) ≤
      π * ((lam : ℝ) * pl.t (.cell (cc (s + 1) (r + 1) hs1 hr1)) 0 +
        pl.t (.cell (cc (s + 1) (r + 1) hs1 hr1)) 1) := by linarith only [key]
  exact le_of_mul_le_mul_left this hπ'

end Plc

end Hull.Cham.Lay
