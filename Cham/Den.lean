import Cham.CloseCells

/-!
# A common denominator of the zero tiling

Every vertex coordinate of the pieces of the zero tiling is an integer over `D₁`, and at most
`R₁` in absolute value.
-/

namespace Hull.Cham

/-- Coordinates of all vertices of a cell satisfy a property satisfied by its parameters. -/
theorem CellG.verts_coord (p : ℚ → Prop) (g : CellG) (h1 : p g.xL) (h2 : p g.xR) (h3 : p g.yB)
    (h4 : p g.yT) (hsw : ∀ c, g.sw = some c → p c.1 ∧ p c.2) (hse : ∀ c, g.se = some c → p c.1 ∧ p c.2)
    (hne : ∀ c, g.ne = some c → p c.1 ∧ p c.2) (hnw : ∀ c, g.nw = some c → p c.1 ∧ p c.2)
    (hroof : ∀ t, g.roof = some t → p t.1 ∧ p t.2) : ∀ a ∈ g.verts, p a.1.1 ∧ p a.1.2 := by
  intro a ha
  rcases g with ⟨xL, xR, yB, yT, sw, se, ne, nw, roof⟩
  simp only at h1 h2 h3 h4 hsw hse hne hnw hroof
  rcases sw with _ | ⟨c1, c2⟩ <;> rcases se with _ | ⟨d1, d2⟩ <;> rcases roof with _ | ⟨t1, t2⟩ <;>
  rcases ne with _ | ⟨e1, e2⟩ <;> rcases nw with _ | ⟨f1, f2⟩ <;>
  simp only [CellG.verts, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at ha <;>
  simp only [Option.some.injEq, forall_eq', reduceCtorEq, false_imp_iff,
    forall_const] at hsw hse hne hnw hroof <;>
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp_all

/-- `x` is an integer over `D`. -/
def Den (D : ℕ) (x : ℚ) : Prop := ∃ z : ℤ, (D : ℚ) * x = z

namespace Den

variable {D E : ℕ} {x y : ℚ}

theorem intCast (D : ℕ) (z : ℤ) : Den D z := ⟨D * z, by push_cast; ring⟩

theorem natCast (D : ℕ) (k : ℕ) : Den D k := ⟨D * k, by push_cast; ring⟩

theorem zero (D : ℕ) : Den D 0 := ⟨0, by simp⟩

theorem one (D : ℕ) : Den D 1 := ⟨D, by simp⟩

theorem add (hx : Den D x) (hy : Den D y) : Den D (x + y) := by
  obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy
  exact ⟨a + b, by push_cast; rw [mul_add, ha, hb]⟩

theorem neg (hx : Den D x) : Den D (-x) := by
  obtain ⟨a, ha⟩ := hx; exact ⟨-a, by push_cast; rw [mul_neg, ha]⟩

theorem sub (hx : Den D x) (hy : Den D y) : Den D (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem dvd (h : D ∣ E) (hx : Den D x) : Den E x := by
  obtain ⟨m, rfl⟩ := h
  obtain ⟨a, ha⟩ := hx
  exact ⟨m * a, by push_cast; rw [mul_comm (D : ℚ), mul_assoc, ha]⟩

theorem mul (hx : Den D x) (hy : Den E y) : Den (D * E) (x * y) := by
  obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy
  exact ⟨a * b, by push_cast; rw [← ha, ← hb]; ring⟩

theorem sum {α : Type*} {s : Finset α} {f : α → ℚ} (h : ∀ i ∈ s, Den D (f i)) :
    Den D (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero D
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem ite {p : Prop} [Decidable p] (hx : Den D x) (hy : Den D y) : Den D (if p then x else y) := by
  split_ifs <;> assumption

theorem inv_pow (N k : ℕ) : Den (N ^ k) ((1 / (N : ℚ)) ^ k) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rcases k with _ | k
    · simpa using one 1
    · simpa using zero _
  · exact ⟨1, by push_cast; rw [← mul_pow]; field_simp; simp⟩

theorem div_nat (z : ℤ) (N : ℕ) : Den N (z / N) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simpa using zero 0
  · exact ⟨z, by field_simp⟩

end Den

namespace Lay

open Sig

variable {S : Sys} {n : ℕ}

/-- A bound on the ranks of the parameters. -/
def Km (S : Sys) (n : ℕ) : ℕ := (W S + 1) * (H n + 1)

theorem rkX_le {q : ℕ × ℕ} (hq : q ∈ Par (H n) (W S)) : rkX S n q ≤ Km S n := by
  rw [mem_par] at hq
  have h1 : (H n - 1) * (W S - 1) ≤ H n * W S := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  have h2 : (q.1 - 1) * (W S - 1) ≤ H n * W S :=
    Nat.mul_le_mul (by omega) (Nat.sub_le _ _)
  have e : Km S n = H n * W S + H n + W S + 1 := by unfold Km; ring
  unfold rkX rkL
  split_ifs <;> omega

theorem rkY_le {q : ℕ × ℕ} (hq : q ∈ Par (W S) (H n)) : rkY S n q ≤ Km S n := by
  rw [mem_par] at hq
  have h1 : (H n - 1) * (W S - 1) ≤ H n * W S := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  have h2 : (q.2 - 1) * (W S - 1) ≤ H n * W S :=
    Nat.mul_le_mul (by omega) (Nat.sub_le _ _)
  have e : Km S n = H n * W S + H n + W S + 1 := by unfold Km; ring
  unfold rkY rkL
  split_ifs <;> omega

theorem den_Xq (r s : ℕ) : Den (Nb S n ^ Km S n) (Xq S n r s) := by
  unfold Xq
  refine (Den.natCast _ s).add (Den.sum fun q hq => Den.ite ?_ (Den.zero _))
  have hk := rkX_le hq
  have : Den (1 * Nb S n ^ rkX S n q) (aX q * par S n (rkX S n q)) :=
    Den.mul (by unfold aX; split_ifs <;> simp [Den.one, Den.neg]) (Den.inv_pow _ _)
  rw [one_mul] at this
  exact this.dvd (pow_dvd_pow _ hk)

theorem den_Yq (hW : WF S n) (r s : ℕ) : Den (Dlam S n * Nb S n ^ Km S n) (Yq S n (lam0 S n) r s) := by
  unfold Yq
  refine (Den.natCast _ r).add (Den.sum fun q hq => Den.ite ?_ (Den.zero _))
  have hk := rkY_le hq
  obtain ⟨-, z, hz, -⟩ := aY_int hW hq
  exact (Den.mul ⟨z, hz⟩ (Den.inv_pow _ _)).dvd (Nat.mul_dvd_mul_left _ (pow_dvd_pow _ hk))

theorem den_aL (a : ℕ) : Den (20 * n * 10 ^ 9 * W S) (aL S n a / 5) := by
  have e : aL S n a / 5 = ((2 * n + a : ℕ) : ℤ) / ((20 * n * 10 ^ 9 * W S : ℕ) : ℚ) := by
    unfold aL alpha; push_cast
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have : (0 : ℚ) < W S := W_pos
      have : (0 : ℚ) < n := by exact_mod_cast hn
      field_simp; ring
  rw [e]; exact Den.div_nat _ _

theorem den_aR (a : ℕ) : Den (20 * n * 10 ^ 9 * W S) (aR S n a / 5) := by
  have e : aR S n a / 5 = ((3 * n + a : ℕ) : ℤ) / ((20 * n * 10 ^ 9 * W S : ℕ) : ℚ) := by
    unfold aR alpha; push_cast
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have : (0 : ℚ) < W S := W_pos
      have : (0 : ℚ) < n := by exact_mod_cast hn
      field_simp; ring
  rw [e]; exact Den.div_nat _ _

theorem den_tri (j : ℕ) : Den (5 * (nT S + 1) + j + 1) ((1 / 5 - 0) / gOf S j) := by
  have e : (1 / 5 - 0) / gOf S j = ((nT S + 1 : ℕ) : ℤ) / ((5 * (nT S + 1) + j + 1 : ℕ) : ℚ) := by
    unfold gOf; push_cast
    have : (0 : ℚ) < nT S + 1 := by positivity
    field_simp; ring
  rw [e]; exact Den.div_nat _ _

/-- **The common denominator.** -/
def D₁ (S : Sys) (n : ℕ) : ℕ :=
  10 * (Dlam S n * Nb S n ^ Km S n) * (20 * n * 10 ^ 9 * W S) *
    ∏ j ∈ Finset.range (nT S), (5 * (nT S + 1) + j + 1)

theorem D₁_pos (hW : WF S n) : 0 < D₁ S n := by
  have hD := Dlam_pos (S := S) (n := n)
  have hN : 0 < Nb S n := by exact_mod_cast (Nb_pos (S := S) (n := n))
  have hn := hW.n1
  have hWp : 0 < W S := by unfold W; omega
  have h9 : 0 < (10 : ℕ) ^ 9 := pow_pos (by norm_num) 9
  have hNk : 0 < Nb S n ^ Km S n := pow_pos hN _
  have a1 : 0 < 10 * (Dlam S n * Nb S n ^ Km S n) := Nat.mul_pos (by norm_num) (Nat.mul_pos hD hNk)
  have a2 : 0 < 20 * n * 10 ^ 9 * W S :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) h9) hWp
  have a3 : 0 < ∏ j ∈ Finset.range (nT S), (5 * (nT S + 1) + j + 1) :=
    Finset.prod_pos fun j _ => by omega
  exact Nat.mul_pos (Nat.mul_pos a1 a2) a3

theorem dvd_D₁_Yq : Dlam S n * Nb S n ^ Km S n ∣ D₁ S n := by
  unfold D₁; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_mul_left _ _) _) _

theorem dvd_D₁_Xq : Nb S n ^ Km S n ∣ D₁ S n :=
  (dvd_mul_left _ _).trans dvd_D₁_Yq

theorem dvd_D₁_a : 20 * n * 10 ^ 9 * W S ∣ D₁ S n := by
  unfold D₁; exact Dvd.dvd.mul_right (dvd_mul_left _ _) _

theorem dvd_D₁_10 : 10 ∣ D₁ S n := by
  unfold D₁; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_mul_right _ _) _) _

theorem dvd_D₁_tri {j : ℕ} (hj : j < nT S) : 5 * (nT S + 1) + j + 1 ∣ D₁ S n := by
  unfold D₁
  exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ (Finset.mem_range.2 hj)) _


/-! ## The vertices of the zero tiling -/

/-- A small coordinate: an integer over `D₁`, at most `W + H + 3`. -/
def Qc (S : Sys) (n : ℕ) (x : ℚ) : Prop := Den (D₁ S n) x ∧ |x| ≤ W S + H n + 3

theorem den1_fifth : Den (D₁ S n) (1 / 5) :=
  (by simpa using Den.div_nat 1 5 : Den 5 (1 / 5)).dvd ((by norm_num : 5 ∣ 10).trans dvd_D₁_10)

theorem qc_nat (k : ℕ) (hk : k ≤ W S + H n + 3) : Qc S n k :=
  ⟨Den.natCast _ _, by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hk⟩

theorem qc_Xq (hW : WF S n) (r s : ℕ) (hs : s ≤ W S) : Qc S n (Xq S n r s) := by
  have hW2 : 2 ≤ W S := by have := W_ge hW; omega
  have h := abs_le.1 (nearX_q (S := S) (n := n) r s hW2)
  have hβ := βq_le hW
  have hs' : (s : ℚ) ≤ W S := by exact_mod_cast hs
  have : (0 : ℚ) ≤ H n := by positivity
  refine ⟨(den_Xq r s).dvd dvd_D₁_Xq, abs_le.2 ⟨by linarith, by linarith⟩⟩

theorem qc_Yt (hW : WF S n) (r s : ℕ) (hr : r ≤ H n) : Qc S n (Yt S n 0 r s) := by
  rw [Yt_zero']
  have h := abs_le.1 (nearY_q hW (S := S) (n := n) r s)
  have hβ := βq_le hW
  have hr' : (r : ℚ) ≤ H n := by exact_mod_cast hr
  have : (0 : ℚ) ≤ W S := by positivity
  refine ⟨(den_Yq hW r s).dvd dvd_D₁_Yq, abs_le.2 ⟨by linarith, by linarith⟩⟩

theorem qc_Yt_fifth (hW : WF S n) (r s : ℕ) (hr : r ≤ H n) (σ : ℚ) (hσ : σ = 1 / 5 ∨ σ = -(1 / 5)) :
    Qc S n (Yt S n 0 r s + σ) := by
  rw [Yt_zero']
  have h := abs_le.1 (nearY_q hW (S := S) (n := n) r s)
  have hβ := βq_le hW
  have hr' : (r : ℚ) ≤ H n := by exact_mod_cast hr
  have : (0 : ℚ) ≤ W S := by positivity
  have hd : Den (D₁ S n) σ := by rcases hσ with rfl | rfl; exacts [den1_fifth, den1_fifth.neg]
  refine ⟨((den_Yq hW r s).dvd dvd_D₁_Yq).add hd, abs_le.2 ⟨?_, ?_⟩⟩ <;>
    rcases hσ with rfl | rfl <;> linarith

theorem qc_H_fifth : Qc S n ((H n : ℚ) - 1 / 5) := by
  refine ⟨(Den.natCast _ _).sub den1_fifth, ?_⟩
  have : (1 : ℚ) ≤ H n := by exact_mod_cast (show 1 ≤ H n by unfold H; omega)
  have : (0 : ℚ) ≤ W S := by positivity
  rw [abs_of_nonneg (by linarith)]; linarith

theorem aL5_le (hW : WF S n) {a : ℕ} (ha : a < n) : 0 < aL S n a / 5 ∧ aL S n a / 5 ≤ 1 := by
  have := aL_mem hW ha; have := alpha_le (S := S); have := alpha_pos (S := S)
  constructor <;> linarith

theorem aR5_le (hW : WF S n) {a : ℕ} (ha : a < n) : 0 < aR S n a / 5 ∧ aR S n a / 5 ≤ 1 := by
  have := aR_mem hW ha; have := alpha_le (S := S); have := alpha_pos (S := S)
  constructor <;> linarith

theorem qc_aL (hW : WF S n) {a : ℕ} (ha : a < n) : Qc S n (aL S n a / 5) := by
  obtain ⟨h0, h1⟩ := aL5_le hW ha
  have : (0 : ℚ) ≤ W S := by positivity
  have : (0 : ℚ) ≤ H n := by positivity
  exact ⟨(den_aL a).dvd dvd_D₁_a, by rw [abs_of_pos h0]; linarith⟩

theorem qc_aR (hW : WF S n) {a : ℕ} (ha : a < n) : Qc S n ((W S : ℚ) - aR S n a / 5) := by
  obtain ⟨h0, h1⟩ := aR5_le hW ha
  have : (1 : ℚ) ≤ W S := by exact_mod_cast (show 1 ≤ W S by unfold W; omega)
  have : (0 : ℚ) ≤ H n := by positivity
  exact ⟨(Den.natCast _ _).sub ((den_aR a).dvd dvd_D₁_a),
    by rw [abs_of_nonneg (by linarith)]; linarith⟩

theorem qc_tri (hW : WF S n) {j : ℕ} (hj : j < nT S) (s : ℕ) (hs : s ≤ W S) (σ : ℚ)
    (hσ : σ = 1 ∨ σ = -1) : Qc S n (Xq S n (H n - 1) s + σ * ((1 / 5 - 0) / gOf S j)) := by
  have hW2 : 2 ≤ W S := by have := W_ge hW; omega
  have h := abs_le.1 (nearX_q (S := S) (n := n) (H n - 1) s hW2)
  have hβ := βq_le hW
  have hs' : (s : ℚ) ≤ W S := by exact_mod_cast hs
  have : (0 : ℚ) ≤ H n := by positivity
  have g1 := gOf_gt (S := S) j
  have he : 0 < (1 / 5 - 0) / gOf S j ∧ (1 / 5 - 0) / gOf S j ≤ 1 :=
    ⟨div_pos (by norm_num) (by linarith), by rw [div_le_one (by linarith)]; linarith⟩
  have hd : Den (D₁ S n) ((1 / 5 - 0) / gOf S j) := (den_tri j).dvd (dvd_D₁_tri hj)
  refine ⟨((den_Xq _ s).dvd dvd_D₁_Xq).add ?_, abs_le.2 ⟨?_, ?_⟩⟩
  · rcases hσ with rfl | rfl
    · rw [one_mul]; exact hd
    · rw [neg_one_mul]; exact hd.neg
  all_goals rcases hσ with rfl | rfl <;> nlinarith

theorem fl_zero (s : ℕ) : fl S 0 s = 0 := by unfold fl; ring

/-- **The vertices of a cell of the zero tiling.** -/
theorem qc_cell (hW : WF S n) {s r : ℕ} (hs : s < W S) (hr : r < H n) :
    ∀ a ∈ (cg S n 0 0 false s r).verts, Qc S n a.1.1 ∧ Qc S n a.1.2 := by
  have hWH : 1 ≤ W S + H n + 3 := by omega
  apply CellG.verts_coord
  · show Qc S n (if paired n r ∧ s = 0 then 0 else Xq S n r s)
    split_ifs
    · exact_mod_cast qc_nat 0 (by omega)
    · exact qc_Xq hW r s hs.le
  · show Qc S n (if paired n r ∧ s + 1 = W S then (W S : ℚ) - 0 else Xq S n r (s + 1))
    split_ifs
    · rw [sub_zero]; exact qc_nat _ (by omega)
    · exact qc_Xq hW r (s + 1) hs
  · show Qc S n (if r = 0 then -fl S 0 s else Yt S n 0 r s)
    split_ifs
    · rw [fl_zero, neg_zero]; exact_mod_cast qc_nat 0 (by omega)
    · exact qc_Yt hW r s hr.le
  · show Qc S n (if r + 1 = H n then (H n : ℚ) - 0 else Yt S n 0 (r + 1) s)
    split_ifs
    · rw [sub_zero]; exact qc_nat _ (by omega)
    · exact qc_Yt hW (r + 1) s hr
  · intro c hc
    simp only [cg] at hc
    split_ifs at hc with h1 h2
    · cases hc
      simp only [del_zero, zero_div, add_zero]
      exact ⟨qc_Xq hW _ s hs.le, qc_Yt hW r _ hr.le⟩
    · rcases ha : ancOf n r with _ | a <;> rw [ha] at hc <;> cases hc
      obtain ⟨-, ha'⟩ := ancOf_spec ha
      simp only [zero_div, sub_zero]
      exact ⟨qc_aL hW ha', qc_Yt_fifth hW r 0 hr.le _ (Or.inl rfl)⟩
  · intro c hc
    simp only [cg] at hc
    split_ifs at hc with h1
    rcases ha : ancOf n r with _ | a <;> rw [ha] at hc <;> cases hc
    obtain ⟨-, ha'⟩ := ancOf_spec ha
    simp only [zero_div, sub_zero]
    exact ⟨qc_aR hW ha', qc_Yt_fifth hW r _ hr.le _ (Or.inl rfl)⟩
  · intro c hc
    simp only [cg] at hc
    split_ifs at hc with h1 h2 h3
    · cases hc
      simp only [del_zero, zero_div, sub_zero]
      exact ⟨qc_Yt hW _ _ (by omega), qc_Xq hW _ _ (by omega)⟩
    · rcases ha : ancOf n (r + 1) with _ | a <;> rw [ha] at hc <;> cases hc
      obtain ⟨-, ha'⟩ := ancOf_spec ha
      simp only [zero_div, add_zero]
      refine ⟨?_, qc_aR hW ha'⟩
      have := qc_Yt_fifth hW (r + 1) (W S - 1) hr _ (Or.inr rfl)
      rwa [← sub_eq_add_neg] at this
    · rcases ha : triOf S (s + 1) with _ | j <;> rw [ha] at hc <;> cases hc
      obtain ⟨hj, -⟩ := triOf_spec ha
      refine ⟨qc_H_fifth, ?_⟩
      have := qc_tri hW hj (s + 1) hs (-1) (Or.inr rfl)
      rwa [neg_one_mul, ← sub_eq_add_neg] at this
  · intro c hc
    simp only [cg] at hc
    split_ifs at hc with h1 h2
    · rcases ha : ancOf n (r + 1) with _ | a <;> rw [ha] at hc <;> cases hc
      obtain ⟨-, ha'⟩ := ancOf_spec ha
      simp only [zero_div, add_zero]
      refine ⟨qc_aL hW ha', ?_⟩
      have := qc_Yt_fifth hW (r + 1) 0 hr _ (Or.inr rfl)
      rwa [← sub_eq_add_neg] at this
    · rcases ha : triOf S s with _ | j <;> rw [ha] at hc <;> cases hc
      obtain ⟨hj, -⟩ := triOf_spec ha
      refine ⟨?_, qc_H_fifth⟩
      have := qc_tri hW hj s hs.le 1 (Or.inl rfl)
      rwa [one_mul] at this
  · intro t ht
    rw [cg0_roof] at ht
    cases ht

/-- The bound on the coordinates, as a natural number. -/
def R₁ (S : Sys) (n : ℕ) : ℕ := 10 ^ 9 * ((W S + 1) * (H n + 1)) ^ 2 + W S + H n + 10

theorem Tb_eq : Tb S n = ((10 ^ 9 * ((W S + 1) * (H n + 1)) ^ 2 : ℕ) : ℚ) := by
  unfold Tb; push_cast; ring

/-- A coordinate of the zero tiling. -/
def Vc (S : Sys) (n : ℕ) (x : ℚ) : Prop := Den (D₁ S n) x ∧ |x| ≤ R₁ S n

theorem Qc.vc {x : ℚ} (h : Qc S n x) : Vc S n x := by
  refine ⟨h.1, h.2.trans ?_⟩
  unfold R₁; push_cast
  have : (0 : ℚ) ≤ 10 ^ 9 * ((W S + 1) * (H n + 1)) ^ 2 := by positivity
  linarith

theorem vc_int (z : ℤ) (hz : |z| ≤ W S + H n + 3) : Vc S n z :=
  Qc.vc ⟨Den.intCast _ _, by exact_mod_cast hz⟩

/-- **The vertices of the zero tiling.** -/
theorem vc_tmpl (hW : WF S n) (k : Pc (tmpl S n)) :
    ∀ a ∈ (tmplV hW k).L, Vc S n a.1.1 ∧ Vc S n a.1.2 := by
  have hWH : (1 : ℚ) ≤ W S := by exact_mod_cast (show 1 ≤ W S by unfold W; omega)
  have hH1 : (1 : ℚ) ≤ H n := by exact_mod_cast (show 1 ≤ H n by unfold H; omega)
  have h10 : (10 : ℕ) ∣ D₁ S n := dvd_D₁_10
  have hT : Vc S n (Tb S n) := by
    rw [Tb_eq]; refine ⟨Den.natCast _ _, ?_⟩
    rw [abs_of_nonneg (by positivity)]; unfold R₁; push_cast
    have : (0 : ℚ) ≤ W S := by positivity
    have : (0 : ℚ) ≤ H n := by positivity
    linarith
  have hTT : |Tb S n| ≤ R₁ S n - W S - H n - 10 := by
    rw [Tb_eq, abs_of_nonneg (by positivity)]; unfold R₁; push_cast; linarith
  have i7 : Vc S n (-7) := by
    have := vc_int (S := S) (n := n) (-7) (by
      have : (1 : ℤ) ≤ W S := by exact_mod_cast (show 1 ≤ W S by unfold W; omega)
      have : (4 : ℤ) ≤ H n := by exact_mod_cast (show 4 ≤ H n by unfold H; omega)
      rw [abs_of_neg (by norm_num)]; linarith)
    simpa using this
  have i0 : Vc S n 0 := by simpa using vc_int (S := S) (n := n) 0 (by positivity)
  have iW : Vc S n (W S) := by
    have := vc_int (S := S) (n := n) (W S) (by rw [abs_of_nonneg (by positivity)]; linarith)
    simpa using this
  have iH : Vc S n (H n) := by
    have := vc_int (S := S) (n := n) (H n) (by rw [abs_of_nonneg (by positivity)]; linarith)
    simpa using this
  have iW7 : Vc S n ((W S : ℚ) + 7) := by
    have := vc_int (S := S) (n := n) (W S + 7) (by
      have : (4 : ℤ) ≤ H n := by exact_mod_cast (show 4 ≤ H n by unfold H; omega)
      rw [abs_of_nonneg (by positivity)]; linarith)
    simpa using this
  have iH1 : Vc S n ((H n : ℚ) - 1) := by
    have := vc_int (S := S) (n := n) (H n - 1) (by
      have : (1 : ℤ) ≤ H n := by exact_mod_cast (show 1 ≤ H n by unfold H; omega)
      rw [abs_of_nonneg (by linarith)]; linarith)
    simpa using this
  cases k with
  | base =>
    intro a ha
    simp only [tmplV, Pc'.base, List.mem_cons, List.not_mem_nil, or_false] at ha
    have mT : Vc S n (-Tb S n) := ⟨hT.1.neg, by rw [abs_neg]; exact hT.2⟩
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact ⟨i7, mT⟩
    · refine ⟨⟨(by simpa using Den.div_nat (W S : ℤ) 2 : Den 2 ((W S : ℚ) / 2)).dvd
          ((by norm_num : 2 ∣ 10).trans h10), ?_⟩, ⟨hT.1.neg.sub ?_, ?_⟩⟩
      · rw [abs_of_nonneg (by positivity)]; unfold R₁; push_cast
        have : (0 : ℚ) ≤ 10 ^ 9 * ((W S + 1) * (H n + 1)) ^ 2 := by positivity
        have : (0 : ℚ) ≤ H n := by positivity
        linarith
      · have e : ((W S : ℚ) / 2 + 7) / 5 = ((W S + 14 : ℕ) : ℤ) / ((10 : ℕ) : ℚ) := by
          push_cast; ring
        rw [e]; exact (Den.div_nat _ _).dvd h10
      · have hT0 : (0 : ℚ) ≤ Tb S n := by rw [Tb_eq]; positivity
        rw [abs_of_nonpos (by have : (0 : ℚ) ≤ W S := by positivity
                              linarith)]
        rw [abs_of_nonneg hT0] at hTT
        linarith
    · exact ⟨iW7, mT⟩
    · exact ⟨iW7, i0⟩
    · exact ⟨i7, i0⟩
  | wl =>
    intro a ha
    simp only [tmplV, Pc'.wl, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact ⟨i7, i0⟩
    · exact ⟨i0, i0⟩
    · exact ⟨i0, iH⟩
    · exact ⟨i7, iH1⟩
  | wr =>
    intro a ha
    simp only [tmplV, Pc'.wr, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact ⟨iW, i0⟩
    · exact ⟨iW7, i0⟩
    · exact ⟨iW7, iH1⟩
    · exact ⟨iW, iH⟩
  | cell k =>
    intro a ha
    obtain ⟨h1, h2⟩ := qc_cell hW (cellW k) (cellH k) a ha
    exact ⟨h1.vc, h2.vc⟩
  | ancL i =>
    intro a ha
    have hi : (i : ℕ) < n := i.2
    have hr : 3 * (i : ℕ) + 3 ≤ H n := by unfold H; omega
    simp only [tmplV, Pc'.ancL, List.mem_cons, List.not_mem_nil, or_false] at ha
    have y1 := qc_Yt_fifth hW (3 * i + 3) 0 hr _ (Or.inr rfl)
    have y2 := qc_Yt_fifth hW (3 * i + 3) 0 hr _ (Or.inl rfl)
    have y0 := qc_Yt hW (3 * i + 3) 0 hr
    rw [Yt_zero', ← sub_eq_add_neg] at y1
    rw [Yt_zero'] at y2 y0
    rcases ha with rfl | rfl | rfl
    · exact ⟨i0, y1.vc⟩
    · exact ⟨(qc_aL hW hi).vc, y0.vc⟩
    · exact ⟨i0, y2.vc⟩
  | ancR i =>
    intro a ha
    have hi : (i : ℕ) < n := i.2
    have hr : 3 * (i : ℕ) + 3 ≤ H n := by unfold H; omega
    simp only [tmplV, Pc'.ancR, List.mem_cons, List.not_mem_nil, or_false] at ha
    have y1 := qc_Yt_fifth hW (3 * i + 3) (W S - 1) hr _ (Or.inr rfl)
    have y2 := qc_Yt_fifth hW (3 * i + 3) (W S - 1) hr _ (Or.inl rfl)
    have y0 := qc_Yt hW (3 * i + 3) (W S - 1) hr
    rw [Yt_zero', ← sub_eq_add_neg] at y1
    rw [Yt_zero'] at y2 y0
    rcases ha with rfl | rfl | rfl
    · exact ⟨(qc_aR hW hi).vc, y0.vc⟩
    · exact ⟨iW, y1.vc⟩
    · exact ⟨iW, y2.vc⟩
  | top j =>
    intro a ha
    have hj : (j : ℕ) < nT S := j.2
    have hs : triSeam S j ≤ W S := (tri_lt hj).le
    simp only [tmplV, Pc'.top, Pc'.topList, List.mem_cons, List.not_mem_nil, or_false] at ha
    have x1 := qc_tri hW hj (triSeam S j) hs (-1) (Or.inr rfl)
    have x2 := qc_tri hW hj (triSeam S j) hs 1 (Or.inl rfl)
    rw [neg_one_mul, ← sub_eq_add_neg] at x1
    rw [one_mul] at x2
    have iH0 : Vc S n ((H n : ℚ) - 0) := by rw [sub_zero]; exact iH
    rcases ha with rfl | rfl | rfl
    · exact ⟨x1.vc, iH0⟩
    · exact ⟨(qc_Xq hW _ _ hs).vc, qc_H_fifth.vc⟩
    · exact ⟨x2.vc, iH0⟩

end Lay

end Hull.Cham
