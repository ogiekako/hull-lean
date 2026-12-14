import Per.Lay
import Per.PLayOK

/-!
# Distinct slopes in the layout

The step factors of the designated junctions are coded (`TCode`); distinct codes have values at
least `dlt n` apart (`TCode.val_gap`). With the amplitudes `α a` distinct and close to each other,
the slopes `θ / α_a` of two distinct designated junctions differ as soon as a junction is determined
by its signal and code (`GSys.LamOK`); the undesignated slopes `lamU` lie above all of them and are
distinct among themselves. This gives the hypothesis `lamI` of the rigidity argument.
-/

namespace Hull.Per

namespace TCode

/-- The codes in range. -/
def Ok (n : ℕ) : TCode → Prop
  | ord _ j => j ≤ n
  | jn _ q => q < 2 * n
  | jz _ => True
  | cz => True
  | c1 p => p < n
  | c2 p => p < n
  | c4 p => p < n

/-- The band of a code: the values of distinct bands are far apart. -/
def band : TCode → ℕ
  | cz => 0
  | c1 _ => 1
  | c2 _ => 2
  | c4 _ => 3
  | ord e _ => 4 + e
  | jn e _ => 8 + 2 * e
  | jz e => 9 + 2 * e

/-- The lower ends of the bands. -/
def lo (b : ℕ) : ℚ := [1 / 2, 7 / 4, 11 / 4, 7 / 2, 4, 8, 16, 32, 384, 512, 768, 1024].getD b 0

/-- The upper ends of the bands. -/
def hi (b : ℕ) : ℚ := [1 / 2, 1765 / 1000, 276 / 100, 351 / 100, 6, 12, 24, 48, 395, 512, 789,
  1024].getD b 0

theorem band_lt (x : TCode) : x.band < 12 := by
  cases x with
  | ord e j => fin_cases e <;> simp [band]
  | jn e q => fin_cases e <;> simp [band]
  | jz e => fin_cases e <;> simp [band]
  | _ => simp [band]

theorem hi_lo {b b' : ℕ} (h : b < b') (h' : b' < 12) : hi b + 1 / 4 ≤ lo b' := by
  interval_cases b' <;> interval_cases b <;> norm_num [lo, hi]

theorem dlt_pos (n : ℕ) : 0 < dlt n := by unfold dlt; positivity

theorem mul_dlt_lt {n p : ℕ} (h : p < n) : (p : ℚ) * dlt n < 1 / 100 := by
  unfold dlt
  have : (p : ℚ) < n + 1 := by exact_mod_cast Nat.lt_succ_of_lt h
  rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

theorem mul_dlt_lt2 {n q : ℕ} (h : q < 2 * n) : (q : ℚ) * dlt n < 1 / 50 := by
  unfold dlt
  have : (q : ℚ) < 2 * (n + 1) := by
    have : (q : ℚ) < 2 * n := by exact_mod_cast h
    linarith
  rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

theorem dlt_le (n : ℕ) : dlt n ≤ 1 / 100 := by
  unfold dlt
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have : (0 : ℚ) ≤ n := by positivity
  linarith

theorem val_mem {n : ℕ} {x : TCode} (hx : x.Ok n) :
    lo x.band ≤ x.val n ∧ x.val n ≤ hi x.band := by
  have hd := dlt_pos n
  cases x with
  | ord e j =>
    have hj : (j : ℚ) / (2 * (n + 1)) < 1 / 2 := by
      have : (j : ℚ) ≤ n := by exact_mod_cast hx
      rw [div_lt_iff₀ (by positivity)]; linarith
    have hj0 : 0 ≤ (j : ℚ) / (2 * (n + 1)) := by positivity
    fin_cases e <;> simp only [val, band, lo, hi] <;> norm_num <;> constructor <;> nlinarith
  | jn e q =>
    have := mul_dlt_lt2 (n := n) hx
    have : 0 ≤ (q : ℚ) * dlt n := by positivity
    fin_cases e <;> simp only [val, band, lo, hi] <;> norm_num <;> constructor <;> nlinarith
  | jz e => fin_cases e <;> norm_num [val, band, lo, hi]
  | cz => simp [val, band, lo, hi]
  | c1 p =>
    have := mul_dlt_lt (n := n) hx
    have : 0 ≤ (p : ℚ) * dlt n := by positivity
    simp only [val, band, lo, hi]; norm_num; constructor <;> nlinarith
  | c2 p =>
    have := mul_dlt_lt (n := n) hx
    have : 0 ≤ (p : ℚ) * dlt n := by positivity
    simp only [val, band, lo, hi]; norm_num; constructor <;> nlinarith
  | c4 p =>
    have := mul_dlt_lt (n := n) hx
    have : 0 ≤ (p : ℚ) * dlt n := by positivity
    simp only [val, band, lo, hi]; norm_num; constructor <;> nlinarith

theorem val_lt_of_band {n : ℕ} {x y : TCode} (hx : x.Ok n) (hy : y.Ok n) (h : x.band < y.band) :
    x.val n + 1 / 4 ≤ y.val n := by
  have := (val_mem hx).2
  have := (val_mem hy).1
  have := hi_lo h (band_lt y)
  linarith

/-- `|a - b| ≥ d` from an integer difference. -/
theorem gap_nat {i j : ℕ} (h : i ≠ j) {d c : ℚ} (hd : 0 ≤ d) (hc : d ≤ c) :
    d ≤ |c * i - c * j| := by
  have h1 : (1 : ℚ) ≤ |(i : ℚ) - j| := by
    rcases Nat.lt_or_gt_of_ne h with h | h
    · have : (i : ℚ) + 1 ≤ j := by exact_mod_cast h
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    · have : (j : ℚ) + 1 ≤ i := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]; linarith
  rw [← mul_sub, abs_mul, abs_of_nonneg (by linarith : (0 : ℚ) ≤ c)]
  nlinarith

/-- **Distinct codes have values at least `dlt n` apart.** -/
theorem val_gap {n : ℕ} {x y : TCode} (hx : x.Ok n) (hy : y.Ok n) (hxy : x ≠ y) :
    dlt n ≤ |x.val n - y.val n| := by
  have hd := dlt_pos n
  have hd1 := dlt_le n
  rcases lt_trichotomy x.band y.band with h | h | h
  · have := val_lt_of_band hx hy h
    rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
  · rcases x with ⟨e, j⟩ | ⟨e, q⟩ | e | _ | p | p | p <;>
      rcases y with ⟨e', j'⟩ | ⟨e', q'⟩ | e' | _ | p' | p' | p' <;>
      simp only [band] at h <;> (try omega)
    · have he : e = e' := Fin.ext (by omega)
      subst he
      have hj : j ≠ j' := fun h => hxy (by rw [h])
      have e1 : val n (ord e j) - val n (ord e j') =
          (2 * 2 ^ (e : ℕ) / (n + 1)) * j - (2 * 2 ^ (e : ℕ) / (n + 1)) * j' := by
        simp only [val]; field_simp; ring
      rw [e1]
      apply gap_nat hj hd.le
      unfold dlt
      have : (1 : ℚ) ≤ 2 ^ (e : ℕ) := one_le_pow₀ (by norm_num)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    · have he : e = e' := Fin.ext (by omega)
      subst he
      have hq : q ≠ q' := fun h => hxy (by rw [h])
      have e1 : val n (jn e q) - val n (jn e q') =
          (512 * 2 ^ (e : ℕ) * dlt n) * q - (512 * 2 ^ (e : ℕ) * dlt n) * q' := by
        simp only [val]; ring
      rw [e1]
      apply gap_nat hq hd.le
      have : (1 : ℚ) ≤ 2 ^ (e : ℕ) := one_le_pow₀ (by norm_num)
      nlinarith
    · exact absurd (congrArg jz (Fin.ext (by omega))) hxy
    · exact absurd rfl hxy
    · have hp : p ≠ p' := fun h => hxy (by rw [h])
      have e1 : val n (c1 p) - val n (c1 p') = (3 * dlt n / 2) * p - (3 * dlt n / 2) * p' := by
        simp only [val]; ring
      rw [e1]
      exact gap_nat hp hd.le (by linarith)
    · have hp : p ≠ p' := fun h => hxy (by rw [h])
      have e1 : val n (c2 p) - val n (c2 p') = dlt n * p - dlt n * p' := by
        simp only [val]; ring
      rw [e1]
      exact gap_nat hp hd.le le_rfl
    · have hp : p ≠ p' := fun h => hxy (by rw [h])
      have e1 : val n (c4 p) - val n (c4 p') = dlt n * p - dlt n * p' := by
        simp only [val]; ring
      rw [e1]
      exact gap_nat hp hd.le le_rfl
  · have := val_lt_of_band hy hx h
    rw [abs_of_pos (by linarith)]; linarith

theorem lo_ge {b : ℕ} (hb : b < 12) : 1 / 2 ≤ lo b := by
  interval_cases b <;> norm_num [lo]

theorem hi_le {b : ℕ} (hb : b < 12) : hi b ≤ 1024 := by
  interval_cases b <;> norm_num [hi]

/-- The values of codes in range lie in `[1/2, 1024]`. -/
theorem val_bounds {n : ℕ} {x : TCode} (hx : x.Ok n) : 1 / 2 ≤ x.val n ∧ x.val n ≤ 1024 :=
  ⟨(lo_ge (band_lt x)).trans (val_mem hx).1, (val_mem hx).2.trans (hi_le (band_lt x))⟩

end TCode

/-! ## Quotients by close amplitudes -/

/-- `|θ / A - θ' / A'|` is at least `|θ - θ'| / A'` minus the effect of the change of amplitude. -/
theorem quot_gap {θ θ' A A' α₀ α₁ : ℚ} (hα₀ : 0 < α₀) (hA : α₀ ≤ A ∧ A ≤ α₁)
    (hA' : α₀ ≤ A' ∧ A' ≤ α₁) (hθ : 0 ≤ θ ∧ θ ≤ 1024) :
    |θ - θ'| / α₁ - 1024 * (α₁ - α₀) / α₀ ^ 2 ≤ |θ / A - θ' / A'| := by
  have hA0 : 0 < A := by linarith
  have hA'0 : 0 < A' := by linarith
  have e : θ / A - θ' / A' = (θ - θ') / A' + θ * (A' - A) / (A * A') := by
    field_simp; ring
  have h1 : |θ - θ'| / α₁ ≤ |(θ - θ') / A'| := by
    rw [abs_div, abs_of_pos hA'0]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hA'0 hA'.2
  have h2 : |θ * (A' - A) / (A * A')| ≤ 1024 * (α₁ - α₀) / α₀ ^ 2 := by
    rw [abs_div, abs_mul, abs_of_nonneg hθ.1, abs_of_pos (mul_pos hA0 hA'0)]
    have hd : |A' - A| ≤ α₁ - α₀ := by rw [abs_le]; constructor <;> linarith
    rw [div_le_div_iff₀ (mul_pos hA0 hA'0) (by positivity)]
    have : α₀ ^ 2 ≤ A * A' := by nlinarith
    have : θ * |A' - A| ≤ 1024 * (α₁ - α₀) := by
      have := abs_nonneg (A' - A)
      nlinarith
    have : 0 ≤ 1024 * (α₁ - α₀) := by nlinarith [abs_nonneg (A' - A)]
    nlinarith [abs_nonneg (A' - A)]
  rw [e]
  have := abs_sub_abs_le_abs_sub ((θ - θ') / A') (-(θ * (A' - A) / (A * A')))
  rw [sub_neg_eq_add, abs_neg] at this
  linarith

/-- `|θ / A - θ / A'| = θ |A - A'| / (A A')`, at least `θ dα / α₁²`. -/
theorem quot_same {θ A A' α₀ α₁ dα : ℚ} (hα₀ : 0 < α₀) (hA : α₀ ≤ A ∧ A ≤ α₁)
    (hA' : α₀ ≤ A' ∧ A' ≤ α₁) (hθ : 0 ≤ θ) (hdα : 0 ≤ dα) (hd : dα ≤ |A - A'|) :
    θ * dα / α₁ ^ 2 ≤ |θ / A - θ / A'| := by
  have hA0 : 0 < A := by linarith
  have hA'0 : 0 < A' := by linarith
  have e : θ / A - θ / A' = θ * (A' - A) / (A * A') := by field_simp
  rw [e, abs_div, abs_mul, abs_of_nonneg hθ, abs_of_pos (mul_pos hA0 hA'0), abs_sub_comm]
  have hα₁ : 0 < α₁ := by linarith
  rw [div_le_div_iff₀ (by positivity) (mul_pos hA0 hA'0)]
  have h1 : A * A' ≤ α₁ ^ 2 := by nlinarith
  have h2 : 0 ≤ θ * dα := by positivity
  calc θ * dα * (A * A') ≤ θ * dα * α₁ ^ 2 := by nlinarith
    _ ≤ θ * |A - A'| * α₁ ^ 2 := by
        have : θ * dα ≤ θ * |A - A'| := mul_le_mul_of_nonneg_left hd hθ
        nlinarith [sq_nonneg α₁]

namespace GSys

variable (G : GSys)

/-- The hypotheses of the distinct slopes: the codes are in range, a designated junction is
determined by its signal and code, and the amplitudes of the signals are distinct and close. -/
structure LamOK (α₀ α₁ dα : ℚ) : Prop where
  ok : ∀ {r s a x}, G.stepInfo r s = some (a, x) → x.Ok G.n ∧ a < G.nS
  inj : ∀ {r s r' s' a x}, G.stepInfo r s = some (a, x) → G.stepInfo r' s' = some (a, x) →
    r = r' ∧ s = s'
  α0 : 0 < α₀
  α : ∀ a, a < G.nS → α₀ ≤ G.α a ∧ G.α a ≤ α₁
  αi : ∀ a a', a < G.nS → a' < G.nS → a ≠ a' → dα ≤ |G.α a - G.α a'|
  dα0 : 0 ≤ dα
  close : 1024 * (α₁ - α₀) / α₀ ^ 2 ≤ dlt G.n / (2 * α₁)

/-- The separation of the designated slopes. -/
def δ1 (α₁ dα : ℚ) (n : ℕ) : ℚ := min (dlt n / (2 * α₁)) (dα / (2 * α₁ ^ 2))

variable {G} {α₀ α₁ dα : ℚ}

/-- **Distinct designated slopes.** -/
theorem LamOK.des_gap (h : G.LamOK α₀ α₁ dα) {r s r' s' a a' : ℕ} {x x' : TCode}
    (h1 : G.stepInfo r s = some (a, x)) (h2 : G.stepInfo r' s' = some (a', x'))
    (hne : r ≠ r' ∨ s ≠ s') :
    δ1 α₁ dα G.n ≤ |x.val G.n / G.α a - x'.val G.n / G.α a'| := by
  obtain ⟨hx, ha⟩ := h.ok h1
  obtain ⟨hx', ha'⟩ := h.ok h2
  have hA := h.α a ha
  have hA' := h.α a' ha'
  have hα₀ := h.α0
  have hα₁ : 0 < α₁ := by linarith
  have hθ := TCode.val_bounds hx
  have hθ' := TCode.val_bounds hx'
  have hd := TCode.dlt_pos G.n
  have hδa : δ1 α₁ dα G.n ≤ dlt G.n / (2 * α₁) := min_le_left _ _
  have hδb : δ1 α₁ dα G.n ≤ dα / (2 * α₁ ^ 2) := min_le_right _ _
  by_cases hxx : x = x'
  · subst hxx
    by_cases haa : a = a'
    · subst haa
      obtain ⟨rfl, rfl⟩ := h.inj h1 h2
      simp at hne
    · have := quot_same (θ := x.val G.n) hα₀ hA hA' (by linarith) h.dα0 (h.αi a a' ha ha' haa)
      have : dα / (2 * α₁ ^ 2) ≤ x.val G.n * dα / α₁ ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have := h.dα0
        nlinarith [sq_nonneg α₁, mul_nonneg h.dα0 (sq_nonneg α₁)]
      linarith
  · have hg := TCode.val_gap hx hx' hxx
    have := quot_gap (θ' := x'.val G.n) hα₀ hA hA' ⟨by linarith, hθ.2⟩
    have hc := h.close
    have : dlt G.n / α₁ ≤ |x.val G.n - x'.val G.n| / α₁ :=
      div_le_div_of_nonneg_right hg hα₁.le
    have e : dlt G.n / α₁ = 2 * (dlt G.n / (2 * α₁)) := by field_simp
    linarith

theorem play_lam_some (P : LPar) {r s a : ℕ} {x : TCode} (h : G.stepInfo r s = some (a, x)) :
    (G.play P).lam r s = x.val G.n / G.α a := by
  simp [play, stepAt, h]

theorem play_lam_none (P : LPar) {r s : ℕ} (h : G.stepInfo r s = none) :
    (G.play P).lam r s = P.lamU r s := by
  simp [play, stepAt, h]

theorem play_N (P : LPar) : (G.play P).N = P.N := rfl

end GSys

namespace LPar

variable (P : LPar)

theorem idx_lt {r s : ℕ} (hr : r < P.N) (hs : s < P.N) : r * P.N + s < P.N * P.N + P.N + 1 := by
  have : r * P.N ≤ (P.N - 1) * P.N := Nat.mul_le_mul_right _ (by omega)
  have : (P.N - 1) * P.N + P.N = P.N * P.N := by
    cases h : P.N with
    | zero => omega
    | succ k => simp [Nat.succ_mul]
  omega

theorem lamU_ge (r s : ℕ) : 2 ^ 13 ≤ P.lamU r s := by
  unfold lamU
  have : (0 : ℚ) ≤ 2 ^ 13 * ((r * P.N + s : ℕ) : ℚ) / ((P.N * P.N + P.N + 1 : ℕ) : ℚ) := by
    positivity
  linarith

theorem lamU_lt {r s : ℕ} (hr : r < P.N) (hs : s < P.N) : P.lamU r s < 2 ^ 14 := by
  unfold lamU
  have h := P.idx_lt hr hs
  have hpos : (0 : ℚ) < ((P.N * P.N + P.N + 1 : ℕ) : ℚ) := by positivity
  have : ((r * P.N + s : ℕ) : ℚ) < ((P.N * P.N + P.N + 1 : ℕ) : ℚ) := by exact_mod_cast h
  have : 2 ^ 13 * ((r * P.N + s : ℕ) : ℚ) / ((P.N * P.N + P.N + 1 : ℕ) : ℚ) < 2 ^ 13 := by
    rw [div_lt_iff₀ hpos]; nlinarith
  linarith

/-- The separation of the undesignated slopes. -/
def δU : ℚ := 2 ^ 13 / ((P.N * P.N + P.N + 1 : ℕ) : ℚ)

theorem lamU_gap {r s r' s' : ℕ} (hs : s < P.N) (hs' : s' < P.N) (hne : r ≠ r' ∨ s ≠ s') :
    P.δU ≤ |P.lamU r s - P.lamU r' s'| := by
  have hi : r * P.N + s ≠ r' * P.N + s' := by
    intro h
    have h1 := congrArg (· % P.N) h
    have h2 := congrArg (· / P.N) h
    simp only [Nat.mul_add_mod_of_lt hs, Nat.mul_add_mod_of_lt hs'] at h1
    have hN : 0 < P.N := by omega
    simp only [Nat.mul_comm r, Nat.mul_comm r', Nat.mul_add_div hN, Nat.div_eq_of_lt hs,
      Nat.div_eq_of_lt hs', add_zero] at h2
    rcases hne with h | h <;> contradiction
  unfold lamU δU
  rw [add_sub_add_left_eq_sub, ← sub_div, abs_div,
    abs_of_pos (by positivity : (0 : ℚ) < ((P.N * P.N + P.N + 1 : ℕ) : ℚ))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have := TCode.gap_nat hi (d := 2 ^ 13) (c := 2 ^ 13) (by norm_num) le_rfl
  simpa [mul_one] using this

theorem δU_le : P.δU ≤ 2 ^ 12 := by
  unfold δU
  rw [div_le_iff₀ (by positivity)]
  have h6 : 6 ≤ P.N := by unfold N; omega
  have : 2 ≤ P.N * P.N + P.N + 1 := by nlinarith
  have : (2 : ℚ) ≤ ((P.N * P.N + P.N + 1 : ℕ) : ℚ) := by exact_mod_cast this
  nlinarith

end LPar

namespace GSys

variable {G : GSys} {α₀ α₁ dα : ℚ}

theorem LamOK.lam_le (h : G.LamOK α₀ α₁ dα) (hα₀ : 1 / 4 ≤ α₀) {r s a : ℕ} {x : TCode}
    (h1 : G.stepInfo r s = some (a, x)) : x.val G.n / G.α a ≤ 2 ^ 12 := by
  obtain ⟨hx, ha⟩ := h.ok h1
  have hA := h.α a ha
  have := TCode.val_bounds hx
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem LamOK.lam_ge (h : G.LamOK α₀ α₁ dα) (hα₁ : α₁ ≤ 1 / 2) {r s a : ℕ} {x : TCode}
    (h1 : G.stepInfo r s = some (a, x)) : 1 ≤ x.val G.n / G.α a := by
  obtain ⟨hx, ha⟩ := h.ok h1
  have hA := h.α a ha
  have := TCode.val_bounds hx
  have := h.α0
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- **The slopes of the layout are distinct** (`PLay.OK.lamI`). -/
theorem LamOK.lamI (h : G.LamOK α₀ α₁ dα) (hα₀ : 1 / 4 ≤ α₀) (P : LPar) {r s r' s' : ℕ}
    (hJ : (G.play P).Jn r s) (hJ' : (G.play P).Jn r' s') (hne : r ≠ r' ∨ s ≠ s') :
    min (δ1 α₁ dα G.n) P.δU ≤ |(G.play P).lam r s - (G.play P).lam r' s'| := by
  have hs : s < P.N := hJ.2.2.2
  have hs' : s' < P.N := hJ'.2.2.2
  have hU := P.δU_le
  rcases h1 : G.stepInfo r s with _ | ⟨a, x⟩ <;> rcases h2 : G.stepInfo r' s' with _ | ⟨a', x'⟩
  · rw [play_lam_none P h1, play_lam_none P h2]
    exact (min_le_right _ _).trans (P.lamU_gap hs hs' hne)
  · rw [play_lam_none P h1, play_lam_some P h2]
    have := h.lam_le hα₀ h2
    have := P.lamU_ge r s
    rw [abs_of_pos (by linarith)]
    have := min_le_right (δ1 α₁ dα G.n) P.δU
    linarith
  · rw [play_lam_some P h1, play_lam_none P h2]
    have := h.lam_le hα₀ h1
    have := P.lamU_ge r' s'
    rw [abs_sub_comm, abs_of_pos (by linarith)]
    have := min_le_right (δ1 α₁ dα G.n) P.δU
    linarith
  · rw [play_lam_some P h1, play_lam_some P h2]
    exact (min_le_left _ _).trans (h.des_gap h1 h2 hne)

/-- The slopes of the layout lie in `[1, 2^14]`. -/
theorem LamOK.lam_mem (h : G.LamOK α₀ α₁ dα) (hα₀ : 1 / 4 ≤ α₀) (hα₁ : α₁ ≤ 1 / 2) (P : LPar)
    {r s : ℕ} (hJ : (G.play P).Jn r s) :
    1 ≤ (G.play P).lam r s ∧ (G.play P).lam r s ≤ 2 ^ 14 := by
  rcases h1 : G.stepInfo r s with _ | ⟨a, x⟩
  · rw [play_lam_none P h1]
    have := P.lamU_ge r s
    have := P.lamU_lt hJ.2.1 hJ.2.2.2
    constructor <;> linarith
  · rw [play_lam_some P h1]
    have := h.lam_le hα₀ h1
    exact ⟨h.lam_ge hα₁ h1, by linarith⟩

end GSys

end Hull.Per

/-! ## Decoding the designated steps -/

namespace Hull.Per

namespace GSys

theorem testInfo_some {T : GTest} {c r s a : ℕ} {x : TCode} (h : testInfo T c r s = some (a, x)) :
    ∃ l t, T.terms[l]? = some t ∧ t.1 = a ∧ t.2.2 = x ∧ s = c - T.terms.length + l + 1 ∧
      r = stepRow t.1 t.2.1 ∧ c - T.terms.length < s ∧ s ≤ c := by
  unfold testInfo at h
  split_ifs at h with h1
  split at h
  · rename_i t ht
    split_ifs at h with h2
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨_, t, ht, h.1, h.2, by omega, h2, h1.1, h1.2⟩
  · simp at h

theorem cutInfo_some {C : GCut} {p c r s a : ℕ} {x : TCode} (h : cutInfo C p c r s = some (a, x)) :
    (s + 1 = c ∧ r = 3 * C.u + 2 ∧ a = C.u ∧ x = .c2 p) ∨
      (s = c ∧ r = 3 * C.u + 3 ∧ a = C.u ∧ x = .c1 p) ∨
      (s = c + 1 ∧ r = 3 * C.z + 3 ∧ a = C.z ∧ x = .cz) ∨
      (s = c + 2 ∧ r = 3 * C.v + 2 ∧ a = C.v ∧ x = .c4 p) := by
  unfold cutInfo at h
  split_ifs at h with h1 h2 h3 h4 <;> simp only [Option.some.injEq, Prod.mk.injEq] at h <;>
    first
    | exact Or.inl ⟨h1.1, h1.2, h.1.symm, h.2.symm⟩
    | exact Or.inr (Or.inl ⟨h2.1, h2.2, h.1.symm, h.2.symm⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨h3.1, h3.2, h.1.symm, h.2.symm⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨h4.1, h4.2, h.1.symm, h.2.symm⟩))

variable (G : GSys)

theorem stepInfo_some {r s a : ℕ} {x : TCode} (h : G.stepInfo r s = some (a, x)) :
    1 ≤ s ∧ (((s - 1) / 12 < G.cuts.length ∧ ∃ C, G.cuts[(s - 1) / 12]? = some C ∧
        cutInfo C ((s - 1) / 12) (ctr ((s - 1) / 12)) r s = some (a, x)) ∨
      (G.cuts.length ≤ (s - 1) / 12 ∧ ∃ T, G.tests[(s - 1) / 12 - G.cuts.length]? = some T ∧
        testInfo T (ctr ((s - 1) / 12)) r s = some (a, x))) := by
  unfold stepInfo at h
  split_ifs at h with h0 h1
  · split at h
    · rename_i C hC
      exact ⟨by omega, Or.inl ⟨h1, C, hC, h⟩⟩
    · simp at h
  · split at h
    · rename_i T hT
      exact ⟨by omega, Or.inr ⟨by omega, T, hT, h⟩⟩
    · simp at h

theorem testInfo_inj {T : GTest} (hT : (T.terms.map Prod.fst).Nodup) {c r s r' s' a : ℕ}
    {x x' : TCode} (h : testInfo T c r s = some (a, x)) (h' : testInfo T c r' s' = some (a, x')) :
    r = r' ∧ s = s' := by
  obtain ⟨l, t, ht, rfl, -, hs, hr, -⟩ := testInfo_some h
  obtain ⟨l', t', ht', ha', -, hs', hr', -⟩ := testInfo_some h'
  have hl : l < T.terms.length := (List.getElem?_eq_some_iff.mp ht).1
  have hl' : l' < T.terms.length := (List.getElem?_eq_some_iff.mp ht').1
  have e1 : (T.terms.map Prod.fst)[l]'(by simpa using hl) = t.1 := by
    simp [(List.getElem?_eq_some_iff.mp ht).2]
  have e2 : (T.terms.map Prod.fst)[l']'(by simpa using hl') = t'.1 := by
    simp [(List.getElem?_eq_some_iff.mp ht').2]
  have hll : l = l' := (hT.getElem_inj_iff).mp (e1.trans (e2.trans ha').symm)
  subst hll
  rw [ht] at ht'
  cases ht'
  exact ⟨hr.trans hr'.symm, hs.trans hs'.symm⟩

theorem cutInfo_inj {C : GCut} {p c r s r' s' a a' : ℕ} {x : TCode}
    (h : cutInfo C p c r s = some (a, x)) (h' : cutInfo C p c r' s' = some (a', x)) :
    r = r' ∧ s = s' := by
  rcases cutInfo_some h with ⟨h1, h2, -, rfl⟩ | ⟨h1, h2, -, rfl⟩ | ⟨h1, h2, -, rfl⟩ |
      ⟨h1, h2, -, rfl⟩ <;>
    rcases cutInfo_some h' with ⟨h1', h2', -, hx⟩ | ⟨h1', h2', -, hx⟩ | ⟨h1', h2', -, hx⟩ |
      ⟨h1', h2', -, hx⟩ <;>
    first
    | (cases hx; done)
    | exact ⟨h2.trans h2'.symm, by omega⟩

/-- A designated junction is determined by its signal and code as soon as its block is. -/
theorem inj_of_owner (own : ℕ → TCode → ℕ)
    (hown : ∀ {r s a x}, G.stepInfo r s = some (a, x) → (s - 1) / 12 = own a x)
    (hnd : ∀ T ∈ G.tests, (T.terms.map Prod.fst).Nodup) {r s r' s' a : ℕ} {x : TCode}
    (h : G.stepInfo r s = some (a, x)) (h' : G.stepInfo r' s' = some (a, x)) :
    r = r' ∧ s = s' := by
  have hj := (hown h).trans (hown h').symm
  obtain ⟨hs1, hc | ht⟩ := G.stepInfo_some h <;> obtain ⟨hs1', hc' | ht'⟩ := G.stepInfo_some h'
  · obtain ⟨-, C, hC, hi⟩ := hc
    obtain ⟨-, C', hC', hi'⟩ := hc'
    rw [hj] at hC hi
    rw [hC] at hC'
    cases hC'
    exact cutInfo_inj hi hi'
  · omega
  · omega
  · obtain ⟨-, T, hT, hi⟩ := ht
    obtain ⟨-, T', hT', hi'⟩ := ht'
    rw [hj] at hT hi
    rw [hT] at hT'
    cases hT'
    exact testInfo_inj (hnd T (List.mem_of_getElem? hT)) hi hi'

end GSys

end Hull.Per
