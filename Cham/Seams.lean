import Cham.GridRigid

/-!
# The subset property of staggered seams

The manuscript chooses the independent parameters of the staggered grid as distinct negative
powers `N^{-1}, …, N^{-q}` of a large integer `N`. Then a set of cells whose widths add up to the
width of the grid is exactly one row, and likewise for heights and columns.

One family of seams has `n` lines with `m` cells each. Seam `j` of line `r` sits at
`j + ∑_{r' ≤ r} a r' j · N^{-rk r' j}` for `0 < j < m`, and at `0`, `m` for `j = 0, m`. For widths,
`a 0 j = 1` is the offset of the seam on the first row and `a (r' + 1) j = -1` the stagger between
rows `r'` and `r' + 1`. For heights the staggers carry the slopes `-λ`.
-/

namespace Hull.Cham

open Finset

/-- Balanced digits in base `N` are unique. -/
theorem digits_eq_zero {N : ℤ} (hN : 0 < N) :
    ∀ (Q : ℕ) (d : ℕ → ℤ), (∀ k, 2 * |d k| < N) →
      ∑ k ∈ range (Q + 1), d k * N ^ (Q - k) = 0 → ∀ k ≤ Q, d k = 0 := by
  intro Q
  induction Q with
  | zero =>
    intro d _ h k hk
    have : k = 0 := by omega
    subst this
    simpa using h
  | succ Q ih =>
    intro d hd h k hk
    rw [sum_range_succ, Nat.sub_self, pow_zero, mul_one] at h
    have hsplit : ∑ k ∈ range (Q + 1), d k * N ^ (Q + 1 - k) =
        N * ∑ k ∈ range (Q + 1), d k * N ^ (Q - k) := by
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      have : Q + 1 - k = (Q - k) + 1 := by have := mem_range.1 hk; omega
      rw [this, pow_succ]
      ring
    rw [hsplit] at h
    have hdiv : N ∣ d (Q + 1) := ⟨-(∑ k ∈ range (Q + 1), d k * N ^ (Q - k)), by linarith⟩
    have hz : d (Q + 1) = 0 :=
      Int.eq_zero_of_abs_lt_dvd hdiv (by linarith [hd (Q + 1), abs_nonneg (d (Q + 1))])
    rw [hz, add_zero] at h
    have h' : ∑ k ∈ range (Q + 1), d k * N ^ (Q - k) = 0 := by
      rcases mul_eq_zero.1 h with h | h
      · omega
      · exact h
    rcases Nat.lt_or_ge k (Q + 1) with hk' | hk'
    · exact ih d hd h' k (by omega)
    · rw [show k = Q + 1 by omega]
      exact hz

/-- Distinct negative powers of a large base are independent over small integers. -/
theorem powers_indep {ι : Type*} [DecidableEq ι] (P : Finset ι) (rk : ι → ℕ)
    (hrk : Set.InjOn rk P) (hrk1 : ∀ i ∈ P, 1 ≤ rk i) {N : ℕ} (a0 : ℤ) (a : ι → ℤ)
    (h0 : 2 * |a0| < N) (ha : ∀ i ∈ P, 2 * |a i| < N)
    (h : (a0 : ℝ) + ∑ i ∈ P, (a i : ℝ) * (1 / (N : ℝ)) ^ rk i = 0) :
    a0 = 0 ∧ ∀ i ∈ P, a i = 0 := by
  have hN : (0 : ℤ) < N := by linarith [abs_nonneg a0]
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set Q := P.sup rk
  have hle : ∀ i ∈ P, rk i ≤ Q := fun i hi => le_sup (f := rk) hi
  -- clear the denominators
  have hz : a0 * (N : ℤ) ^ Q + ∑ i ∈ P, a i * (N : ℤ) ^ (Q - rk i) = 0 := by
    have e : ((a0 * (N : ℤ) ^ Q + ∑ i ∈ P, a i * (N : ℤ) ^ (Q - rk i) : ℤ) : ℝ) =
        ((a0 : ℝ) + ∑ i ∈ P, (a i : ℝ) * (1 / (N : ℝ)) ^ rk i) * (N : ℝ) ^ Q := by
      push_cast
      rw [add_mul, sum_mul]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      rw [mul_assoc, pow_sub₀ _ hNr.ne' (hle i hi), one_div, inv_pow]
      ring
    rw [h, zero_mul] at e
    exact_mod_cast e
  -- digits indexed by the exponent
  set d : ℕ → ℤ := fun k => (if k = 0 then a0 else 0) + ∑ i ∈ P.filter (fun i => rk i = k), a i
  have hfib : ∀ i ∈ P, P.filter (fun j => rk j = rk i) = {i} := by
    intro i hi
    ext j
    simp only [mem_filter, mem_singleton]
    exact ⟨fun ⟨hj, e⟩ => hrk hj hi e, fun e => by subst e; exact ⟨hi, rfl⟩⟩
  have hd0 : d 0 = a0 := by
    simp only [d, ↓reduceIte, add_eq_left]
    refine sum_eq_zero fun i hi => ?_
    have := hrk1 i (mem_filter.1 hi).1
    have := (mem_filter.1 hi).2
    omega
  have hdi : ∀ i ∈ P, d (rk i) = a i := by
    intro i hi
    simp only [d, if_neg (show rk i ≠ 0 by have := hrk1 i hi; omega), zero_add]
    rw [hfib i hi, sum_singleton]
  have hdk : ∀ k, 2 * |d k| < N := by
    intro k
    by_cases hk : k = 0
    · rw [hk, hd0]; exact h0
    · by_cases he : ∃ i ∈ P, rk i = k
      · obtain ⟨i, hi, rfl⟩ := he
        rw [hdi i hi]
        exact ha i hi
      · push Not at he
        have : d k = 0 := by
          simp only [d, if_neg hk, zero_add]
          exact sum_eq_zero fun i hi => absurd (mem_filter.1 hi).2 (he i (mem_filter.1 hi).1)
        rw [this, abs_zero, mul_zero]
        exact hN
  have hsum : ∑ k ∈ range (Q + 1), d k * (N : ℤ) ^ (Q - k) = 0 := by
    rw [← hz]
    simp only [d, add_mul, sum_add_distrib]
    congr 1
    · rw [sum_eq_single 0]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; simp at h
    · simp only [sum_mul]
      rw [← sum_fiberwise_of_maps_to (s := P) (t := range (Q + 1)) (g := rk)
        (fun i hi => mem_range.2 (Nat.lt_succ_of_le (hle i hi)))]
      refine sum_congr rfl fun k _ => sum_congr rfl fun i hi => ?_
      rw [(mem_filter.1 hi).2]
  have hall := digits_eq_zero hN Q d hdk hsum
  refine ⟨?_, fun i hi => ?_⟩
  · rw [← hd0]; exact hall 0 (Nat.zero_le _)
  · rw [← hdi i hi]; exact hall _ (hle i hi)

/-- The parameters of one family: lines `r < n`, internal seams `0 < j < m`. -/
def Par (n m : ℕ) : Finset (ℕ × ℕ) := range n ×ˢ (range m).filter (fun j => 0 < j)

theorem mem_par {n m : ℕ} {q : ℕ × ℕ} : q ∈ Par n m ↔ q.1 < n ∧ 0 < q.2 ∧ q.2 < m := by
  simp [Par, and_comm]

/-- The coefficient of the parameter `q` in the total width of the cells `S`. -/
def coef (S : Finset (ℕ × ℕ)) (q : ℕ × ℕ) : ℤ :=
  ∑ p ∈ S, ((if q.2 = p.2 + 1 ∧ q.1 ≤ p.1 then 1 else 0) - (if q.2 = p.2 ∧ q.1 ≤ p.1 then 1 else 0))

theorem abs_coef_le (S : Finset (ℕ × ℕ)) (q : ℕ × ℕ) : |coef S q| ≤ S.card := by
  unfold coef
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [card_eq_sum_ones, Nat.cast_sum]
  refine sum_le_sum fun p _ => ?_
  split_ifs <;> simp

/-- The coefficient as a sum along the seam. -/
theorem coef_eq {n m : ℕ} (S : Finset (ℕ × ℕ)) (hS : ∀ p ∈ S, p.1 < n ∧ p.2 < m) {r' j : ℕ}
    (hj : 0 < j) (hjm : j < m) :
    coef S (r', j) = ∑ r ∈ range n, if r' ≤ r then
      ((if (r, j - 1) ∈ S then 1 else 0) - (if (r, j) ∈ S then 1 else 0)) else 0 := by
  classical
  have hsub : S ⊆ range n ×ˢ range m := fun p hp => by
    simp only [mem_product, mem_range]; exact hS p hp
  set F : ℕ × ℕ → ℤ := fun p =>
    (if j = p.2 + 1 ∧ r' ≤ p.1 then 1 else 0) - (if j = p.2 ∧ r' ≤ p.1 then 1 else 0)
  have e0 : coef S (r', j) = ∑ p ∈ S, F p := rfl
  have e1 : ∑ p ∈ S, F p = ∑ p ∈ range n ×ˢ range m, (if p ∈ S then F p else 0) := by
    rw [← sum_subset hsub (fun p _ hp => by simp [hp])]
    exact sum_congr rfl fun p hp => by rw [if_pos hp]
  rw [e0, e1, sum_product]
  refine sum_congr rfl fun r _ => ?_
  have hj1 : j - 1 + 1 = j := Nat.sub_add_cancel hj
  have hj2 : j - 1 ≠ j := by omega
  by_cases hr : r' ≤ r
  · rw [if_pos hr]
    have e : ∀ i, (if (r, i) ∈ S then F (r, i) else 0) =
        (if j - 1 = i then (if (r, j - 1) ∈ S then 1 else 0) else 0) -
        (if j = i then (if (r, j) ∈ S then 1 else 0) else 0) := by
      intro i
      by_cases h1 : j - 1 = i
      · subst h1
        have hj3 : j ≠ j - 1 := Ne.symm hj2
        by_cases hm : (r, j - 1) ∈ S <;> simp [F, hm, hr, hj1, hj3]
      · by_cases h2 : j = i
        · subst h2
          by_cases hm : (r, j) ∈ S <;> simp [F, hm, hr, hj2]
        · have h3 : ¬ j = i + 1 := by omega
          by_cases hm : (r, i) ∈ S <;> simp [F, hm, h1, h2, h3]
    simp only [e, sum_sub_distrib, sum_ite_eq, mem_range]
    rw [if_pos (by omega), if_pos hjm]
  · rw [if_neg hr]
    refine sum_eq_zero fun i _ => ?_
    by_cases hm : (r, i) ∈ S <;> simp [F, hm, hr]

/-- **Subset property of one family of staggered seams.** -/
theorem seam_subset (n m : ℕ) (hm : 1 ≤ m) (a : ℕ → ℕ → ℝ) (rk : ℕ → ℕ → ℕ) (N Dn M : ℕ)
    (hDn : 0 < Dn)
    (ha : ∀ q ∈ Par n m, a q.1 q.2 ≠ 0 ∧ ∃ z : ℤ, (Dn : ℝ) * a q.1 q.2 = z ∧ |z| ≤ M)
    (hrk : Set.InjOn (fun q : ℕ × ℕ => rk q.1 q.2) (Par n m))
    (hrk1 : ∀ q ∈ Par n m, 1 ≤ rk q.1 q.2)
    (hN : 2 * (Dn * (n * m + m) + M * (n * m)) < N)
    (v : ℕ → ℕ → ℝ)
    (hv : ∀ r j, v r j = j + ∑ q ∈ Par n m,
      (if q.2 = j ∧ q.1 ≤ r then a q.1 q.2 * (1 / (N : ℝ)) ^ rk q.1 q.2 else 0))
    (S : Finset (ℕ × ℕ)) (hS : ∀ p ∈ S, p.1 < n ∧ p.2 < m)
    (hsum : ∑ p ∈ S, (v p.1 (p.2 + 1) - v p.1 p.2) = m) :
    ∃ r₀, ∀ p, p ∈ S ↔ p.1 = r₀ ∧ p.2 < m := by
  classical
  set y : ℕ × ℕ → ℝ := fun q => (1 / (N : ℝ)) ^ rk q.1 q.2
  -- the total width as an affine form in the parameters
  have hexp : ∑ p ∈ S, (v p.1 (p.2 + 1) - v p.1 p.2) =
      S.card + ∑ q ∈ Par n m, (coef S q : ℝ) * a q.1 q.2 * y q := by
    simp only [hv]
    have e : ∀ p : ℕ × ℕ, ((p.2 + 1 : ℕ) : ℝ) + ∑ q ∈ Par n m,
        (if q.2 = p.2 + 1 ∧ q.1 ≤ p.1 then a q.1 q.2 * y q else 0) -
        ((p.2 : ℝ) + ∑ q ∈ Par n m, (if q.2 = p.2 ∧ q.1 ≤ p.1 then a q.1 q.2 * y q else 0)) =
        1 + ∑ q ∈ Par n m, (((if q.2 = p.2 + 1 ∧ q.1 ≤ p.1 then 1 else 0) -
          (if q.2 = p.2 ∧ q.1 ≤ p.1 then 1 else 0) : ℤ) : ℝ) * a q.1 q.2 * y q := by
      intro p
      push_cast
      rw [add_sub_add_comm, ← sum_sub_distrib]
      congr 1
      · ring
      · refine sum_congr rfl fun q _ => ?_
        split_ifs <;> ring
    simp only [y] at e ⊢
    rw [sum_congr rfl fun p _ => e p, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one,
      sum_comm]
    congr 1
    refine sum_congr rfl fun q _ => ?_
    rw [← sum_mul, ← sum_mul]
    unfold coef
    push_cast
    rfl
  rw [hexp] at hsum
  -- integer coefficients
  choose! hne z hz hzM using ha
  have hint : ((Dn * ((S.card : ℤ) - m) : ℤ) : ℝ) + ∑ q ∈ Par n m, ((coef S q * z q : ℤ) : ℝ) * y q
      = 0 := by
    have h2 : (Dn : ℝ) * ((S.card : ℝ) + ∑ q ∈ Par n m, (coef S q : ℝ) * a q.1 q.2 * y q - m)
        = 0 := by rw [hsum, sub_self, mul_zero]
    rw [← h2]
    push_cast
    have : ∀ q ∈ Par n m, (coef S q : ℝ) * (z q : ℝ) * y q =
        (Dn : ℝ) * ((coef S q : ℝ) * a q.1 q.2 * y q) := fun q hq => by rw [← hz q hq]; ring
    rw [sum_congr rfl this, ← mul_sum]
    ring
  have hcard : (S.card : ℤ) ≤ n * m := by
    have : S ⊆ range n ×ˢ range m := fun p hp => by
      simp only [mem_product, mem_range]; exact hS p hp
    have := card_le_card this
    rw [card_product, card_range, card_range] at this
    exact_mod_cast this
  have hb0 : 2 * |(Dn * ((S.card : ℤ) - m) : ℤ)| < N := by
    rw [abs_mul, abs_of_pos (by exact_mod_cast hDn : (0 : ℤ) < Dn)]
    have : |(S.card : ℤ) - m| ≤ n * m + m := by
      rw [abs_le]; constructor <;> linarith [(S.card : ℤ).le_refl,
        show (0 : ℤ) ≤ S.card from Nat.cast_nonneg _, show (0 : ℤ) ≤ n * m by positivity]
    have hN' : (2 * (Dn * (n * m + m) + M * (n * m)) : ℤ) < N := by exact_mod_cast hN
    nlinarith [show (0 : ℤ) ≤ M * (n * m) by positivity, show (0 : ℤ) < Dn by exact_mod_cast hDn]
  have hbq : ∀ q ∈ Par n m, 2 * |coef S q * z q| < N := by
    intro q hq
    rw [abs_mul]
    have h1 := abs_coef_le S q
    have h2 := hzM q hq
    have hN' : (2 * (Dn * (n * m + m) + M * (n * m)) : ℤ) < N := by exact_mod_cast hN
    have : |coef S q| * |z q| ≤ (n * m) * M :=
      mul_le_mul (h1.trans hcard) h2 (abs_nonneg _) (by positivity)
    nlinarith [show (0 : ℤ) ≤ Dn * (n * m + m) by positivity]
  obtain ⟨hc0, hcq⟩ := powers_indep (Par n m) (fun q => rk q.1 q.2) hrk hrk1 _ _ hb0 hbq hint
  have hSm : S.card = m := by
    have : (S.card : ℤ) - m = 0 := by
      rcases mul_eq_zero.1 hc0 with h | h
      · exact absurd h (by exact_mod_cast hDn.ne')
      · exact h
    omega
  have hK : ∀ q ∈ Par n m, coef S q = 0 := by
    intro q hq
    rcases mul_eq_zero.1 (hcq q hq) with h | h
    · exact h
    · exfalso
      apply hne q hq
      have := hz q hq
      rw [h, Int.cast_zero] at this
      exact (mul_eq_zero.1 this).resolve_left (by exact_mod_cast hDn.ne')
  -- membership is constant along each row
  have hstep : ∀ r j, r < n → 0 < j → j < m → ((r, j - 1) ∈ S ↔ (r, j) ∈ S) := by
    intro r j hr hj hjm
    set g : ℕ → ℤ := fun r => (if (r, j - 1) ∈ S then 1 else 0) - (if (r, j) ∈ S then 1 else 0)
    have hsuf : ∀ r', coef S (r', j) = ∑ r ∈ range n, if r' ≤ r then g r else 0 :=
      fun r' => coef_eq S hS hj hjm
    have hz' : ∀ r' < n, ∑ r ∈ range n, (if r' ≤ r then g r else 0) = 0 := fun r' hr' => by
      rw [← hsuf]; exact hK _ (mem_par.2 ⟨hr', hj, hjm⟩)
    have hgr : g r = (∑ r'' ∈ range n, if r ≤ r'' then g r'' else 0) -
        ∑ r'' ∈ range n, if r + 1 ≤ r'' then g r'' else 0 := by
      rw [← sum_sub_distrib, sum_eq_single r]
      · simp
      · intro b _ hb
        by_cases h1 : r ≤ b
        · have : r + 1 ≤ b := by omega
          simp [h1, this]
        · have : ¬ r + 1 ≤ b := by omega
          simp [h1, this]
      · intro h; exact absurd (mem_range.2 hr) h
    have h2 : (∑ r'' ∈ range n, if r + 1 ≤ r'' then g r'' else 0) = 0 := by
      by_cases hr1 : r + 1 < n
      · exact hz' _ hr1
      · exact sum_eq_zero fun b hb => by
          have := mem_range.1 hb
          simp [show ¬ r + 1 ≤ b by omega]
    rw [hz' r hr, h2, sub_zero] at hgr
    simp only [g] at hgr
    constructor <;> intro h <;> by_contra h' <;> simp [h, h'] at hgr
  have hrow : ∀ r j, r < n → j < m → ((r, j) ∈ S ↔ (r, 0) ∈ S) := by
    intro r j hr hj
    induction j with
    | zero => rfl
    | succ j ih => rw [← ih (by omega), ← hstep r (j + 1) hr (by omega) hj]; rfl
  -- exactly one row
  set R := (range n).filter (fun r => (r, 0) ∈ S)
  have hSR : S = R ×ˢ range m := by
    ext p
    simp only [R, mem_product, mem_filter, mem_range]
    constructor
    · intro hp
      obtain ⟨h1, h2⟩ := hS p hp
      exact ⟨⟨h1, (hrow p.1 p.2 h1 h2).1 hp⟩, h2⟩
    · rintro ⟨⟨h1, h0⟩, h2⟩
      exact (hrow p.1 p.2 h1 h2).2 h0
  rw [hSR, card_product, card_range] at hSm
  have hR : R.card = 1 := by
    have : R.card * m = 1 * m := by rw [hSm, one_mul]
    exact Nat.eq_of_mul_eq_mul_right (by omega) this
  obtain ⟨r₀, hr₀⟩ := card_eq_one.1 hR
  refine ⟨r₀, fun p => ?_⟩
  rw [hSR, hr₀, mem_product, mem_singleton, mem_range]

end Hull.Cham

#print axioms Hull.Cham.seam_subset
