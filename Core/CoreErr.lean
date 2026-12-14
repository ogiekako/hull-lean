import Core.TemplateCore
import Hoffman

/-!
# The dichotomy for the linear tests of the perimeter core (`lem:coreerr`)

For a normal-form instance and a pair of bit vectors `p = (B, C)`, the tests of the core with
real bits, the box tests and the tests `(eq:bit)` form a linear system with integer
coefficients. Write `R = viol I p` for its largest positive residual. We prove:

* either no point has `R = 0`, and then every point has `R ≥ 1 / M`;
* or some point has `R = 0`, and then every point `w` is within `M · R(w)` (sup norm) of a point
  with `R = 0`.

The constant is `M = 5 · factor (T + 4m) (2m + 1) (T + 4m + 17)` with `T` tests and `m = size I`,
where `factor` is the constant of the homogeneous Hoffman bound `Hull.Hoffman.homogeneous`
(`log M = O(s² log s)` for `s = T + 4m`; the paper states the sharper `M = (100s)^{2s}`).

Proof. Homogenize: a point `w` becomes `(w, 1)`, a test `a·w + c ≤ 0` becomes `a·w + c t ≤ 0`.
The homogeneous bound moves `(w, 1)` by at most `F R(w)` to a solution `y` of the homogeneous
system. If `F R(w) ≤ 1/2` the last coordinate of `y` is at least `1/2`, and dividing by it gives a
solution within `5 F R(w)`, using `‖w‖ ≤ 1 + R(w)`. If `F R(w) > 1/2`, then `R(w) > 1/(5F)`, and
any solution (if there is one) has norm at most `1` and lies within `2 + R(w) ≤ 5 F R(w)`.

Finally `perim_exact'` is `perim_exact` with this dichotomy discharged.
-/

namespace Hull.Core.Perim

open Matrix Hull.Hoffman

/-! ## Coefficients of a list of terms -/

/-- The coefficient of the variable `i` in a list of terms. -/
def coef (l : List (ℕ × ℤ)) (i : ℕ) : ℤ := (l.map fun t => if t.1 = i then t.2 else 0).sum

lemma sum_coef {m : ℕ} (l : List (ℕ × ℤ)) (x : Fin m → ℝ) :
    ALS.sumTerms l (ext x) = ∑ i : Fin m, (coef l i : ℝ) * x i := by
  induction l with
  | nil => simp [ALS.sumTerms, coef]
  | cons t l ih =>
    have h1 : ALS.sumTerms (t :: l) (ext x) = t.2 * ext x t.1 + ALS.sumTerms l (ext x) := by
      simp [ALS.sumTerms]
    have h2 : ∀ i : Fin m, (coef (t :: l) i : ℝ) =
        (if t.1 = (i : ℕ) then (t.2 : ℝ) else 0) + coef l i := by
      intro i
      simp only [coef, List.map_cons, List.sum_cons, Int.cast_add]
      split_ifs <;> simp
    rw [h1, ih]
    simp_rw [h2, add_mul, Finset.sum_add_distrib]
    congr 1
    unfold ext
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨t.1, h⟩]
      · simp
      · intro b _ hb
        rw [if_neg]
        · simp
        · intro e; exact hb (Fin.ext e.symm)
      · simp
    · rw [Finset.sum_eq_zero]
      · simp
      · intro i _
        rw [if_neg]
        · simp
        · intro e; exact h (e ▸ i.2)

lemma abs_coef_le (l : List (ℕ × ℤ)) (i : ℕ) : |coef l i| ≤ (l.map fun t => |t.2|).sum := by
  induction l with
  | nil => simp [coef]
  | cons t l ih =>
    simp only [coef, List.map_cons, List.sum_cons] at ih ⊢
    refine le_trans (abs_add_le _ _) (add_le_add ?_ ih)
    split_ifs <;> simp

lemma abs_coef_le_16 {l : List (ℕ × ℤ)} (hl : l.length ≤ 4) (hc : ∀ t ∈ l, coeffOK t.2)
    (i : ℕ) : |coef l i| ≤ 16 := by
  refine le_trans (abs_coef_le l i) ?_
  have h4 : ∀ a ∈ l.map (fun t => |t.2|), a ≤ 4 := by
    intro a ha
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
    rcases hc t ht with h | h | h | h | h | h <;> rw [h] <;> norm_num
  have := List.sum_le_card_nsmul _ 4 h4
  simp only [List.length_map, nsmul_eq_mul] at this
  have : ((l.length : ℤ)) * 4 ≤ 16 := by
    have : (l.length : ℤ) ≤ 4 := by exact_mod_cast hl
    linarith
  linarith

/-! ## The homogenized system -/

/-- Rows: the tests, the box tests `x i - 1`, `-x i - 1`, and the bit tests
`B j - b j`, `C j + b j - 1`. -/
abbrev Row (T m : ℕ) := Fin T ⊕ (Fin m ⊕ Fin m) ⊕ (Fin m ⊕ Fin m)

/-- Columns: the real variables, the real bits, and the homogenizing coordinate `none`. -/
abbrev Col (m : ℕ) := Option (Fin m ⊕ Fin m)

/-- The integer value of a bit. -/
def bz (c : Bool) : ℤ := if c then 1 else 0

lemma bz_cast (c : Bool) : ((bz c : ℤ) : ℝ) = bv c := by
  unfold bz bv; split_ifs <;> simp

/-- The point `(w, 1)`. -/
def lift {m : ℕ} (w : Pt m) : Col m → ℝ
  | none => 1
  | some (Sum.inl i) => w.1 i
  | some (Sum.inr j) => w.2 j

/-- The matrix of the homogenized system. -/
def mat (I : Instance) (p : Bits (size I)) : Matrix (Row I.2.1.length (size I)) (Col (size I)) ℤ
  | Sum.inl k, none => (I.2.1.get k).2.2
  | Sum.inl k, some (Sum.inl i) => coef (I.2.1.get k).1 i
  | Sum.inl k, some (Sum.inr j) => coef (I.2.1.get k).2.1 j
  | Sum.inr (Sum.inl (Sum.inl _)), none => -1
  | Sum.inr (Sum.inl (Sum.inl i)), some (Sum.inl i') => if i' = i then 1 else 0
  | Sum.inr (Sum.inl (Sum.inl _)), some (Sum.inr _) => 0
  | Sum.inr (Sum.inl (Sum.inr _)), none => -1
  | Sum.inr (Sum.inl (Sum.inr i)), some (Sum.inl i') => if i' = i then -1 else 0
  | Sum.inr (Sum.inl (Sum.inr _)), some (Sum.inr _) => 0
  | Sum.inr (Sum.inr (Sum.inl j)), none => bz (p.1.1 j)
  | Sum.inr (Sum.inr (Sum.inl _)), some (Sum.inl _) => 0
  | Sum.inr (Sum.inr (Sum.inl j)), some (Sum.inr j') => if j' = j then -1 else 0
  | Sum.inr (Sum.inr (Sum.inr j)), none => bz (p.1.2 j) - 1
  | Sum.inr (Sum.inr (Sum.inr _)), some (Sum.inl _) => 0
  | Sum.inr (Sum.inr (Sum.inr j)), some (Sum.inr j') => if j' = j then 1 else 0

/-- The residual of a row at a point. -/
noncomputable def res (I : Instance) (p : Bits (size I)) (w : Pt (size I)) :
    Row I.2.1.length (size I) → ℝ
  | Sum.inl k => evalR (I.2.1.get k) (ext w.1) (ext w.2)
  | Sum.inr (Sum.inl (Sum.inl i)) => w.1 i - 1
  | Sum.inr (Sum.inl (Sum.inr i)) => -w.1 i - 1
  | Sum.inr (Sum.inr (Sum.inl j)) => bv (p.1.1 j) - w.2 j
  | Sum.inr (Sum.inr (Sum.inr j)) => bv (p.1.2 j) + w.2 j - 1

lemma dot_lift {m : ℕ} (v : Col m → ℝ) (w : Pt m) :
    v ⬝ᵥ lift w = v none + ∑ i, v (some (Sum.inl i)) * w.1 i +
      ∑ j, v (some (Sum.inr j)) * w.2 j := by
  simp [dotProduct, Fintype.sum_option, Fintype.sum_sum_type, lift]
  ring

lemma row_eval (I : Instance) (p : Bits (size I)) (w : Pt (size I)) (r) :
    real (mat I p) r ⬝ᵥ lift w = res I p w r := by
  rw [dot_lift]
  rcases r with k | (i | i) | (j | j)
  · simp only [real, Matrix.map_apply, Int.coe_castRingHom, mat, res, evalR, sum_coef]
    ring
  · simp [real, mat, res]
    ring
  · simp [real, mat, res]
    ring
  · simp [real, mat, res, bz_cast]
    ring
  · simp [real, mat, res, bz_cast]
    ring

/-! ## Residuals and the violation -/

lemma lmax_le {l : List ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ a ∈ l, a ≤ c) : lmax l ≤ c := by
  induction l with
  | nil => exact hc
  | cons a t ih =>
    rw [lmax_cons]
    exact max_le (h a (List.mem_cons_self ..)) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

lemma res_le_viol (I : Instance) (p : Bits (size I)) (w : Pt (size I)) (r) :
    res I p w r ≤ viol I p w := by
  unfold viol
  rcases r with k | (i | i) | (j | j)
  · exact le_trans (le_lmax (List.mem_map.mpr ⟨_, List.get_mem _ _, rfl⟩)) (le_max_left _ _)
  · have := le_lmax (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩ :
      (fun i => |w.1 i| - 1) i ∈ (List.finRange (size I)).map fun i => |w.1 i| - 1)
    have := le_abs_self (w.1 i)
    refine le_trans ?_ (le_trans (le_max_left _ _) (le_max_right _ _))
    simp only [res]; linarith
  · have := le_lmax (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩ :
      (fun i => |w.1 i| - 1) i ∈ (List.finRange (size I)).map fun i => |w.1 i| - 1)
    have := neg_le_abs (w.1 i)
    refine le_trans ?_ (le_trans (le_max_left _ _) (le_max_right _ _))
    simp only [res]; linarith
  · have := le_lmax (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩ :
      (fun j => max (bv (p.1.1 j) - w.2 j) (bv (p.1.2 j) + w.2 j - 1)) j ∈
        (List.finRange (size I)).map fun j =>
          max (bv (p.1.1 j) - w.2 j) (bv (p.1.2 j) + w.2 j - 1))
    refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_right _ _))
    exact le_trans (le_max_left _ _) this
  · have := le_lmax (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩ :
      (fun j => max (bv (p.1.1 j) - w.2 j) (bv (p.1.2 j) + w.2 j - 1)) j ∈
        (List.finRange (size I)).map fun j =>
          max (bv (p.1.1 j) - w.2 j) (bv (p.1.2 j) + w.2 j - 1))
    refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_right _ _))
    exact le_trans (le_max_right _ _) this

lemma viol_eq_zero (I : Instance) (p : Bits (size I)) (w : Pt (size I))
    (h : ∀ r, res I p w r ≤ 0) : viol I p w = 0 := by
  refine le_antisymm ?_ (viol_nonneg I p w)
  unfold viol
  refine max_le (lmax_le le_rfl ?_) (max_le (lmax_le le_rfl ?_) (lmax_le le_rfl ?_))
  · intro a ha
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ha
    obtain ⟨k, rfl⟩ := List.get_of_mem hf
    exact h (Sum.inl k)
  · intro a ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    have h1 := h (Sum.inr (Sum.inl (Sum.inl i)))
    have h2 := h (Sum.inr (Sum.inl (Sum.inr i)))
    simp only [res] at h1 h2
    rcases abs_cases (w.1 i) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith
  · intro a ha
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
    exact max_le (h (Sum.inr (Sum.inr (Sum.inl j)))) (h (Sum.inr (Sum.inr (Sum.inr j))))

/-! ## The bounds of the matrix -/

/-- The bound on rows, columns and entries. -/
def bnd (I : Instance) : ℕ := I.2.1.length + 4 * size I + 17

lemma card_row (T m : ℕ) : Fintype.card (Row T m) = T + 4 * m := by
  simp [Fintype.card_sum]; ring

lemma card_col (m : ℕ) : Fintype.card (Col m) = 2 * m + 1 := by
  simp [Fintype.card_option, Fintype.card_sum]; ring

lemma mat_bounds {N₀ : ℕ → ℕ} {I : Instance} (hNF : NF N₀ I) (p : Bits (size I)) :
    Bounds (mat I p) (bnd I) where
  one := by unfold bnd; omega
  rows := by rw [card_row]; unfold bnd; omega
  cols := by rw [card_col]; unfold bnd; omega
  entry := by
    intro r c
    have h16 : ((16 : ℤ) : ℝ) ≤ (bnd I : ℝ) := by
      have : (16 : ℕ) ≤ bnd I := by unfold bnd; omega
      exact_mod_cast this
    suffices h : |mat I p r c| ≤ 16 by
      simp only [real, Matrix.map_apply, Int.coe_castRingHom]
      rw [← Int.cast_abs]
      exact le_trans (by exact_mod_cast h) h16
    rcases r with k | (i | i) | (j | j)
    · have hf := hNF.2.1 _ (List.get_mem I.2.1 k)
      obtain ⟨hlen, _, _, hc1, hc2, hc⟩ := hf
      rcases c with _ | (i | j)
      · simp only [mat]; linarith [hc]
      · exact abs_coef_le_16 (by omega) hc1 i
      · exact abs_coef_le_16 (by omega) hc2 j
    all_goals rcases c with _ | (i' | j')
    all_goals simp only [mat, bz]
    all_goals (try split_ifs) <;> norm_num

/-! ## The dichotomy -/

/-- The constant of the homogeneous Hoffman bound for the system of an instance. -/
def hconst (I : Instance) : ℕ :=
  factor (I.2.1.length + 4 * size I) (2 * size I + 1) (bnd I)

lemma one_le_hconst (I : Instance) : 1 ≤ hconst I := by
  unfold hconst factor growth
  exact Nat.one_le_pow _ _ (by omega)

/-- The constant `M` of `lem:coreerr`. -/
def Mcore (I : Instance) : ℝ := 5 * (hconst I : ℝ)

/-- A point with small violation is close to a solution. -/
theorem repair_point {N₀ : ℕ → ℕ} {I : Instance} (hNF : NF N₀ I) (p : Bits (size I))
    (w : Pt (size I)) (hsmall : (hconst I : ℝ) * viol I p w ≤ 1 / 2) :
    ∃ w', viol I p w' = 0 ∧ ‖w - w'‖ ≤ Mcore I * viol I p w := by
  set ε := viol I p w with hε
  set F : ℝ := (hconst I : ℝ) with hF
  have he : 0 ≤ ε := viol_nonneg I p w
  have hF1 : 1 ≤ F := by rw [hF]; exact_mod_cast one_le_hconst I
  have err : ∀ r, real (mat I p) r ⬝ᵥ lift w ≤ ε := fun r => by
    rw [row_eval]; exact res_le_viol I p w r
  obtain ⟨y, hy, move⟩ := homogeneous (mat_bounds hNF p) (lift w) he err
  rw [card_row, card_col] at move
  change ∀ j, |lift w j - y j| ≤ F * ε at move
  set t := y none with ht
  have h1 := abs_le.mp (move none)
  simp only [lift] at h1
  have htpos : 1 / 2 ≤ t := by linarith [h1.2]
  have ht0 : 0 < t := by linarith
  let w' : Pt (size I) := (fun i => y (some (Sum.inl i)) / t, fun j => y (some (Sum.inr j)) / t)
  have hlift : lift w' = t⁻¹ • y := by
    funext c
    rcases c with _ | (i | j)
    · simp only [lift, Pi.smul_apply, smul_eq_mul]
      exact (inv_mul_cancel₀ ht0.ne').symm
    · simp [lift, w', div_eq_inv_mul]
    · simp [lift, w', div_eq_inv_mul]
  refine ⟨w', viol_eq_zero I p w' fun r => ?_, ?_⟩
  · rw [← row_eval, hlift, dotProduct_smul, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr ht0).le (hy r)
  -- the distance, coordinate by coordinate
  have hw := norm_le_viol I p w
  have hεF : ε ≤ 1 / 2 := by nlinarith
  have key : ∀ a v : ℝ, |a| ≤ ‖w‖ → |a - v| ≤ F * ε → |a - v / t| ≤ Mcore I * ε := by
    intro a v ha hav
    have e : a - v / t = (t * a - v) / t := by field_simp
    rw [e, abs_div, abs_of_pos ht0, div_le_iff₀ ht0]
    have h2 : |t * a - v| ≤ |t - 1| * |a| + |a - v| := by
      calc |t * a - v| = |(t - 1) * a + (a - v)| := by ring_nf
        _ ≤ |(t - 1) * a| + |a - v| := abs_add_le _ _
        _ = _ := by rw [abs_mul]
    have h3 : |t - 1| ≤ F * ε := by rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
    have h4 : |t - 1| * |a| ≤ F * ε * (3 / 2) :=
      mul_le_mul h3 (by linarith) (abs_nonneg _) (by positivity)
    unfold Mcore
    rw [← hF]
    nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ F * ε) (show (0:ℝ) ≤ t - 1 / 2 by linarith)]
  have hM : 0 ≤ Mcore I * ε := by unfold Mcore; positivity
  rw [norm_prod_le_iff]
  constructor
  · rw [pi_norm_le_iff_of_nonneg hM]
    intro i
    rw [Real.norm_eq_abs]
    have ha : |w.1 i| ≤ ‖w‖ :=
      le_trans (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm w.1 i) (norm_fst_le w)
    have := move (some (Sum.inl i))
    simp only [lift] at this
    exact key _ _ ha this
  · rw [pi_norm_le_iff_of_nonneg hM]
    intro j
    rw [Real.norm_eq_abs]
    have ha : |w.2 j| ≤ ‖w‖ :=
      le_trans (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm w.2 j) (norm_snd_le w)
    have := move (some (Sum.inr j))
    simp only [lift] at this
    exact key _ _ ha this

/-- `lem:coreerr`: the dichotomy for the linear tests, with `M = Mcore I`. -/
theorem coreerr {N₀ : ℕ → ℕ} {I : Instance} (hNF : NF N₀ I) (p : Bits (size I)) :
    (∀ w, 1 / Mcore I ≤ viol I p w) ∨
      (∀ w, ∃ w', viol I p w' = 0 ∧ ‖w - w'‖ ≤ Mcore I * viol I p w) := by
  have hF1 : (1 : ℝ) ≤ hconst I := by exact_mod_cast one_le_hconst I
  have hMpos : 0 < Mcore I := by unfold Mcore; linarith
  by_cases hfeas : ∃ w0, viol I p w0 = 0
  · right
    intro w
    by_cases hs : (hconst I : ℝ) * viol I p w ≤ 1 / 2
    · exact repair_point hNF p w hs
    · obtain ⟨w0, h0⟩ := hfeas
      refine ⟨w0, h0, ?_⟩
      push Not at hs
      have hw := norm_le_viol I p w
      have hw0 := norm_le_viol I p w0
      rw [h0] at hw0
      have := norm_sub_le w w0
      have he := viol_nonneg I p w
      unfold Mcore
      nlinarith
  · left
    intro w
    by_contra hlt
    push Not at hlt
    have he := viol_nonneg I p w
    have hs : (hconst I : ℝ) * viol I p w ≤ 1 / 2 := by
      rw [lt_div_iff₀ hMpos] at hlt
      unfold Mcore at hlt
      nlinarith
    obtain ⟨w', h', _⟩ := repair_point hNF p w hs
    exact hfeas ⟨w', h'⟩

lemma one_le_Mcore (I : Instance) : 1 ≤ Mcore I := by
  have : (1 : ℝ) ≤ hconst I := by exact_mod_cast one_le_hconst I
  unfold Mcore; linarith

/-- Case (B) of the template for the perimeter core, with `lem:coreerr` proved: what remains is
the geometry and the numerical conditions. -/
theorem perim_exact' (sched : ℕ → ℕ → ℚ) (N₀ : ℕ → ℕ) (I : Instance) (hNF : NF N₀ I)
    {X : Type*} (Φ : X → ℝ) (L κ lam K₁ : ℝ) (bit : X → Bits (size I)) (pt : X → Pt (size I))
    (err gh : X → ℝ) (hlam : 0 < lam)
    (hread : ∀ x, Φ x ≤ L → 0 ≤ err x ∧
      L + κ * (err x + viol I (bit x) (pt x)) + lam * (gh x - I.2.2.2) ≤ Φ x ∧
      |gh x - Gs sched I (pt x)| ≤ K₁ * (err x + viol I (bit x) (pt x)))
    (hK1 : 2 * lam * K₁ ≤ κ) (hK2 : 4 * lam * Mcore I * (8 * I.2.2.1.length + 2) < κ)
    (complete : yes sched N₀ I → ∃ x, Φ x ≤ L) :
    yes sched N₀ I ↔ ∃ x, Φ x ≤ L :=
  perim_exact sched N₀ I hNF Φ L κ lam K₁ (Mcore I) bit pt err gh hlam (one_le_Mcore I) hread
    (fun p => coreerr hNF p) hK1 hK2 complete

end Hull.Core.Perim

#print axioms Hull.Core.Perim.coreerr
#print axioms Hull.Core.Perim.perim_exact'
