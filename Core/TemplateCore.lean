import Core.Problem
import Core.Template

/-!
# The perimeter core as a core of the template (case (B) of `lem:template`)

`Core.Template` proves the accounting lemma for an abstract core. This file builds the abstract
core from a concrete instance of the perimeter core (`Core.Problem`) as the paper does in the
paragraph *Exactness* of the perimeter reduction, and proves the hypotheses of case (B) that
concern the core alone.

* Variables. With `m = size I` (which bounds every variable index), a point is a pair
  `w = (x, b)` of real vectors indexed by `Fin m`: the real variables and one real `b j` per bit.
  The norm is the sup norm (Mathlib's norm on products and functions).
* Bits. A pair `(B, C)` of bit vectors with as many ones as zeros, as supplied by a permutation
  of the plugs (`Bits`).
* Violation `viol`. The largest positive part of the residuals of the tests (with `b` in place of
  the bits), of the box tests `|x i| - 1 ≤ 0`, and of the tests `B j - b j ≤ 0`,
  `C j + b j - 1 ≤ 0` of `(eq:bit)`; zero if there is none.
* Local terms `Gs`. The sum of `clip (sched N j) X⁺ Y⁺` over the outputs.

Proved here, for every normal-form instance:

* `viol_nonneg`, `Gs_zero` (`G(0) = 0`), `Gs_lip` (`G` is `4h`-Lipschitz for `h` outputs),
  `norm_le_viol` (`‖w‖ ≤ 1 + R`);
* `sol_yes`: a solution of this core in the sense of the template is a solution of the
  perimeter core (`R = 0` forces `B j ≠ C j` and `b = B`; the nonnegativity tests of the outputs
  remove the positive parts);
* `perim_exact`: case (B) of the template for this core. What remains as hypotheses is the
  geometry (the outline inequality, the error bound with `K₁`, completeness), the dichotomy for
  the linear tests (`lem:coreerr`), and the numerical conditions.
-/

namespace Hull.Core.Perim

open Hull.Core.Template

/-! ## Finite maxima -/

/-- The largest of a list of reals and `0`. -/
def lmax (l : List ℝ) : ℝ := l.foldr max 0

lemma lmax_cons (a : ℝ) (l : List ℝ) : lmax (a :: l) = max a (lmax l) := rfl

lemma lmax_nonneg (l : List ℝ) : 0 ≤ lmax l := by
  induction l with
  | nil => exact le_refl _
  | cons a t ih => rw [lmax_cons]; exact le_trans ih (le_max_right _ _)

lemma le_lmax {l : List ℝ} {a : ℝ} (h : a ∈ l) : a ≤ lmax l := by
  induction l with
  | nil => simp at h
  | cons c t ih =>
    rw [lmax_cons]
    rcases List.mem_cons.mp h with rfl | h'
    · exact le_max_left _ _
    · exact le_trans (ih h') (le_max_right _ _)

lemma lmax_le_zero {l : List ℝ} (h : lmax l ≤ 0) {a : ℝ} (ha : a ∈ l) : a ≤ 0 :=
  le_trans (le_lmax ha) h

/-! ## The data of the abstract core -/

/-- Extension by zero of a vector indexed by `Fin m`. -/
def ext {m : ℕ} (x : Fin m → ℝ) (i : ℕ) : ℝ := if h : i < m then x ⟨i, h⟩ else 0

lemma ext_zero {m : ℕ} (i : ℕ) : ext (0 : Fin m → ℝ) i = 0 := by
  unfold ext; split_ifs <;> rfl

/-- A test evaluated with real values for the bits. -/
def evalR (f : ALS.Form) (x b : ℕ → ℝ) : ℝ := ALS.sumTerms f.1 x + ALS.sumTerms f.2.1 b + f.2.2

/-- The value of a bit. -/
def bv (c : Bool) : ℝ := if c then 1 else 0

lemma bv_nonneg (c : Bool) : 0 ≤ bv c := by unfold bv; split_ifs <;> norm_num

lemma bv_le_one (c : Bool) : bv c ≤ 1 := by unfold bv; split_ifs <;> norm_num

/-- Points: real variables and real bits. -/
abbrev Pt (m : ℕ) := (Fin m → ℝ) × (Fin m → ℝ)

/-- Bit pairs `(B, C)` with as many ones as zeros. -/
abbrev Bits (m : ℕ) := {p : (Fin m → Bool) × (Fin m → Bool) //
  ∑ j, ((p.1 j).toNat + (p.2 j).toNat) = m}

/-- The violation: the largest positive part of a residual of the tests, the box tests and the
bit tests `(eq:bit)`. -/
noncomputable def viol (I : Instance) (p : Bits (size I)) (w : Pt (size I)) : ℝ :=
  max (lmax (I.2.1.map fun f => evalR f (ext w.1) (ext w.2)))
    (max (lmax ((List.finRange (size I)).map fun i => |w.1 i| - 1))
      (lmax ((List.finRange (size I)).map fun j =>
        max (bv (p.1.1 j) - w.2 j) (bv (p.1.2 j) + w.2 j - 1))))

/-- The sum of the clip increments of the positive parts of the outputs. -/
noncomputable def Gs (sched : ℕ → ℕ → ℚ) (I : Instance) (w : Pt (size I)) : ℝ :=
  clipSum sched I.1 I.2.2.1 (fun i => max (ext w.1 i) 0)

lemma viol_nonneg (I : Instance) (p : Bits (size I)) (w : Pt (size I)) : 0 ≤ viol I p w :=
  le_trans (lmax_nonneg _) (le_max_left _ _)

/-- The core of the template built from an instance of the perimeter core. -/
noncomputable def tcore (sched : ℕ → ℕ → ℚ) (I : Instance) : TCore (Bits (size I)) (Pt (size I)) where
  R := viol I
  G := Gs sched I
  G0 := I.2.2.2
  R_nonneg := viol_nonneg I

/-! ## `G(0) = 0` and the Lipschitz bound -/

lemma clip_zero (σ : ℝ) : clip σ 0 0 = 0 := by simp [clip]

lemma Gs_zero (sched : ℕ → ℕ → ℚ) (I : Instance) : Gs sched I 0 = 0 := by
  unfold Gs clipSum
  have : ∀ p ∈ (List.range I.2.2.1.length).zip I.2.2.1,
      clip (sched I.1 p.1) (max (ext (0 : Pt (size I)).1 p.2.1) 0)
        (max (ext (0 : Pt (size I)).1 p.2.2) 0) = 0 := by
    intro p _
    simp only [Prod.fst_zero, ext_zero, max_self, clip_zero]
  rw [List.map_congr_left this]
  simp

/-- `gam σ` lies in `[-1, 1]`. -/
lemma gam_sq_le_one (σ : ℝ) : gam σ ^ 2 ≤ 1 := by
  have := ex_sq_add_ey_sq σ
  unfold gam; nlinarith [sq_nonneg (ey σ)]

/-- The length in `clip` is the length of `X + Y ω` for a unit complex number `ω`. -/
lemma sqrt_q_eq (σ X Y : ℝ) :
    Real.sqrt (X ^ 2 + Y ^ 2 + 2 * gam σ * X * Y) =
      ‖(X : ℂ) + (Y : ℂ) * ⟨gam σ, Real.sqrt (1 - gam σ ^ 2)⟩‖ := by
  have h1 : 0 ≤ 1 - gam σ ^ 2 := by linarith [gam_sq_le_one σ]
  have hs := Real.sq_sqrt h1
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  congr 1
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.add_im, Complex.mul_im, zero_add]
  nlinarith [hs]

lemma norm_omega (σ : ℝ) : ‖(⟨gam σ, Real.sqrt (1 - gam σ ^ 2)⟩ : ℂ)‖ = 1 := by
  have h1 : 0 ≤ 1 - gam σ ^ 2 := by linarith [gam_sq_le_one σ]
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  simp only
  rw [Real.sq_sqrt h1]
  simp

/-- A clip increment changes by at most twice the change of its arguments. -/
theorem clip_lip (σ X Y X' Y' : ℝ) :
    |clip σ X Y - clip σ X' Y'| ≤ 2 * (|X - X'| + |Y - Y'|) := by
  unfold clip
  rw [sqrt_q_eq, sqrt_q_eq]
  set ω : ℂ := ⟨gam σ, Real.sqrt (1 - gam σ ^ 2)⟩
  have hd : ‖((X : ℂ) + (Y : ℂ) * ω) - ((X' : ℂ) + (Y' : ℂ) * ω)‖ ≤ |X - X'| + |Y - Y'| := by
    have e : ((X : ℂ) + (Y : ℂ) * ω) - ((X' : ℂ) + (Y' : ℂ) * ω) =
        ((X - X' : ℝ) : ℂ) + ((Y - Y' : ℝ) : ℂ) * ω := by push_cast; ring
    rw [e]
    calc _ ≤ ‖((X - X' : ℝ) : ℂ)‖ + ‖((Y - Y' : ℝ) : ℂ) * ω‖ := norm_add_le _ _
      _ = |X - X'| + |Y - Y'| := by
        rw [norm_mul, norm_omega, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, mul_one]
  have h := abs_norm_sub_norm_le ((X : ℂ) + (Y : ℂ) * ω) ((X' : ℂ) + (Y' : ℂ) * ω)
  obtain ⟨k1, k2⟩ := abs_le.mp (le_trans h hd)
  have a1 := le_abs_self (X - X'); have a2 := le_abs_self (Y - Y')
  have a3 := neg_abs_le (X - X'); have a4 := neg_abs_le (Y - Y')
  rw [abs_le]
  constructor <;> linarith

lemma sum_lip {α : Type*} (l : List α) (f g : α → ℝ) (c : ℝ) (h : ∀ a ∈ l, |f a - g a| ≤ c) :
    |(l.map f).sum - (l.map g).sum| ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have h1 := h a List.mem_cons_self
    have h2 := ih fun b hb => h b (List.mem_cons_of_mem a hb)
    calc |f a + (t.map f).sum - (g a + (t.map g).sum)|
        = |(f a - g a) + ((t.map f).sum - (t.map g).sum)| := by ring_nf
      _ ≤ |f a - g a| + |(t.map f).sum - (t.map g).sum| := abs_add_le _ _
      _ ≤ c + t.length * c := add_le_add h1 h2
      _ = (t.length + 1) * c := by ring

lemma ext_sub_le {m : ℕ} (w w' : Pt m) (i : ℕ) : |ext w.1 i - ext w'.1 i| ≤ ‖w - w'‖ := by
  unfold ext
  split_ifs with h
  · have h1 : ‖(w - w').1 ⟨i, h⟩‖ ≤ ‖(w - w').1‖ := norm_le_pi_norm _ _
    have h2 := norm_fst_le (w - w')
    simp only [Prod.fst_sub, Pi.sub_apply, Real.norm_eq_abs] at h1 h2
    linarith
  · simp

lemma pos_sub_le (a a' : ℝ) : |max a 0 - max a' 0| ≤ |a - a'| := abs_max_sub_max_le_abs a a' 0

/-- `G` is `4h`-Lipschitz in the sup norm, for `h` outputs. -/
theorem Gs_lip (sched : ℕ → ℕ → ℚ) (I : Instance) (w w' : Pt (size I)) :
    |Gs sched I w - Gs sched I w'| ≤ (4 * I.2.2.1.length) * ‖w - w'‖ := by
  unfold Gs clipSum
  have hlen : ((List.range I.2.2.1.length).zip I.2.2.1).length = I.2.2.1.length := by simp
  have := sum_lip ((List.range I.2.2.1.length).zip I.2.2.1)
    (fun p => clip (sched I.1 p.1) (max (ext w.1 p.2.1) 0) (max (ext w.1 p.2.2) 0))
    (fun p => clip (sched I.1 p.1) (max (ext w'.1 p.2.1) 0) (max (ext w'.1 p.2.2) 0))
    (4 * ‖w - w'‖) (by
      intro p _
      have h1 := clip_lip (sched I.1 p.1) (max (ext w.1 p.2.1) 0) (max (ext w.1 p.2.2) 0)
        (max (ext w'.1 p.2.1) 0) (max (ext w'.1 p.2.2) 0)
      have a1 := le_trans (pos_sub_le (ext w.1 p.2.1) (ext w'.1 p.2.1)) (ext_sub_le w w' p.2.1)
      have a2 := le_trans (pos_sub_le (ext w.1 p.2.2) (ext w'.1 p.2.2)) (ext_sub_le w w' p.2.2)
      linarith)
  rw [hlen] at this
  calc _ ≤ (I.2.2.1.length : ℝ) * (4 * ‖w - w'‖) := this
    _ = _ := by ring

/-! ## The box bound -/

theorem norm_le_viol (I : Instance) (p : Bits (size I)) (w : Pt (size I)) :
    ‖w‖ ≤ 1 + viol I p w := by
  have hR := viol_nonneg I p w
  set rbox := lmax ((List.finRange (size I)).map fun i => |w.1 i| - 1)
  set rbit := lmax ((List.finRange (size I)).map fun j =>
    max (bv (p.1.1 j) - w.2 j) (bv (p.1.2 j) + w.2 j - 1))
  have hbox : rbox ≤ viol I p w := le_trans (le_max_left _ _) (le_max_right _ _)
  have hbit : rbit ≤ viol I p w := le_trans (le_max_right _ _) (le_max_right _ _)
  rw [norm_prod_le_iff]
  constructor
  · rw [pi_norm_le_iff_of_nonneg (by linarith)]
    intro i
    have := le_lmax (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩ :
      (fun i => |w.1 i| - 1) i ∈ (List.finRange (size I)).map fun i => |w.1 i| - 1)
    rw [Real.norm_eq_abs]; linarith
  · rw [pi_norm_le_iff_of_nonneg (by linarith)]
    intro j
    have := le_lmax (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩ :
      (fun j => max (bv (p.1.1 j) - w.2 j) (bv (p.1.2 j) + w.2 j - 1)) j ∈
        (List.finRange (size I)).map fun j =>
          max (bv (p.1.1 j) - w.2 j) (bv (p.1.2 j) + w.2 j - 1))
    have e1 := le_trans (le_max_left _ _) this
    have e2 := le_trans (le_max_right _ _) this
    have := bv_nonneg (p.1.1 j); have := bv_nonneg (p.1.2 j)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith

/-! ## Solutions of the abstract core are solutions of the perimeter core -/

lemma viol_zero {I : Instance} {p : Bits (size I)} {w : Pt (size I)} (h : viol I p w = 0) :
    (∀ f ∈ I.2.1, evalR f (ext w.1) (ext w.2) ≤ 0) ∧ (∀ i, |w.1 i| ≤ 1) ∧
      ∀ j, bv (p.1.1 j) ≤ w.2 j ∧ bv (p.1.2 j) + w.2 j ≤ 1 := by
  have h1 : lmax (I.2.1.map fun f => evalR f (ext w.1) (ext w.2)) ≤ 0 := by
    rw [← h]; exact le_max_left _ _
  have h2 : lmax ((List.finRange (size I)).map fun i => |w.1 i| - 1) ≤ 0 := by
    rw [← h]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have h3 : lmax ((List.finRange (size I)).map fun j =>
      max (bv (p.1.1 j) - w.2 j) (bv (p.1.2 j) + w.2 j - 1)) ≤ 0 := by
    rw [← h]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨fun f hf => lmax_le_zero h1 (List.mem_map.mpr ⟨f, hf, rfl⟩), fun i => ?_, fun j => ?_⟩
  · have := lmax_le_zero h2 (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
    try simp only at this
    linarith
  · have := lmax_le_zero h3 (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
    try simp only at this
    exact ⟨by linarith [le_max_left (bv (p.1.1 j) - w.2 j) (bv (p.1.2 j) + w.2 j - 1)],
      by linarith [le_max_right (bv (p.1.1 j) - w.2 j) (bv (p.1.2 j) + w.2 j - 1)]⟩

/-- With as many ones as zeros, feasible bit tests force `B j ≠ C j` for every `j`. -/
lemma bits_ne {m : ℕ} (p : Bits m) (h : ∀ j, bv (p.1.1 j) + bv (p.1.2 j) ≤ 1) (j : Fin m) :
    p.1.1 j ≠ p.1.2 j := by
  have hle : ∀ k, (p.1.1 k).toNat + (p.1.2 k).toNat ≤ 1 := by
    intro k
    have := h k
    cases h1 : p.1.1 k <;> cases h2 : p.1.2 k <;> simp_all [bv]
    norm_num at this
  have hsum : ∑ k, (1 - ((p.1.1 k).toNat + (p.1.2 k).toNat)) = 0 := by
    have hs := p.2
    have e : ∑ k, (1 - ((p.1.1 k).toNat + (p.1.2 k).toNat)) +
        ∑ k, ((p.1.1 k).toNat + (p.1.2 k).toNat) = ∑ _k : Fin m, 1 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => Nat.sub_add_cancel (hle k)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at e
    omega
  have hj := (Finset.sum_eq_zero_iff.mp hsum) j (Finset.mem_univ _)
  have := hle j
  intro heq
  rw [heq] at hj this
  rcases hc : p.1.2 j with _ | _ <;> simp [hc] at hj this

/-- A solution of the abstract core is a solution of the perimeter core. -/
theorem sol_yes (sched : ℕ → ℕ → ℚ) (N₀ : ℕ → ℕ) {I : Instance} (hNF : NF N₀ I)
    {p : Bits (size I)} {w : Pt (size I)} (h : (tcore sched I).Sol p w) : yes sched N₀ I := by
  obtain ⟨hR, hG⟩ := h
  obtain ⟨htest, hbox, hbit⟩ := viol_zero hR
  have hne := bits_ne p (fun j => by linarith [(hbit j).1, (hbit j).2])
  -- `b = B`.
  have hb : ∀ j, w.2 j = bv (p.1.1 j) := by
    intro j
    have := hbit j
    have := hne j
    cases h1 : p.1.1 j <;> cases h2 : p.1.2 j <;> simp_all [bv] <;> linarith
  set β : ℕ → Bool := fun i => if h : i < size I then p.1.1 ⟨i, h⟩ else false
  have hβ : ext w.2 = ALS.bitVal β := by
    funext i
    simp only [ext, ALS.bitVal, β]
    split_ifs with h1 h2 h2
    · rw [hb]; simp [bv, h2]
    · rw [hb]; simp [bv, h2]
    · simp at *
    · rfl
  -- The outputs are nonnegative, so the positive parts change nothing.
  have hpos : ∀ o ∈ I.2.2.1, 0 ≤ ext w.1 o.1 ∧ 0 ≤ ext w.1 o.2 := by
    intro o ho
    obtain ⟨h1, h2⟩ := hNF.2.2.1 o ho
    have e1 := htest _ h1
    have e2 := htest _ h2
    simp [evalR, ALS.sumTerms] at e1 e2
    exact ⟨by linarith, by linarith⟩
  refine ⟨hNF, ext w.1, fun i => ?_, β, fun f hf => ?_, ?_⟩
  · unfold ext; split_ifs
    · exact hbox _
    · simp
  · have := htest f hf
    rw [hβ] at this
    exact this
  · have e : clipSum sched I.1 I.2.2.1 (fun i => max (ext w.1 i) 0) =
        clipSum sched I.1 I.2.2.1 (ext w.1) := by
      unfold clipSum
      congr 1
      apply List.map_congr_left
      intro q hq
      have hq2 := (hpos q.2 (List.of_mem_zip hq).2)
      simp only [max_eq_left hq2.1, max_eq_left hq2.2]
    have hG' : Gs sched I w ≤ I.2.2.2 := hG
    unfold Gs at hG'
    rw [e] at hG'
    exact hG'

/-! ## Case (B) for the perimeter core -/

/-- Case (B) of `lem:template` for the perimeter core. The hypotheses left are the geometry of the
construction (`hread`, `complete`), the dichotomy of the linear tests (`lem:coreerr`, `hdich`) and
the numerical conditions; `G(0) = 0`, the Lipschitz constant `K₂ = 4h`, the box bound and
`|G₀| ≤ 2` come from the core. -/
theorem perim_exact (sched : ℕ → ℕ → ℚ) (N₀ : ℕ → ℕ) (I : Instance) (hNF : NF N₀ I)
    {X : Type*} (Φ : X → ℝ) (L κ lam K₁ M : ℝ) (bit : X → Bits (size I)) (pt : X → Pt (size I))
    (err gh : X → ℝ) (hlam : 0 < lam) (hM : 1 ≤ M)
    (hread : ∀ x, Φ x ≤ L → 0 ≤ err x ∧
      L + κ * (err x + viol I (bit x) (pt x)) + lam * (gh x - I.2.2.2) ≤ Φ x ∧
      |gh x - Gs sched I (pt x)| ≤ K₁ * (err x + viol I (bit x) (pt x)))
    (hdich : ∀ p, (∀ w, 1 / M ≤ viol I p w) ∨
      (∀ w, ∃ w', viol I p w' = 0 ∧ ‖w - w'‖ ≤ M * viol I p w))
    (hK1 : 2 * lam * K₁ ≤ κ) (hK2 : 4 * lam * M * (8 * I.2.2.1.length + 2) < κ)
    (complete : yes sched N₀ I → ∃ x, Φ x ≤ L) :
    yes sched N₀ I ↔ ∃ x, Φ x ≤ L := by
  constructor
  · exact complete
  · intro hx
    have hG0 : |((I.2.2.2 : ℚ) : ℝ)| ≤ 2 := by
      have := hNF.2.2.2
      rw [← Rat.cast_abs]; exact_mod_cast this
    have hK2' : 4 * lam * M * (2 * (4 * (I.2.2.1.length : ℝ)) + |(tcore sched I).G0|) < κ := by
      have : 0 ≤ 4 * lam * M := by positivity
      have := mul_le_mul_of_nonneg_left (show 2 * (4 * (I.2.2.1.length : ℝ)) +
        |((I.2.2.2 : ℚ) : ℝ)| ≤ 8 * I.2.2.1.length + 2 by linarith) this
      show 4 * lam * M * (2 * (4 * (I.2.2.1.length : ℝ)) + |((I.2.2.2 : ℚ) : ℝ)|) < κ
      linarith
    obtain ⟨p, w, hw⟩ := (template_B (tcore sched I) Φ L κ lam K₁ (4 * I.2.2.1.length) M bit pt
      err gh hlam hM hread (by rw [show (tcore sched I).G 0 = 0 from Gs_zero sched I]; simp)
      (Gs_lip sched I) (norm_le_viol I) hdich hK1 hK2'
      (fun p w h => complete (sol_yes sched N₀ hNF h))).mpr hx
    exact sol_yes sched N₀ hNF hw

end Hull.Core.Perim

#print axioms Hull.Core.Perim.perim_exact
