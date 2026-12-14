import ALS
import FixedCBP
import CookLevin
open ConnLean

/-!
# The ALS instance of a guessed integer CBP

The bits are the variables of a tableau formula. Its clauses become inequalities. The bits at
`β j` carry the fixed-shape encoding (`bitAt`) of the guessed CBP. The real variables are the
scaled coordinates `u i w` of the CBP unknowns and the products `P j w` of a coefficient bit with
a coordinate, forced by four inequalities over the box. Every row of the padded system becomes two
integer equations, and the lengths of the unknowns together with the slack of the cap meet the
threshold `2^D`.
-/

namespace Hull.Lower

open ALS
open Hull.Tableau (clSat)

/-! ### Sums of terms -/

lemma sumTerms_nil (v : ℕ → ℝ) : sumTerms [] v = 0 := rfl

lemma sumTerms_cons (t : ℕ × ℤ) (l : List (ℕ × ℤ)) (v : ℕ → ℝ) :
    sumTerms (t :: l) v = t.2 * v t.1 + sumTerms l v := by
  simp [sumTerms]

lemma sumTerms_append (l l' : List (ℕ × ℤ)) (v : ℕ → ℝ) :
    sumTerms (l ++ l') v = sumTerms l v + sumTerms l' v := by
  simp [sumTerms]

lemma sumTerms_flatMap {ι : Type*} (l : List ι) (f : ι → List (ℕ × ℤ)) (v : ℕ → ℝ) :
    sumTerms (l.flatMap f) v = (l.map fun a => sumTerms (f a) v).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, sumTerms_append, ih]; simp

lemma sumTerms_map {ι : Type*} (l : List ι) (f : ι → ℕ × ℤ) (v : ℕ → ℝ) :
    sumTerms (l.map f) v = (l.map fun a => ((f a).2 : ℝ) * v (f a).1).sum := by
  simp [sumTerms, Function.comp_def]

lemma list_sum_range {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

lemma bitVal_le (b : ℕ → Bool) (i : ℕ) : 0 ≤ bitVal b i ∧ bitVal b i ≤ 1 := by
  unfold bitVal; split_ifs <;> norm_num

/-! ### Clauses -/

def negCount (c : List (Bool × ℕ)) : ℕ := (c.filter fun l => !l.1).length

/-- A clause as `1 - Σ (satisfied literals) ≤ 0`. -/
def clauseRow (c : List (Bool × ℕ)) : Form :=
  ([], c.map (fun l => (l.2, if l.1 then -1 else 1)), 1 - negCount c)

def satv (b : ℕ → Bool) (l : Bool × ℕ) : ℝ := if b l.2 = l.1 then 1 else 0

lemma negCount_cons (l : Bool × ℕ) (c : List (Bool × ℕ)) :
    (negCount (l :: c) : ℝ) = negCount c + (if l.1 then 0 else 1) := by
  rcases l with ⟨s, v⟩
  cases s <;> simp [negCount]

lemma clause_elem (b : ℕ → Bool) (l : Bool × ℕ) :
    (((if l.1 then -1 else 1 : ℤ)) : ℝ) * bitVal b l.2 - (if l.1 then 0 else 1) = -satv b l := by
  rcases l with ⟨s, v⟩
  unfold bitVal satv
  cases s <;> cases b v <;> simp

lemma clause_aux (b : ℕ → Bool) (c : List (Bool × ℕ)) :
    sumTerms (c.map fun l => (l.2, if l.1 then -1 else 1)) (bitVal b) - negCount c =
      -(c.map (satv b)).sum := by
  induction c with
  | nil => simp [sumTerms, negCount]
  | cons l c ih =>
    rw [List.map_cons, sumTerms_cons, negCount_cons, List.map_cons, List.sum_cons]
    have := clause_elem b l
    simp only at this ⊢
    linarith

lemma clauseRow_eval (c : List (Bool × ℕ)) (x : ℕ → ℝ) (b : ℕ → Bool) :
    eval (clauseRow c) x b = 1 - (c.map (satv b)).sum := by
  unfold eval clauseRow
  simp only [sumTerms_nil, zero_add]
  have := clause_aux b c
  push_cast
  linarith

lemma clauseRow_le (c : List (Bool × ℕ)) (x : ℕ → ℝ) (b : ℕ → Bool) :
    eval (clauseRow c) x b ≤ 0 ↔ clSat b c := by
  rw [clauseRow_eval, sub_nonpos]
  unfold clSat
  constructor
  · intro h
    by_contra hn
    push Not at hn
    have : (c.map (satv b)).sum = 0 := by
      refine List.sum_eq_zero fun y hy => ?_
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hy
      simp [satv, hn l hl]
    linarith
  · rintro ⟨l, hl, hv⟩
    have h1 : satv b l = 1 := by simp [satv, hv]
    have hnn : ∀ y ∈ c.map (satv b), 0 ≤ y := by
      intro y hy
      obtain ⟨l', _, rfl⟩ := List.mem_map.1 hy
      unfold satv; split_ifs <;> norm_num
    have := List.single_le_sum hnn (satv b l) (List.mem_map.2 ⟨l, hl, rfl⟩)
    linarith

/-! ### Products of a bit and a coordinate -/

def prodRows (P u bv : ℕ) : List Form :=
  [([(P, 1)], [(bv, -1)], 0), ([(P, -1)], [(bv, -1)], 0),
    ([(P, 1), (u, -1)], [(bv, 1)], -1), ([(u, 1), (P, -1)], [(bv, 1)], -1)]

lemma bitVal_cases (b : ℕ → Bool) (i : ℕ) : bitVal b i = 0 ∨ bitVal b i = 1 := by
  unfold bitVal; split_ifs <;> simp

lemma prodRows_iff (P u bv : ℕ) (x : ℕ → ℝ) (b : ℕ → Bool) (hu : |x u| ≤ 1) :
    (∀ f ∈ prodRows P u bv, eval f x b ≤ 0) ↔ x P = bitVal b bv * x u := by
  have hab := abs_le.1 hu
  simp only [prodRows, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    eval, sumTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  rcases bitVal_cases b bv with h | h <;> rw [h] <;> constructor
  · rintro ⟨h1, h2, h3, h4⟩; linarith
  · intro h; refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩; linarith
  · intro h; refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ### The CBP rows -/

def uVar (i w : ℕ) : ℕ := 2 * Nat.pair i w
def pVar (j w : ℕ) : ℕ := 2 * Nat.pair j w + 1

/-- Sign of part `q` in the real (`h = 0`) or imaginary (`h = 1`) row. -/
def sg (h q : ℕ) : ℤ :=
  if h = 0 then (if q = 0 ∨ q = 3 then 1 else -1) else (if q = 0 ∨ q = 2 then 1 else -1)
/-- The coordinate multiplied by part `q`. -/
def wv (h q : ℕ) : ℕ := if h = 0 then q / 2 else 1 - q / 2

def rowTerms (D r h : ℕ) : List (ℕ × ℤ) :=
  (List.range D).flatMap fun i => (List.range 4).flatMap fun q => (List.range D).map fun k =>
    (pVar (entOff D r i q k) (wv h q), sg h q * 2 ^ D * 2 ^ min k D)

def rhsTerms (D : ℕ) (β : ℕ → ℕ) (r h : ℕ) : List (ℕ × ℤ) :=
  (List.range D).flatMap fun k =>
    [(β (rhsOff D r (2 * h) k), -2 ^ min k D), (β (rhsOff D r (2 * h + 1) k), 2 ^ min k D)]

def eqRows (D : ℕ) (β : ℕ → ℕ) : List Form :=
  (List.range D).flatMap fun r =>
    [(rowTerms D r 0, rhsTerms D β r 0, 0), (rowTerms D r 1, rhsTerms D β r 1, 0)]

def prodAll (D : ℕ) (β : ℕ → ℕ) : List Form :=
  (List.range D).flatMap fun r => (List.range D).flatMap fun i => (List.range 4).flatMap fun q =>
    (List.range D).flatMap fun k => (List.range 2).flatMap fun w =>
      prodRows (pVar (entOff D r i q k) w) (uVar i w) (β (entOff D r i q k))

def capMap (D : ℕ) (β : ℕ → ℕ) : Form × Form :=
  (([], (List.range D).map fun k => (β (capOff D k), -2 ^ min k D), 2 ^ D), ([], [], 0))

def maps (D : ℕ) (β : ℕ → ℕ) : List (Form × Form) :=
  ((List.range D).map fun i => (([(uVar i 0, 2 ^ D)], [], 0), ([(uVar i 1, 2 ^ D)], [], 0))) ++
    [capMap D β]

/-- The instance: clause rows, product rows, CBP rows, lengths, threshold `2^D`. -/
def inst (cnf : List (List (Bool × ℕ))) (D : ℕ) (β : ℕ → ℕ) : Instance :=
  (eqRows D β, cnf.map clauseRow ++ prodAll D β, maps D β, 2 ^ D)

/-! ### Reading digits -/

lemma digitsR {D n : ℕ} {b : ℕ → Bool} {g : ℕ → ℕ} (hb : ∀ k < D, b (g k) = n.testBit k)
    (hn : n < 2 ^ D) : ∑ k ∈ Finset.range D, (2 : ℝ) ^ k * bitVal b (g k) = n := by
  rw [← digits_of_lt hn, digits]
  push_cast
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [bitVal, hb k (Finset.mem_range.1 hk)]

lemma entOff_lt {D r i q k : ℕ} (hr : r < D) (hi : i < D) (hq : q < 4) (hk : k < D) :
    entOff D r i q k < bitLen D := by
  obtain ⟨-, -, h3⟩ := qk_div hq hk
  have hri : r * D + i < D * D := by nlinarith
  have : (r * D + i + 1) * blk D ≤ D * D * blk D := Nat.mul_le_mul_right _ hri
  unfold entOff bitLen capBase
  nlinarith

lemma rhsOff_lt {D r q k : ℕ} (hr : r < D) (hq : q < 4) (hk : k < D) :
    rhsOff D r q k < bitLen D := by
  obtain ⟨-, -, h3⟩ := qk_div hq hk
  have : (r + 1) * blk D ≤ D * blk D := Nat.mul_le_mul_right _ hr
  unfold rhsOff bitLen capBase
  nlinarith

lemma capOff_lt {D k : ℕ} (hk : k < D) : capOff D k < bitLen D := by
  unfold capOff bitLen; omega

/-! ### Evaluating the rows -/

/-- The bits at `β` are the fixed-shape encoding and every part fits in `D` digits. -/
structure Pattern (D : ℕ) (β : ℕ → ℕ) (M : List (List GaussianInt)) (bb : List GaussianInt)
    (cap : ℕ) (b : ℕ → Bool) : Prop where
  bits : ∀ j < bitLen D, b (β j) = bitAt D M bb cap j
  ent : ∀ r < D, ∀ i < D, ∀ q < 4, part (entryL M r i) q < 2 ^ D
  rhs : ∀ r < D, ∀ q < 4, part (bb.getD r 0) q < 2 ^ D
  capLt : cap < 2 ^ D

/-- Every product variable is its bit times its coordinate. -/
def Prods (D : ℕ) (β : ℕ → ℕ) (x : ℕ → ℝ) (b : ℕ → Bool) : Prop :=
  ∀ r < D, ∀ i < D, ∀ q < 4, ∀ k < D, ∀ w < 2,
    x (pVar (entOff D r i q k) w) = bitVal b (β (entOff D r i q k)) * x (uVar i w)

section Rows

variable {D : ℕ} {β : ℕ → ℕ} {M : List (List GaussianInt)} {bb : List GaussianInt} {cap : ℕ}
  {x : ℕ → ℝ} {b : ℕ → Bool}

lemma Pattern.entVal (h : Pattern D β M bb cap b) {r i q : ℕ} (hr : r < D) (hi : i < D)
    (hq : q < 4) : ∑ k ∈ Finset.range D, (2 : ℝ) ^ k * bitVal b (β (entOff D r i q k)) =
      part (entryL M r i) q :=
  digitsR (fun k hk => by rw [h.bits _ (entOff_lt hr hi hq hk), bitAt_ent _ _ _ hr hi hq hk])
    (h.ent r hr i hi q hq)

lemma Pattern.rhsVal (h : Pattern D β M bb cap b) {r q : ℕ} (hr : r < D) (hq : q < 4) :
    ∑ k ∈ Finset.range D, (2 : ℝ) ^ k * bitVal b (β (rhsOff D r q k)) = part (bb.getD r 0) q :=
  digitsR (fun k hk => by rw [h.bits _ (rhsOff_lt hr hq hk), bitAt_rhs _ _ _ hr hq hk])
    (h.rhs r hr q hq)

lemma Pattern.capVal (h : Pattern D β M bb cap b) :
    ∑ k ∈ Finset.range D, (2 : ℝ) ^ k * bitVal b (β (capOff D k)) = cap :=
  digitsR (fun k hk => by rw [h.bits _ (capOff_lt hk), bitAt_cap]) h.capLt

lemma wv_lt {h q : ℕ} (hq : q < 4) : wv h q < 2 := by
  unfold wv; split_ifs <;> omega

lemma row_eval (hpat : Pattern D β M bb cap b) (hP : Prods D β x b) {r h : ℕ} (hr : r < D)
    (hh : h < 2) :
    eval (rowTerms D r h, rhsTerms D β r h, 0) x b =
      2 ^ D * ∑ i ∈ Finset.range D, ∑ q ∈ Finset.range 4,
        (sg h q : ℝ) * part (entryL M r i) q * x (uVar i (wv h q)) -
      ((part (bb.getD r 0) (2 * h) : ℝ) - part (bb.getD r 0) (2 * h + 1)) := by
  unfold eval rowTerms rhsTerms
  simp only [sumTerms_flatMap, sumTerms_map, sumTerms_cons, sumTerms_nil, list_sum_range]
  have e1 : ∀ i ∈ Finset.range D, ∀ q ∈ Finset.range 4,
      ∑ k ∈ Finset.range D, (((sg h q * 2 ^ D * 2 ^ min k D : ℤ)) : ℝ) *
        x (pVar (entOff D r i q k) (wv h q)) =
      2 ^ D * ((sg h q : ℝ) * part (entryL M r i) q * x (uVar i (wv h q))) := by
    intro i hi q hq
    rw [Finset.mem_range] at hi hq
    rw [← hpat.entVal hr hi hq]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hP r hr i hi q hq k (Finset.mem_range.1 hk) _ (wv_lt hq),
      min_eq_left (Finset.mem_range.1 hk).le]
    push_cast
    ring
  have e2 : ∑ k ∈ Finset.range D, ((((-2 ^ min k D : ℤ)) : ℝ) * bitVal b (β (rhsOff D r (2 * h) k)) +
      ((((2 ^ min k D : ℤ)) : ℝ) * bitVal b (β (rhsOff D r (2 * h + 1) k)) + 0)) =
      -((part (bb.getD r 0) (2 * h) : ℝ) - part (bb.getD r 0) (2 * h + 1)) := by
    rw [← hpat.rhsVal hr (by omega : 2 * h < 4), ← hpat.rhsVal hr (by omega : 2 * h + 1 < 4),
      ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [min_eq_left (Finset.mem_range.1 hk).le]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl (e1 i hi), e2]
  simp only [← Finset.mul_sum]
  push_cast
  ring

end Rows

/-! ### From rows to the complex system -/

lemma sum_q (e : GaussianInt) (y : ℕ → ℝ) :
    ∑ q ∈ Finset.range 4, (sg 0 q : ℝ) * part e q * y (wv 0 q) = e.re * y 0 - e.im * y 1 ∧
    ∑ q ∈ Finset.range 4, (sg 1 q : ℝ) * part e q * y (wv 1 q) = e.re * y 1 + e.im * y 0 := by
  obtain ⟨h1, h2⟩ := part_sub e
  have c1 : (e.re : ℝ) = (part e 0 : ℝ) - part e 1 := by exact_mod_cast h1.symm
  have c2 : (e.im : ℝ) = (part e 2 : ℝ) - part e 3 := by exact_mod_cast h2.symm
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, sg, wv]
  norm_num
  rw [c1, c2]
  constructor <;> ring

/-- The complex unknowns: scaled coordinates. -/
noncomputable def vOf (D : ℕ) (x : ℕ → ℝ) (i : ℕ) : ℂ := (2 : ℂ) ^ D * ⟨x (uVar i 0), x (uVar i 1)⟩

lemma mul_vOf (e : GaussianInt) (D : ℕ) (x : ℕ → ℝ) (i : ℕ) :
    (e.toComplex * vOf D x i).re = 2 ^ D * (e.re * x (uVar i 0) - e.im * x (uVar i 1)) ∧
    (e.toComplex * vOf D x i).im = 2 ^ D * (e.re * x (uVar i 1) + e.im * x (uVar i 0)) := by
  have hp : ((2 : ℂ) ^ D).re = 2 ^ D ∧ ((2 : ℂ) ^ D).im = 0 := by
    constructor <;> norm_cast
  unfold vOf
  simp only [Complex.mul_re, Complex.mul_im, GaussianInt.toComplex_re, GaussianInt.toComplex_im,
    hp.1, hp.2]
  constructor <;> ring

section Complex

variable {D : ℕ} {β : ℕ → ℕ} {M : List (List GaussianInt)} {bb : List GaussianInt} {cap : ℕ}
  {x : ℕ → ℝ} {b : ℕ → Bool}

lemma row_complex (hpat : Pattern D β M bb cap b) (hP : Prods D β x b) {r : ℕ} (hr : r < D) :
    eval (rowTerms D r 0, rhsTerms D β r 0, 0) x b =
      (∑ i ∈ Finset.range D, (entryL M r i).toComplex * vOf D x i - (bb.getD r 0).toComplex).re ∧
    eval (rowTerms D r 1, rhsTerms D β r 1, 0) x b =
      (∑ i ∈ Finset.range D, (entryL M r i).toComplex * vOf D x i - (bb.getD r 0).toComplex).im := by
  obtain ⟨h1, h2⟩ := part_sub (bb.getD r 0)
  have c1 : ((bb.getD r 0).re : ℝ) = (part (bb.getD r 0) 0 : ℝ) - part (bb.getD r 0) 1 := by
    exact_mod_cast h1.symm
  have c2 : ((bb.getD r 0).im : ℝ) = (part (bb.getD r 0) 2 : ℝ) - part (bb.getD r 0) 3 := by
    exact_mod_cast h2.symm
  have hs0 : ∀ i, ∑ q ∈ Finset.range 4, (sg 0 q : ℝ) * part (entryL M r i) q * x (uVar i (wv 0 q)) =
      (entryL M r i).re * x (uVar i 0) - (entryL M r i).im * x (uVar i 1) :=
    fun i => (sum_q (entryL M r i) (fun w => x (uVar i w))).1
  have hs1 : ∀ i, ∑ q ∈ Finset.range 4, (sg 1 q : ℝ) * part (entryL M r i) q * x (uVar i (wv 1 q)) =
      (entryL M r i).re * x (uVar i 1) + (entryL M r i).im * x (uVar i 0) :=
    fun i => (sum_q (entryL M r i) (fun w => x (uVar i w))).2
  rw [row_eval hpat hP hr (by norm_num), row_eval hpat hP hr (by norm_num)]
  simp only [Complex.sub_re, Complex.sub_im, Complex.re_sum, Complex.im_sum,
    GaussianInt.toComplex_re, GaussianInt.toComplex_im, (mul_vOf _ D x _).1, (mul_vOf _ D x _).2,
    hs0, hs1, ← Finset.mul_sum, c1, c2]
  norm_num

end Complex

/-! ### The lengths -/

lemma vOf_re_im (D : ℕ) (x : ℕ → ℝ) (i : ℕ) :
    (vOf D x i).re = 2 ^ D * x (uVar i 0) ∧ (vOf D x i).im = 2 ^ D * x (uVar i 1) := by
  have := mul_vOf 1 D x i
  simpa [GaussianInt.toComplex_one] using this

lemma norm_vOf (D : ℕ) (x : ℕ → ℝ) (i : ℕ) :
    ‖vOf D x i‖ = length2 (2 ^ D * x (uVar i 0)) (2 ^ D * x (uVar i 1)) := by
  rw [Complex.norm_def, Complex.normSq_apply, length2, (vOf_re_im D x i).1, (vOf_re_im D x i).2]
  ring_nf

lemma cost_eq (D : ℕ) (β : ℕ → ℕ) (x : ℕ → ℝ) (b : ℕ → Bool) :
    ((maps D β).map fun m => length2 (eval m.1 x b) (eval m.2 x b)).sum =
      ∑ i ∈ Finset.range D, ‖vOf D x i‖ +
        |2 ^ D - ∑ k ∈ Finset.range D, (2 : ℝ) ^ k * bitVal b (β (capOff D k))| := by
  unfold maps capMap
  rw [List.map_append, List.sum_append, List.map_map, list_sum_range]
  simp only [Function.comp_apply, eval, sumTerms_cons, sumTerms_nil, sumTerms_map, list_sum_range,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, norm_vOf]
  push_cast
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [length2]
  · simp only [length2]
    rw [Finset.sum_congr rfl fun k hk => by rw [min_eq_left (Finset.mem_range.1 hk).le]]
    rw [show (0 : ℝ) + ∑ k ∈ Finset.range D, -(2 : ℝ) ^ k * bitVal b (β (capOff D k)) + 2 ^ D =
      2 ^ D - ∑ k ∈ Finset.range D, (2 : ℝ) ^ k * bitVal b (β (capOff D k)) by
        simp [Finset.sum_neg_distrib, neg_mul]; ring]
    simp [Real.sqrt_sq_eq_abs]

/-! ### Soundness and completeness of the instance -/

section Main

variable {cnf : List (List (Bool × ℕ))} {D : ℕ} {β : ℕ → ℕ} {M : List (List GaussianInt)}
  {bb : List GaussianInt} {cap : ℕ} {x : ℕ → ℝ} {b : ℕ → Bool}

lemma mem_prodAll {r i q k w : ℕ} (hr : r < D) (hi : i < D) (hq : q < 4) (hk : k < D) (hw : w < 2)
    {f : Form} (hf : f ∈ prodRows (pVar (entOff D r i q k) w) (uVar i w) (β (entOff D r i q k))) :
    f ∈ prodAll D β := by
  simp only [prodAll, List.mem_flatMap, List.mem_range]
  exact ⟨r, hr, i, hi, q, hq, k, hk, w, hw, hf⟩

lemma mem_eqRows {r : ℕ} (hr : r < D) :
    (rowTerms D r 0, rhsTerms D β r 0, 0) ∈ eqRows D β ∧
    (rowTerms D r 1, rhsTerms D β r 1, 0) ∈ eqRows D β := by
  simp only [eqRows, List.mem_flatMap, List.mem_range]
  exact ⟨⟨r, hr, by simp⟩, ⟨r, hr, by simp⟩⟩

theorem inst_sound (hbox : ∀ i, |x i| ≤ 1) (hH : Holds (inst cnf D β) x b)
    (hpat : Pattern D β M bb cap b) :
    (∀ c ∈ cnf, clSat b c) ∧ ∃ v : ℕ → ℂ,
      (∀ r < D, ∑ i ∈ Finset.range D, (entryL M r i).toComplex * v i = (bb.getD r 0).toComplex) ∧
      ∑ i ∈ Finset.range D, ‖v i‖ ≤ cap := by
  obtain ⟨heq, hle, hcost⟩ := hH
  have hP : Prods D β x b := by
    intro r hr i hi q hq k hk w hw
    exact (prodRows_iff _ _ _ x b (hbox _)).1 fun f hf =>
      hle f (List.mem_append_right _ (mem_prodAll hr hi hq hk hw hf))
  refine ⟨fun c hc => (clauseRow_le c x b).1
    (hle _ (List.mem_append_left _ (List.mem_map.2 ⟨c, hc, rfl⟩))), vOf D x, fun r hr => ?_, ?_⟩
  · have h0 := heq _ (mem_eqRows (β := β) hr).1
    have h1 := heq _ (mem_eqRows (β := β) hr).2
    obtain ⟨e0, e1⟩ := row_complex hpat hP hr
    rw [e0] at h0
    rw [e1] at h1
    exact sub_eq_zero.1 (Complex.ext (by simpa using h0) (by simpa using h1))
  · have hc := hcost
    simp only [inst] at hc
    rw [cost_eq, hpat.capVal] at hc
    have := le_abs_self ((2 : ℝ) ^ D - cap)
    push_cast at hc
    linarith

/-- Coordinates from complex unknowns, and products from bits. -/
noncomputable def uval (D : ℕ) (v : ℕ → ℂ) (i w : ℕ) : ℝ :=
  if i < D then (if w = 0 then (v i).re else if w = 1 then (v i).im else 0) / 2 ^ D else 0

noncomputable def xOf (D : ℕ) (β : ℕ → ℕ) (b : ℕ → Bool) (v : ℕ → ℂ) (n : ℕ) : ℝ :=
  if n % 2 = 0 then uval D v (n / 2).unpair.1 (n / 2).unpair.2
  else bitVal b (β (n / 2).unpair.1) * uval D v ((n / 2).unpair.1 / blk D % D) (n / 2).unpair.2

lemma xOf_u (v : ℕ → ℂ) (i w : ℕ) : xOf D β b v (uVar i w) = uval D v i w := by
  unfold xOf uVar
  rw [if_pos (by omega), show 2 * Nat.pair i w / 2 = Nat.pair i w by omega, Nat.unpair_pair]

lemma col_entOff {r i q k : ℕ} (hi : i < D) (hq : q < 4) (hk : k < D) :
    entOff D r i q k / blk D % D = i := by
  obtain ⟨-, -, h3⟩ := qk_div hq hk
  have hD : 0 < D := by omega
  unfold entOff
  rw [(blk_div h3).1, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]

lemma xOf_p (v : ℕ → ℂ) {r i q k : ℕ} (w : ℕ) (hi : i < D) (hq : q < 4) (hk : k < D) :
    xOf D β b v (pVar (entOff D r i q k) w) = bitVal b (β (entOff D r i q k)) * uval D v i w := by
  unfold xOf pVar
  rw [if_neg (by omega), show (2 * Nat.pair (entOff D r i q k) w + 1) / 2 =
    Nat.pair (entOff D r i q k) w by omega, Nat.unpair_pair]
  simp only
  rw [col_entOff hi hq hk]

lemma uval_le {v : ℕ → ℂ} (hv : ∀ i < D, ‖v i‖ < 2 ^ D) (i w : ℕ) : |uval D v i w| ≤ 1 := by
  unfold uval
  split_ifs with hi h0 h1
  all_goals first
    | simp
    | (rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ D), div_le_one (by positivity)]
       first
        | exact ((Complex.abs_re_le_norm _).trans (hv i hi).le)
        | exact ((Complex.abs_im_le_norm _).trans (hv i hi).le))

lemma vOf_xOf (v : ℕ → ℂ) {i : ℕ} (hi : i < D) : vOf D (xOf D β b v) i = v i := by
  apply Complex.ext
  · rw [(vOf_re_im D _ i).1, xOf_u, uval, if_pos hi, if_pos rfl]
    field_simp
  · rw [(vOf_re_im D _ i).2, xOf_u, uval, if_pos hi, if_neg one_ne_zero, if_pos rfl]
    field_simp

theorem inst_complete (hcnf : ∀ c ∈ cnf, clSat b c) (hpat : Pattern D β M bb cap b)
    (v : ℕ → ℂ)
    (heqv : ∀ r < D, ∑ i ∈ Finset.range D, (entryL M r i).toComplex * v i = (bb.getD r 0).toComplex)
    (hcost : ∑ i ∈ Finset.range D, ‖v i‖ ≤ cap) : yes (inst cnf D β) := by
  have hcapD : (cap : ℝ) < 2 ^ D := by exact_mod_cast hpat.capLt
  have hv : ∀ i < D, ‖v i‖ < 2 ^ D := fun i hi =>
    lt_of_le_of_lt ((Finset.single_le_sum (fun j _ => norm_nonneg (v j))
      (Finset.mem_range.2 hi)).trans hcost) hcapD
  let x := xOf D β b v
  have hbox : ∀ n, |x n| ≤ 1 := by
    intro n
    simp only [x, xOf]
    split_ifs
    · exact uval_le hv _ _
    · rw [abs_mul]
      have := uval_le hv ((n / 2).unpair.1 / blk D % D) (n / 2).unpair.2
      have h01 := bitVal_le b (β (n / 2).unpair.1)
      rw [abs_of_nonneg h01.1]
      nlinarith [abs_nonneg (uval D v ((n / 2).unpair.1 / blk D % D) (n / 2).unpair.2)]
  have hP : Prods D β x b := by
    intro r _ i hi q hq k hk w _
    simp only [x]
    rw [xOf_p v w hi hq hk, xOf_u]
  have hsum : ∀ r, ∑ i ∈ Finset.range D, (entryL M r i).toComplex * vOf D x i =
      ∑ i ∈ Finset.range D, (entryL M r i).toComplex * v i := fun r =>
    Finset.sum_congr rfl fun i hi => by rw [vOf_xOf v (Finset.mem_range.1 hi)]
  refine ⟨x, hbox, b, ?_, ?_, ?_⟩
  · intro f hf
    simp only [inst, eqRows, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false] at hf
    obtain ⟨r, hr, rfl | rfl⟩ := hf
    · rw [(row_complex hpat hP hr).1, hsum, heqv r hr, sub_self, Complex.zero_re]
    · rw [(row_complex hpat hP hr).2, hsum, heqv r hr, sub_self, Complex.zero_im]
  · intro f hf
    rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hf
      exact (clauseRow_le c x b).2 (hcnf c hc)
    · simp only [prodAll, List.mem_flatMap, List.mem_range] at hf
      obtain ⟨r, hr, i, hi, q, hq, k, hk, w, hw, hf⟩ := hf
      exact (prodRows_iff _ _ _ x b (hbox _)).2 (hP r hr i hi q hq k hk w hw) f hf
  · simp only [inst]
    rw [cost_eq, hpat.capVal, Finset.sum_congr rfl fun i hi => by
      rw [vOf_xOf (β := β) (b := b) v (Finset.mem_range.1 hi)],
      abs_of_nonneg (by linarith)]
    push_cast
    linarith

end Main

end Hull.Lower

#print axioms Hull.Lower.inst_sound
#print axioms Hull.Lower.inst_complete
