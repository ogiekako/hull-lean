import InputBound
import CBPOracle
open ConnLean

/-!
# Fixed-shape bits of an integer CBP

An integer CBP whose code has length less than `D` is written as `D × D` coefficients,
`D` right-hand sides and the cap. Each Gaussian integer takes `4D` bits: the binary digits of the
positive and negative parts of its real and imaginary components. The bit at position `j` is
`bitAt`. Rows and columns beyond the actual shape are zero, which does not change the answer.
-/

namespace Hull.Lower

open Hull.Rel (Mof bof)

/-- The four sign-magnitude parts of a Gaussian integer. -/
def part (g : GaussianInt) : ℕ → ℕ
  | 0 => g.re.toNat
  | 1 => (-g.re).toNat
  | 2 => g.im.toNat
  | _ => (-g.im).toNat

def entryL (M : List (List GaussianInt)) (r i : ℕ) : GaussianInt := (M.getD r []).getD i 0

/-- Number of bits of a Gaussian integer block. -/
def blk (D : ℕ) : ℕ := 4 * D
def capBase (D : ℕ) : ℕ := D * D * blk D + D * blk D
def bitLen (D : ℕ) : ℕ := capBase D + D

def bitAt (D : ℕ) (M : List (List GaussianInt)) (b : List GaussianInt) (cap j : ℕ) : Bool :=
  if j < D * D * blk D then
    (part (entryL M (j / blk D / D) (j / blk D % D)) (j % blk D / D)).testBit (j % D)
  else if j < capBase D then
    (part (b.getD ((j - D * D * blk D) / blk D) 0) ((j - D * D * blk D) % blk D / D)).testBit
      ((j - D * D * blk D) % D)
  else cap.testBit (j - capBase D)

def entOff (D r i q k : ℕ) : ℕ := (r * D + i) * blk D + (q * D + k)
def rhsOff (D r q k : ℕ) : ℕ := D * D * blk D + (r * blk D + (q * D + k))
def capOff (D k : ℕ) : ℕ := capBase D + k

lemma qk_div {D q k : ℕ} (hq : q < 4) (hk : k < D) :
    (q * D + k) / D = q ∧ (q * D + k) % D = k ∧ q * D + k < blk D := by
  have hD : 0 < D := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt hk, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
  · unfold blk
    nlinarith

lemma blk_div {D a c : ℕ} (hc : c < blk D) : (a * blk D + c) / blk D = a ∧ (a * blk D + c) % blk D = c := by
  have hD : 0 < blk D := by omega
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt hc, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]

lemma mod_D {D a c : ℕ} : (a * blk D + c) % D = c % D := by
  unfold blk
  rw [show a * (4 * D) = (a * 4) * D by ring, Nat.add_comm, Nat.add_mul_mod_self_right]

lemma bitAt_ent {D r i q k : ℕ} (M : List (List GaussianInt)) (b : List GaussianInt) (cap : ℕ)
    (hr : r < D) (hi : i < D) (hq : q < 4) (hk : k < D) :
    bitAt D M b cap (entOff D r i q k) = (part (entryL M r i) q).testBit k := by
  obtain ⟨h1, h2, h3⟩ := qk_div hq hk
  obtain ⟨h4, h5⟩ := blk_div (a := r * D + i) h3
  have hri : r * D + i < D * D := by nlinarith
  have hlt : entOff D r i q k < D * D * blk D := by
    unfold entOff
    have : (r * D + i + 1) * blk D ≤ D * D * blk D := Nat.mul_le_mul_right _ hri
    nlinarith
  have hD : 0 < D := by omega
  unfold bitAt
  rw [if_pos hlt]
  have hdiv : (r * D + i) / D = r := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt hi, Nat.zero_add]
  have hmod : (r * D + i) % D = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  unfold entOff
  rw [h4, h5, h1, mod_D, h2, hdiv, hmod]

lemma bitAt_rhs {D r q k : ℕ} (M : List (List GaussianInt)) (b : List GaussianInt) (cap : ℕ)
    (hr : r < D) (hq : q < 4) (hk : k < D) :
    bitAt D M b cap (rhsOff D r q k) = (part (b.getD r 0) q).testBit k := by
  obtain ⟨h1, h2, h3⟩ := qk_div hq hk
  obtain ⟨h4, h5⟩ := blk_div (a := r) h3
  have hlt1 : ¬ rhsOff D r q k < D * D * blk D := by unfold rhsOff; omega
  have hlt2 : rhsOff D r q k < capBase D := by
    unfold rhsOff capBase
    have : (r + 1) * blk D ≤ D * blk D := Nat.mul_le_mul_right _ hr
    nlinarith
  unfold bitAt
  rw [if_neg hlt1, if_pos hlt2]
  unfold rhsOff
  rw [Nat.add_sub_cancel_left, h4, h5, h1, mod_D, h2]

lemma bitAt_cap {D k : ℕ} (M : List (List GaussianInt)) (b : List GaussianInt) (cap : ℕ) :
    bitAt D M b cap (capOff D k) = cap.testBit k := by
  unfold bitAt capOff
  rw [if_neg (by unfold capBase; omega), if_neg (by omega), Nat.add_sub_cancel_left]

/-! ### Values of the digits -/

def digits (D n : ℕ) : ℕ := ∑ k ∈ Finset.range D, 2 ^ k * (if n.testBit k then 1 else 0)

lemma digits_eq (D n : ℕ) : digits D n = n % 2 ^ D := by
  induction D generalizing n with
  | zero => simp [digits, Nat.mod_one]
  | succ D ih =>
    unfold digits at ih ⊢
    rw [Finset.sum_range_succ', pow_succ', Nat.mod_mul]
    have h : ∀ k, 2 ^ (k + 1) * (if n.testBit (k + 1) then 1 else 0) =
        2 * (2 ^ k * (if (n / 2).testBit k then 1 else 0)) := fun k => by
      rw [Nat.testBit_succ, pow_succ]; ring
    simp only [h, ← Finset.mul_sum, ih]
    rw [Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h0 <;> simp [h0]
    omega

lemma digits_of_lt {D n : ℕ} (h : n < 2 ^ D) : digits D n = n := by
  rw [digits_eq, Nat.mod_eq_of_lt h]

lemma part_sub (g : GaussianInt) :
    ((part g 0 : ℤ) - part g 1 = g.re) ∧ ((part g 2 : ℤ) - part g 3 = g.im) := by
  simp only [part]
  omega

lemma part_lt {g : GaussianInt} {D : ℕ} (hre : g.re.natAbs < 2 ^ D) (him : g.im.natAbs < 2 ^ D)
    (q : ℕ) : part g q < 2 ^ D := by
  rcases q with _ | _ | _ | q <;> (simp only [part]; omega)

/-! ### Padding -/

lemma Mof_getD (p : IntCBP) (r : ℕ) :
    (Mof p).getD r [] = if h : r < p.rows then List.ofFn (p.mat ⟨r, h⟩) else [] := by
  unfold Mof
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simp [h])]
    simp
  · rw [List.getD_eq_default _ _ (by simp; omega)]

lemma entryL_Mof (p : IntCBP) (r i : ℕ) :
    entryL (Mof p) r i = if h : r < p.rows ∧ i < p.cols then p.mat ⟨r, h.1⟩ ⟨i, h.2⟩ else 0 := by
  unfold entryL
  rw [Mof_getD]
  by_cases hr : r < p.rows
  · rw [dif_pos hr]
    by_cases hi : i < p.cols
    · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn, dif_pos ⟨hr, hi⟩]
    · rw [List.getD_eq_default _ _ (by simpa using hi), dif_neg (by tauto)]
  · rw [dif_neg hr, dif_neg (by tauto)]
    rfl

lemma bof_getD (p : IntCBP) (r : ℕ) :
    (bof p).getD r 0 = if h : r < p.rows then p.rhs ⟨r, h⟩ else 0 := by
  unfold bof
  by_cases hr : r < p.rows
  · rw [List.getD_eq_getElem _ _ (by simpa using hr), List.getElem_ofFn, dif_pos hr]
  · rw [List.getD_eq_default _ _ (by simpa using hr), dif_neg hr]

/-- The padded system on `D` columns and rows. -/
def PaddedYes (p : IntCBP) (D : ℕ) : Prop :=
  ∃ v : ℕ → ℂ, (∀ r < D, ∑ i ∈ Finset.range D, (entryL (Mof p) r i).toComplex * v i =
      ((bof p).getD r 0).toComplex) ∧ ∑ i ∈ Finset.range D, ‖v i‖ ≤ (p.cap : ℝ)

lemma sum_range_fin {M : Type*} [AddCommMonoid M] {D n : ℕ} (h : n ≤ D) (f : ℕ → M)
    (g : Fin n → M) (hf : ∀ i, (hi : i < n) → f i = g ⟨i, hi⟩) (hz : ∀ i, n ≤ i → f i = 0) :
    ∑ i ∈ Finset.range D, f i = ∑ i, g i := by
  rw [← Finset.sum_range_add_sum_Ico _ h, Finset.sum_eq_zero (s := Finset.Ico n D)
    (fun i hi => hz i (Finset.mem_Ico.1 hi).1), add_zero, Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ => hf i i.2

lemma paddedYes_iff (p : IntCBP) {D : ℕ} (hr : p.rows ≤ D) (hc : p.cols ≤ D) :
    PaddedYes p D ↔ p.yes := by
  constructor
  · rintro ⟨v, heq, hcost⟩
    refine ⟨fun i => v i, fun r => ?_, ?_⟩
    · have := heq r (by omega)
      rw [bof_getD, dif_pos r.2] at this
      rw [← this]
      symm
      refine sum_range_fin hc _ _ (fun i hi => ?_) (fun i hi => ?_)
      · rw [entryL_Mof, dif_pos ⟨r.2, hi⟩]
      · rw [entryL_Mof, dif_neg (by omega), GaussianInt.toComplex_zero, zero_mul]
    · refine le_trans ?_ hcost
      rw [Fin.sum_univ_eq_sum_range (fun i => ‖v i‖)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hc)
        (fun _ _ _ => norm_nonneg _)
  · rintro ⟨v, heq, hcost⟩
    refine ⟨fun i => if h : i < p.cols then v ⟨i, h⟩ else 0, fun r hrD => ?_, ?_⟩
    · rw [bof_getD]
      by_cases hrr : r < p.rows
      · rw [dif_pos hrr, ← heq ⟨r, hrr⟩]
        refine sum_range_fin hc _ _ (fun i hi => ?_) (fun i hi => ?_)
        · simp [entryL_Mof, hrr, hi]
        · simp [show ¬ i < p.cols by omega]
      · rw [dif_neg hrr, GaussianInt.toComplex_zero]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [entryL_Mof, dif_neg (by tauto), GaussianInt.toComplex_zero, zero_mul]
    · refine le_trans (le_of_eq ?_) hcost
      refine sum_range_fin hc _ _ (fun i hi => ?_) (fun i hi => ?_)
      · simp [hi]
      · simp [show ¬ i < p.cols by omega]

end Hull.Lower

#print axioms Hull.Lower.paddedYes_iff
#print axioms Hull.Lower.bitAt_ent
#print axioms Hull.Lower.bitAt_rhs
#print axioms Hull.Lower.digits_of_lt
