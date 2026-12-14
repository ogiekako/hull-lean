import CoreLemmaA
import Per.LaySys
import CoreExpHof
import Cham.TMBase

/-!
# Size bound on `Core.toCore` and linear angle exponent `qOf`

Given an `ALS.Instance` `I`, we define a linear angle exponent `qOf I = qC0 * alsSz I + qC1`
and `coreOf I = Core.toCore I (List.replicate (I.2.2.1.length + 1) ((1 / 2 : ℚ) ^ qOf I))`.
We prove:
* `sz_toCore_le`: for `4 ≤ q`, `Core.Expand.sz (toCore I (replicate (h + 1) (1/2)^q))` is bounded
  by a polynomial `2 ^ 19 * (alsSz I + q) ^ 5`;
* `qOf_ge`: `4 ≤ qOf I` and the geometric parameter condition
  `33 * (Nat.log 2 (12 * mOf C (kOf C) + 6) + 1) + 340 ≤ qOf I` holds for `C = coreOf I`;
* `coreOf_WF`, `coreOf_angles`, `coreOf_correct`: well-formedness, uniform angles, and equivalence
  with `ALS.yes I`.
-/

namespace Hull.Per.CoreSize

open Hull.Core Hull.Core.Expand Hull.Per Hull.Cham.TM ConnLean

/-! ## Size definitions -/

def formSz (f : ALS.Form) : ℕ :=
  (f.1.map fun t => ConnLean.natBitLen t.2.natAbs + 1).sum +
  (f.2.1.map fun t => ConnLean.natBitLen t.2.natAbs + 1).sum +
  ConnLean.natBitLen f.2.2.natAbs + 1

def alsSz (I : ALS.Instance) : ℕ :=
  (I.1.map formSz).sum + (I.2.1.map formSz).sum +
  (I.2.2.1.map fun m => formSz m.1 + formSz m.2 + 1).sum +
  ConnLean.natBitLen I.2.2.2.natAbs + 1

def kOf (C : Core.Instance) : ℕ := 2 * 10 ^ 4 * (Core.Expand.sz C) ^ 3 + 2000

def mOf (C : Core.Instance) (k : ℕ) : ℕ :=
  Core.Expand.nO C + (Sys.tests C k).length + Sys.nSig C k + 1

def BOf (N : ℕ) : ℕ := Nat.log 2 N + 1

/-! ## List and bit-length helpers -/

private theorem length_le_sum_map {α : Type*} (l : List α) (f : α → ℕ)
    (hf : ∀ x ∈ l, 1 ≤ f x) : l.length ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have h1 := hf a (by simp)
    have h2 := ih fun x hx => hf x (by simp [hx])
    omega

private theorem sum_map_le_mul {α : Type*} (l : List α) (f : α → ℕ) (M : ℕ)
    (h : ∀ x ∈ l, f x ≤ M) : (l.map f).sum ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h a (by simp)
    have h2 := ih fun x hx => h x (by simp [hx])
    nlinarith

private theorem length_flatMap_le_mul {α β : Type*} (l : List α) (f : α → List β) (M : ℕ)
    (h : ∀ x ∈ l, (f x).length ≤ M) : (l.flatMap f).length ≤ l.length * M := by
  rw [List.length_flatMap]
  exact sum_map_le_mul l (fun x => (f x).length) M h

private theorem bl_le_succ (n : ℕ) : natBitLen n ≤ n + 1 := by
  apply bl_le_of_lt _ (by omega)
  exact Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self n))

private theorem rat_le_of_eq_div (x : ℚ) (a : ℤ) (b : ℕ) (hb : 0 < b)
    (h : x = (a : ℚ) / (b : ℚ)) : x.num.natAbs ≤ a.natAbs ∧ x.den ≤ b := by
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have h1 : x * (b : ℚ) = (a : ℚ) := (eq_div_iff hb0).1 h
  have h2 : (x.num : ℚ) * (b : ℚ) = (a : ℚ) * (x.den : ℚ) := by
    calc (x.num : ℚ) * (b : ℚ)
        = (x * (x.den : ℚ)) * (b : ℚ) := by rw [Rat.mul_den_eq_num]
      _ = (x * (b : ℚ)) * (x.den : ℚ) := by ring
      _ = (a : ℚ) * (x.den : ℚ) := by rw [h1]
  have h3 : x.num * (b : ℤ) = a * (x.den : ℤ) := by exact_mod_cast h2
  have h4 : x.num.natAbs * b = a.natAbs * x.den := by
    have := congrArg Int.natAbs h3
    simpa [Int.natAbs_mul] using this
  constructor
  · by_cases ha : a = 0
    · subst ha
      simp only [Int.cast_zero, zero_div] at h
      subst h
      simp
    · have hdvd : x.num.natAbs ∣ a.natAbs * x.den := ⟨b, h4.symm⟩
      exact Nat.le_of_dvd (Int.natAbs_pos.2 ha) (x.reduced.dvd_of_dvd_mul_right hdvd)
  · have hdvd : x.den ∣ x.num.natAbs * b := ⟨a.natAbs, by linarith⟩
    exact Nat.le_of_dvd hb (x.reduced.symm.dvd_of_dvd_mul_left hdvd)

private theorem ratBitLen_of_eq_div (x : ℚ) (a : ℤ) (b : ℕ) (hb : 0 < b)
    (h : x = (a : ℚ) / (b : ℚ)) :
    ratBitLen x ≤ natBitLen a.natAbs + natBitLen b + 1 := by
  obtain ⟨hn, hd⟩ := rat_le_of_eq_div x a b hb h
  have h1 := bl_mono hn
  have h2 := bl_mono hd
  unfold ratBitLen intBitLen
  omega

private theorem ratBitLen_neg (x : ℚ) : ratBitLen (-x) = ratBitLen x := by
  simp [ratBitLen, intBitLen]

private theorem ratBitLen_int (z : ℤ) : ratBitLen (z : ℚ) = natBitLen z.natAbs + 2 := by
  simp [ratBitLen, intBitLen, natBitLen]

private theorem ratBitLen_mul (x y : ℚ) : ratBitLen (x * y) ≤ ratBitLen x + ratBitLen y := by
  have h : x * y = ((x.num * y.num : ℤ) : ℚ) / ((x.den * y.den : ℕ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
    push_cast
    ring
  have h1 := ratBitLen_of_eq_div (x * y) (x.num * y.num) (x.den * y.den)
    (Nat.mul_pos x.den_pos y.den_pos) h
  rw [Int.natAbs_mul] at h1
  have h2 := bl_mul x.num.natAbs y.num.natAbs
  have h3 := bl_mul x.den y.den
  unfold ratBitLen intBitLen at *
  omega

private theorem ratBitLen_zero : ratBitLen 0 = 3 := by
  simp [ratBitLen, intBitLen, natBitLen]

private theorem ratBitLen_one : ratBitLen 1 = 3 := by
  simp [ratBitLen, intBitLen, natBitLen]

private theorem ratBitLen_three : ratBitLen 3 ≤ 4 := by
  have h1 : natBitLen 3 ≤ 2 := bl_le_of_lt (by norm_num) (by omega)
  have h2 : natBitLen 1 = 1 := rfl
  have h3 : (3 : ℤ).natAbs = 3 := rfl
  unfold ratBitLen intBitLen
  simp only [Rat.num_ofNat, Rat.den_ofNat, h3]
  omega

/-! ## Normal-form compiler size bounds -/

private def linBit (T : Lin) : ℕ :=
  ratBitLen T.2 + (T.1.map fun u => ratBitLen u.2).sum

private def compileCost (T : Lin) : ℕ :=
  4 * (T.1.length + 1) * (linBit T + 2) + 3

private theorem digits_length_le : ∀ (p N : ℕ), N < 2 ^ p → (NF.digits N p).length ≤ p
  | 0, N, h => by
    have : N = 0 := by simp at h; omega
    subst this; simp [NF.digits]
  | p + 1, N, h => by
    simp only [NF.digits, List.length_append]
    have h1 : (if N % 2 = 1 then [p + 1] else []).length ≤ 1 := by split_ifs <;> simp
    have h2 : N / 2 < 2 ^ p := by rw [pow_succ] at h; omega
    have h3 := digits_length_le p (N / 2) h2
    omega

private theorem termAtoms_length_le {L p : ℕ} {s : Option Var} {c : ℚ}
    (h : (NF.numer L c).natAbs < 2 ^ p) :
    (NF.termAtoms L p s c).length ≤ p := by
  simp only [NF.termAtoms, List.length_map]
  exact digits_length_le p _ h

private theorem atoms_length_le (T : Lin) :
    (NF.atoms T).length ≤ (T.1.length + 1) * NF.depth T := by
  have hm : NF.mass T < 2 ^ NF.depth T := Nat.lt_pow_succ_log_self (by norm_num) (NF.mass T)
  simp only [NF.atoms, List.length_append]
  have h1 : (T.1.flatMap fun u => NF.termAtoms (NF.den T) (NF.depth T) (some u.1) u.2).length ≤
      T.1.length * NF.depth T := by
    apply length_flatMap_le_mul
    intro u hu
    apply termAtoms_length_le
    have hle : (NF.numer (NF.den T) u.2).natAbs ≤ NF.mass T := by
      unfold NF.mass
      have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun u : Var × ℚ =>
        (NF.numer (NF.den T) u.2).natAbs) hu)
      omega
    omega
  have h2 : (NF.termAtoms (NF.den T) (NF.depth T) none T.2).length ≤ NF.depth T := by
    apply termAtoms_length_le
    unfold NF.mass at hm
    omega
  nlinarith

private theorem halving_length (s : Option Var) (p : ℕ) : (NF.halving s p).length = 2 * p := by
  simp [NF.halving, List.length_flatMap, NF.eqT, List.map_const', List.sum_replicate]
  ring

private theorem chain_length (t : ℕ) : ∀ (as : List NF.Atom) (k : ℕ),
    (NF.chain t k as).length = 2 * as.length + 1
  | [], _ => by simp [NF.chain]
  | _ :: as, k => by
    simp only [NF.chain, List.length_append, NF.eqT, List.length_cons, List.length_nil,
      chain_length t as (k + 1)]
    omega

private theorem numer_natAbs_le (L : ℕ) (c : ℚ) : (NF.numer L c).natAbs ≤ c.num.natAbs * L := by
  simp only [NF.numer, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.mul_le_mul_left _ (Nat.div_le_self L c.den)

private theorem depth_le_linBit (T : Lin) : NF.depth T ≤ linBit T + 2 := by
  set cs : List ℚ := T.2 :: T.1.map Prod.snd
  have hden : NF.den T = (cs.map Rat.den).prod := rfl
  have hmass : NF.mass T ≤ (cs.map fun c => c.num.natAbs).sum * (cs.map Rat.den).prod := by
    have hsum : (T.1.map fun u => (NF.numer (NF.den T) u.2).natAbs).sum ≤
        (T.1.map fun u => u.2.num.natAbs).sum * NF.den T := by
      have h1 : (T.1.map fun u => (NF.numer (NF.den T) u.2).natAbs).sum ≤
          (T.1.map fun u => u.2.num.natAbs * NF.den T).sum :=
        List.sum_le_sum fun u _ => numer_natAbs_le _ _
      have h2 : (T.1.map fun u => u.2.num.natAbs * NF.den T).sum =
          (T.1.map fun u => u.2.num.natAbs).sum * NF.den T := by
        rw [List.sum_map_mul_right]
      omega
    have hc : (NF.numer (NF.den T) T.2).natAbs ≤ T.2.num.natAbs * NF.den T :=
      numer_natAbs_le _ _
    rw [← hden]
    simp only [cs, List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
    rw [add_mul]
    unfold NF.mass
    omega
  have h1 : natBitLen (NF.mass T) ≤ natBitLen ((cs.map fun c => c.num.natAbs).sum) +
      natBitLen ((cs.map Rat.den).prod) :=
    (bl_mono hmass).trans (bl_mul _ _)
  have h2 := bl_sum (cs.map fun c => c.num.natAbs)
  have h3 := bl_prod (cs.map Rat.den)
  have h4 := sum_map_le cs (fun c => natBitLen c.num.natAbs) (fun c => natBitLen c.den) ratBitLen
    (fun c => by unfold ratBitLen intBitLen; omega)
  simp only [List.map_map, Function.comp_def] at h2 h3
  have hcs : (cs.map ratBitLen).sum = linBit T := by
    simp [cs, linBit, List.map_map, Function.comp_def]
  have hd : NF.depth T = natBitLen (NF.mass T) := rfl
  omega

private theorem compile_length_le (t : ℕ) (T : Lin) :
    (NF.compile t T).length ≤ compileCost T := by
  simp only [NF.compile, List.length_append, NF.eqT, List.length_cons, List.length_nil,
    halving_length, chain_length]
  have h1 : (T.1.flatMap fun u => NF.halving (some u.1) (NF.depth T)).length =
      T.1.length * (2 * NF.depth T) := by
    simp [List.length_flatMap, halving_length, List.map_const', List.sum_replicate]
  have h2 := atoms_length_le T
  have h3 := depth_le_linBit T
  rw [h1]
  unfold compileCost
  nlinarith

private theorem nf_tests_length_le (G : Gen) :
    (nf G).1.length ≤ 1 + (G.1.map compileCost).sum + 2 * G.2.1.length := by
  simp only [nf, List.length_append, List.length_cons, List.length_flatMap]
  have h1 : ((List.range G.1.length).map fun t => (NF.compile t (G.1.getD t ([], 0))).length).sum ≤
      ((List.range G.1.length).map fun t => compileCost (G.1.getD t ([], 0))).sum :=
    List.sum_le_sum fun t _ => compile_length_le t _
  rw [FromALS.map_range_getD] at h1
  have h2 : (G.2.1.map fun o => (NF.outTests o).length).sum = 2 * G.2.1.length := by
    simp [NF.outTests, List.map_const', List.sum_replicate]; ring
  omega

private theorem linBit_smul_neg_one (T : Lin) : linBit (Lin.smul (-1) T) = linBit T := by
  simp only [linBit, Lin.smul, neg_one_mul, ratBitLen_neg, List.map_map, Function.comp_def]

/-! ## Bounds on `alsSz`, `scale`, and rational parameters -/

private theorem two_le_formSz (f : ALS.Form) : 2 ≤ formSz f := by
  unfold formSz
  have := one_le_bl f.2.2.natAbs
  omega

private theorem one_le_alsSz (I : ALS.Instance) : 1 ≤ alsSz I := by
  unfold alsSz; omega

private theorem form_len_le (f : ALS.Form) : f.1.length + f.2.1.length + 1 ≤ formSz f := by
  unfold formSz
  have h1 := length_le_sum_map f.1 (fun t => natBitLen t.2.natAbs + 1) (fun _ _ => by omega)
  have h2 := length_le_sum_map f.2.1 (fun t => natBitLen t.2.natAbs + 1) (fun _ _ => by omega)
  have h3 := one_le_bl f.2.2.natAbs
  omega

private theorem len_I1_le (I : ALS.Instance) : I.1.length ≤ alsSz I := by
  have := length_le_sum_map I.1 formSz (fun f _ => by have := two_le_formSz f; omega)
  unfold alsSz; omega

private theorem len_I21_le (I : ALS.Instance) : I.2.1.length ≤ alsSz I := by
  have := length_le_sum_map I.2.1 formSz (fun f _ => by have := two_le_formSz f; omega)
  unfold alsSz; omega

private theorem len_I221_le (I : ALS.Instance) : I.2.2.1.length ≤ alsSz I := by
  have := length_le_sum_map I.2.2.1 (fun m => formSz m.1 + formSz m.2 + 1) (fun _ _ => by omega)
  unfold alsSz; omega

private theorem formSz_mem_I1 {I : ALS.Instance} {f : ALS.Form} (hf : f ∈ I.1) :
    formSz f ≤ alsSz I := by
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := formSz) hf)
  unfold alsSz; omega

private theorem formSz_mem_I21 {I : ALS.Instance} {f : ALS.Form} (hf : f ∈ I.2.1) :
    formSz f ≤ alsSz I := by
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := formSz) hf)
  unfold alsSz; omega

private theorem formSz_mapAt {I : ALS.Instance} {i : ℕ} (hi : i < I.2.2.1.length) :
    formSz (FromALS.mapAt I i).1 ≤ alsSz I ∧ formSz (FromALS.mapAt I i).2 ≤ alsSz I := by
  have hm : FromALS.mapAt I i ∈ I.2.2.1 := by
    rw [FromALS.mapAt, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  have := List.le_sum_of_mem
    (List.mem_map_of_mem (f := fun m : ALS.Form × ALS.Form => formSz m.1 + formSz m.2 + 1) hm)
  unfold alsSz; omega

private def norm1Nat (f : ALS.Form) : ℕ :=
  (f.1.map fun t => t.2.natAbs).sum + (f.2.1.map fun t => t.2.natAbs).sum + f.2.2.natAbs

private def scaleNat (I : ALS.Instance) : ℕ :=
  1 + I.2.2.2.natAbs + (I.2.2.1.map fun m => norm1Nat m.1 + norm1Nat m.2).sum

private theorem norm1Nat_cast (f : ALS.Form) : (norm1Nat f : ℤ) = FromALS.norm1 f := by
  unfold norm1Nat FromALS.norm1
  push_cast
  simp only [List.map_map, Function.comp_def, Int.abs_eq_natAbs]

private theorem scaleNat_cast (I : ALS.Instance) : (scaleNat I : ℚ) = FromALS.scale I := by
  unfold scaleNat FromALS.scale
  have h1 : ((1 + I.2.2.2.natAbs + (I.2.2.1.map fun m => norm1Nat m.1 + norm1Nat m.2).sum : ℕ) : ℤ) =
      1 + |I.2.2.2| + (I.2.2.1.map fun m => FromALS.norm1 m.1 + FromALS.norm1 m.2).sum := by
    push_cast
    simp only [List.map_map, Function.comp_def, Int.abs_eq_natAbs, Nat.cast_add, norm1Nat_cast]
  rw [← h1]
  exact (Int.cast_natCast _).symm

private theorem bl_norm1Nat (f : ALS.Form) : natBitLen (norm1Nat f) ≤ formSz f + 2 := by
  unfold norm1Nat
  have h1 := (bl_add ((f.1.map fun t => t.2.natAbs).sum + (f.2.1.map fun t => t.2.natAbs).sum)
    f.2.2.natAbs).trans (add_le_add
    (bl_add (f.1.map fun t => t.2.natAbs).sum (f.2.1.map fun t => t.2.natAbs).sum) le_rfl)
  have h2 := bl_sum (f.1.map fun t => t.2.natAbs)
  have h3 := bl_sum (f.2.1.map fun t => t.2.natAbs)
  simp only [List.map_map, Function.comp_def] at h2 h3
  have h2' : (f.1.map fun t => natBitLen t.2.natAbs).sum ≤
      (f.1.map fun t => natBitLen t.2.natAbs + 1).sum :=
    List.sum_le_sum fun _ _ => by omega
  have h3' : (f.2.1.map fun t => natBitLen t.2.natAbs).sum ≤
      (f.2.1.map fun t => natBitLen t.2.natAbs + 1).sum :=
    List.sum_le_sum fun _ _ => by omega
  unfold formSz
  omega

private theorem bl_scaleNat (I : ALS.Instance) : natBitLen (scaleNat I) ≤ 2 * alsSz I := by
  unfold scaleNat
  have h1 := (bl_add (1 + I.2.2.2.natAbs)
    (I.2.2.1.map fun m => norm1Nat m.1 + norm1Nat m.2).sum).trans
    (add_le_add (bl_add 1 I.2.2.2.natAbs) le_rfl)
  have hbl1 : natBitLen 1 = 1 := rfl
  have hsum := bl_sum (I.2.2.1.map fun m => norm1Nat m.1 + norm1Nat m.2)
  simp only [List.map_map, Function.comp_def] at hsum
  have hmaps : (I.2.2.1.map fun m => natBitLen (norm1Nat m.1 + norm1Nat m.2)).sum ≤
      (I.2.2.1.map fun m => 2 * (formSz m.1 + formSz m.2 + 1)).sum := by
    apply List.sum_le_sum
    intro m _
    have ha := bl_add (norm1Nat m.1) (norm1Nat m.2)
    have hb := bl_norm1Nat m.1
    have hc := bl_norm1Nat m.2
    have hd := two_le_formSz m.1
    have he := two_le_formSz m.2
    omega
  rw [List.sum_map_mul_left] at hmaps
  have hw := one_le_bl I.2.2.2.natAbs
  unfold alsSz
  omega

private theorem sig_eq_div (q : ℕ) :
    ((1 / 2 : ℚ) ^ q) = (1 : ℚ) / ((2 ^ q : ℕ) : ℚ) := by
  rw [div_pow, one_pow]; push_cast; rfl

private theorem stages_pow_half_le (q : ℕ) :
    stages ((1 / 2 : ℚ) ^ q) ≤ 3 * (q + 3) := by
  have hd := (rat_le_of_eq_div ((1 / 2 : ℚ) ^ q) 1 (2 ^ q) (by positivity) (sig_eq_div q)).2
  have hl : Nat.log 2 ((1 / 2 : ℚ) ^ q).den ≤ q :=
    (Nat.log_mono_right hd).trans_eq (Nat.log_pow (by norm_num) q)
  unfold stages
  omega

private theorem ratBitLen_rc_tq (k : ℕ) : ratBitLen (rc (tq k)) ≤ 8 * k + 4 := by
  set a : ℤ := (4 ^ (2 * k) : ℤ) - (3 ^ (2 * k) : ℤ)
  set b : ℕ := 4 ^ (2 * k) + 3 ^ (2 * k)
  have hb : 0 < b := by positivity
  have heq : rc (tq k) = (a : ℚ) / (b : ℚ) := by
    unfold rc tq
    have h4 : (4 : ℚ) ^ (2 * k) ≠ 0 := by positivity
    have hden : (1 : ℚ) + ((3 / 4 : ℚ) ^ k) ^ 2 ≠ 0 := by positivity
    have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    rw [div_eq_div_iff hden hbq]
    simp only [a, b]
    push_cast
    simp only [div_pow, ← pow_mul, show k * 2 = 2 * k by ring]
    field_simp
  have ha_lt : a.natAbs < 2 ^ (4 * k + 1) := by
    have h34 : 3 ^ (2 * k) ≤ 4 ^ (2 * k) := Nat.pow_le_pow_left (by norm_num) _
    have hae : a = ((4 ^ (2 * k) - 3 ^ (2 * k) : ℕ) : ℤ) := by
      simp only [a, Nat.cast_sub h34]; push_cast; rfl
    have ha_le : a.natAbs ≤ 4 ^ (2 * k) := by
      rw [hae, Int.natAbs_natCast]; exact Nat.sub_le _ _
    have h42 : 4 ^ (2 * k) = 2 ^ (4 * k) := by
      rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]; ring_nf
    rw [h42] at ha_le
    exact ha_le.trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have hb_lt : b < 2 ^ (4 * k + 2) := by
    have h34 : 3 ^ (2 * k) ≤ 4 ^ (2 * k) := Nat.pow_le_pow_left (by norm_num) _
    have h42 : 4 ^ (2 * k) = 2 ^ (4 * k) := by
      rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]; ring_nf
    have hpow : 2 ^ (4 * k + 2) = 4 * 2 ^ (4 * k) := by
      rw [pow_add]; ring
    have hpos : 0 < 2 ^ (4 * k) := by positivity
    simp only [b]; omega
  have h1 := ratBitLen_of_eq_div _ a b hb heq
  have h2 := bl_le_of_lt ha_lt (by omega)
  have h3 := bl_le_of_lt hb_lt (by omega)
  omega

private theorem ratBitLen_rs_tq (k : ℕ) : ratBitLen (rs (tq k)) ≤ 8 * k + 5 := by
  set a : ℤ := (2 * (3 ^ k * 4 ^ k : ℕ) : ℤ)
  set b : ℕ := 4 ^ (2 * k) + 3 ^ (2 * k)
  have hb : 0 < b := by positivity
  have heq : rs (tq k) = (a : ℚ) / (b : ℚ) := by
    unfold rs tq
    have hden : (1 : ℚ) + ((3 / 4 : ℚ) ^ k) ^ 2 ≠ 0 := by positivity
    have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    rw [div_eq_div_iff hden hbq]
    simp only [a, b]
    push_cast
    simp only [div_pow, ← pow_mul, show k * 2 = 2 * k by ring]
    rw [show (4 : ℚ) ^ (2 * k) = (4 : ℚ) ^ k * (4 : ℚ) ^ k by rw [← pow_add, two_mul]]
    field_simp
  have h42 : 4 ^ (2 * k) = 2 ^ (4 * k) := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]; ring_nf
  have hpow : 2 ^ (4 * k + 2) = 4 * 2 ^ (4 * k) := by rw [pow_add]; ring
  have hpos : 0 < 2 ^ (4 * k) := by positivity
  have ha_lt : a.natAbs < 2 ^ (4 * k + 2) := by
    have h34 : 3 ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by norm_num) _
    have hm : 3 ^ k * 4 ^ k ≤ 4 ^ k * 4 ^ k := Nat.mul_le_mul_right _ h34
    have h4k : 4 ^ k * 4 ^ k = 4 ^ (2 * k) := by rw [← pow_add, two_mul]
    have hae : a.natAbs = 2 * (3 ^ k * 4 ^ k) := by simp [a, Int.natAbs_mul]
    omega
  have hb_lt : b < 2 ^ (4 * k + 2) := by
    have h34 : 3 ^ (2 * k) ≤ 4 ^ (2 * k) := Nat.pow_le_pow_left (by norm_num) _
    simp only [b]; omega
  have h1 := ratBitLen_of_eq_div _ a b hb heq
  have h2 := bl_le_of_lt ha_lt (by omega)
  have h3 := bl_le_of_lt hb_lt (by omega)
  omega

private theorem ratBitLen_rc_sig {q : ℕ} (hq : 1 ≤ q) :
    ratBitLen (rc ((1 / 2 : ℚ) ^ q)) ≤ 4 * q + 3 := by
  set a : ℤ := (2 ^ (2 * q) : ℤ) - 1
  set b : ℕ := 2 ^ (2 * q) + 1
  have hb : 0 < b := by positivity
  have heq : rc ((1 / 2 : ℚ) ^ q) = (a : ℚ) / (b : ℚ) := by
    unfold rc
    rw [sig_eq_div]
    have hden : (1 : ℚ) + ((1 : ℚ) / ((2 ^ q : ℕ) : ℚ)) ^ 2 ≠ 0 := by positivity
    have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    rw [div_eq_div_iff hden hbq]
    simp only [a, b]
    push_cast
    rw [show (2 : ℚ) ^ (2 * q) = (2 : ℚ) ^ q * (2 : ℚ) ^ q by rw [← pow_add, two_mul]]
    field_simp
  have hpos : 0 < 2 ^ (2 * q) := by positivity
  have hpow : 2 ^ (2 * q + 1) = 2 * 2 ^ (2 * q) := by rw [pow_succ]; ring
  have ha_lt : a.natAbs < 2 ^ (2 * q + 1) := by
    have h1 : (1 : ℤ) ≤ 2 ^ (2 * q) := by exact_mod_cast hpos
    have : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg (by simp [a]; linarith)
    have h2p : ((2 ^ (2 * q) : ℕ) : ℤ) = (2 : ℤ) ^ (2 * q) := by push_cast; rfl
    omega
  have hb_lt : b < 2 ^ (2 * q + 1) := by
    have h2 : 2 ≤ 2 ^ (2 * q) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (2 * q) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp only [b]; omega
  have h1 := ratBitLen_of_eq_div _ a b hb heq
  have h2 := bl_le_of_lt ha_lt (by omega)
  have h3 := bl_le_of_lt hb_lt (by omega)
  omega

private theorem ratBitLen_rs_sig {q : ℕ} (hq : 1 ≤ q) :
    ratBitLen (rs ((1 / 2 : ℚ) ^ q)) ≤ 4 * q + 3 := by
  set a : ℤ := ((2 ^ (q + 1) : ℕ) : ℤ)
  set b : ℕ := 2 ^ (2 * q) + 1
  have hb : 0 < b := by positivity
  have heq : rs ((1 / 2 : ℚ) ^ q) = (a : ℚ) / (b : ℚ) := by
    unfold rs
    rw [sig_eq_div]
    have hden : (1 : ℚ) + ((1 : ℚ) / ((2 ^ q : ℕ) : ℚ)) ^ 2 ≠ 0 := by positivity
    have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    rw [div_eq_div_iff hden hbq]
    simp only [a, b]
    push_cast
    rw [show (2 : ℚ) ^ (2 * q) = (2 : ℚ) ^ q * (2 : ℚ) ^ q by rw [← pow_add, two_mul], pow_succ]
    field_simp
  have hpow : 2 ^ (2 * q + 1) = 2 * 2 ^ (2 * q) := by rw [pow_succ]; ring
  have ha_lt : a.natAbs < 2 ^ (2 * q + 1) := by
    have hae : a.natAbs = 2 ^ (q + 1) := by simp [a]
    rw [hae]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hb_lt : b < 2 ^ (2 * q + 1) := by
    have h2 : 2 ≤ 2 ^ (2 * q) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (2 * q) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp only [b]; omega
  have h1 := ratBitLen_of_eq_div _ a b hb heq
  have h2 := bl_le_of_lt ha_lt (by omega)
  have h3 := bl_le_of_lt hb_lt (by omega)
  omega

private theorem ratBitLen_ec_sig {q : ℕ} (hq : 1 ≤ q) :
    ratBitLen (ec ((1 / 2 : ℚ) ^ q)) ≤ 8 * q + 7 := by
  set M : ℕ := 2 ^ (2 * q)
  set a : ℤ := ((M : ℤ) - 1) ^ 2 - 4 * (M : ℤ)
  set b : ℕ := (M + 1) ^ 2
  have hb : 0 < b := by positivity
  have heq : ec ((1 / 2 : ℚ) ^ q) = (a : ℚ) / (b : ℚ) := by
    unfold ec
    rw [sig_eq_div]
    have hden : ((1 : ℚ) + ((1 : ℚ) / ((2 ^ q : ℕ) : ℚ)) ^ 2) ^ 2 ≠ 0 := by positivity
    have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    rw [div_eq_div_iff hden hbq]
    simp only [a, b, M]
    push_cast
    rw [show (2 : ℚ) ^ (2 * q) = (2 : ℚ) ^ q * (2 : ℚ) ^ q by rw [← pow_add, two_mul]]
    field_simp
  have hM : 2 ≤ M := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (2 * q) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hM2 : M ^ 2 = 2 ^ (4 * q) := by
    simp only [M, ← pow_mul]; ring_nf
  have hpow : 2 ^ (4 * q + 3) = 8 * M ^ 2 := by
    rw [hM2, pow_add]; ring
  have ha_lt : a.natAbs < 2 ^ (4 * q + 3) := by
    have ha_abs : |a| ≤ 2 * (M : ℤ) ^ 2 + 4 * (M : ℤ) + 1 := by
      rw [abs_le]
      simp only [a]
      constructor <;> nlinarith
    have h1 : (a.natAbs : ℤ) ≤ 2 * (M : ℤ) ^ 2 + 4 * (M : ℤ) + 1 := by
      rw [← Int.abs_eq_natAbs]; exact ha_abs
    have h2 : a.natAbs ≤ 2 * M ^ 2 + 4 * M + 1 := by exact_mod_cast h1
    nlinarith
  have hb_lt : b < 2 ^ (4 * q + 3) := by
    simp only [b]; nlinarith
  have h1 := ratBitLen_of_eq_div _ a b hb heq
  have h2 := bl_le_of_lt ha_lt (by omega)
  have h3 := bl_le_of_lt hb_lt (by omega)
  omega

private theorem ratBitLen_es_sig {q : ℕ} (hq : 1 ≤ q) :
    ratBitLen (es ((1 / 2 : ℚ) ^ q)) ≤ 8 * q + 7 := by
  set M : ℕ := 2 ^ (2 * q)
  set a : ℤ := -(4 * (2 ^ q : ℤ) * ((M : ℤ) - 1))
  set b : ℕ := (M + 1) ^ 2
  have hb : 0 < b := by positivity
  have heq : es ((1 / 2 : ℚ) ^ q) = (a : ℚ) / (b : ℚ) := by
    unfold es
    rw [sig_eq_div]
    have hden : ((1 : ℚ) + ((1 : ℚ) / ((2 ^ q : ℕ) : ℚ)) ^ 2) ^ 2 ≠ 0 := by positivity
    have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    rw [div_eq_div_iff hden hbq]
    simp only [a, b, M]
    push_cast
    rw [show (2 : ℚ) ^ (2 * q) = (2 : ℚ) ^ q * (2 : ℚ) ^ q by rw [← pow_add, two_mul]]
    field_simp
  have hM : 2 ≤ M := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (2 * q) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hM2 : M ^ 2 = 2 ^ (4 * q) := by
    simp only [M, ← pow_mul]; ring_nf
  have hpow : 2 ^ (4 * q + 3) = 8 * M ^ 2 := by
    rw [hM2, pow_add]; ring
  have ha_lt : a.natAbs < 2 ^ (4 * q + 3) := by
    have h2q : (2 : ℤ) ^ q ≤ (M : ℤ) := by
      have : 2 ^ q ≤ M := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this
    have ha_abs : |a| ≤ 4 * (M : ℤ) ^ 2 := by
      rw [abs_le]
      simp only [a]
      constructor <;> nlinarith [show (0 : ℤ) ≤ 2 ^ q by positivity]
    have h1 : (a.natAbs : ℤ) ≤ 4 * (M : ℤ) ^ 2 := by
      rw [← Int.abs_eq_natAbs]; exact ha_abs
    have h2 : a.natAbs ≤ 4 * M ^ 2 := by exact_mod_cast h1
    nlinarith
  have hb_lt : b < 2 ^ (4 * q + 3) := by
    simp only [b]; nlinarith
  have h1 := ratBitLen_of_eq_div _ a b hb heq
  have h2 := bl_le_of_lt ha_lt (by omega)
  have h3 := bl_le_of_lt hb_lt (by omega)
  omega

private theorem kap_sig_eq (q : ℕ) :
    FromALS.kap ((1 / 2 : ℚ) ^ q) = (4 : ℚ) / ((2 ^ (2 * q) + 1 : ℕ) : ℚ) := by
  unfold FromALS.kap
  rw [sig_eq_div]
  have hden : (1 : ℚ) + ((1 : ℚ) / ((2 ^ q : ℕ) : ℚ)) ^ 2 ≠ 0 := by positivity
  have h2 : ((2 ^ (2 * q) + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [div_eq_div_iff hden h2]
  push_cast
  rw [show (2 : ℚ) ^ (2 * q) = (2 : ℚ) ^ q * (2 : ℚ) ^ q by rw [← pow_add, two_mul]]
  field_simp

private theorem ratBitLen_kap_sig {q : ℕ} (hq : 1 ≤ q) :
    ratBitLen (FromALS.kap ((1 / 2 : ℚ) ^ q)) ≤ 2 * q + 5 := by
  have hb : 0 < 2 ^ (2 * q) + 1 := by positivity
  have h1 := ratBitLen_of_eq_div _ 4 (2 ^ (2 * q) + 1) hb (kap_sig_eq q)
  have h4 : natBitLen (4 : ℤ).natAbs ≤ 3 := bl_le_of_lt (by norm_num) (by omega)
  have hb_lt : 2 ^ (2 * q) + 1 < 2 ^ (2 * q + 1) := by
    have h2 : 2 ≤ 2 ^ (2 * q) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (2 * q) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpow : 2 ^ (2 * q + 1) = 2 * 2 ^ (2 * q) := by rw [pow_succ]; ring
    omega
  have h2 := bl_le_of_lt hb_lt (by omega)
  omega

private theorem mu_sig_eq (I : ALS.Instance) (q : ℕ) :
    FromALS.mu I (List.replicate (I.2.2.1.length + 1) ((1 / 2 : ℚ) ^ q)) =
      (1 : ℚ) / (((2 ^ (2 * q) + 1) * (I.2.2.1.length + 1) : ℕ) : ℚ) := by
  unfold FromALS.mu
  have h0 : FromALS.sig0 (List.replicate (I.2.2.1.length + 1) ((1 / 2 : ℚ) ^ q)) =
      (1 / 2 : ℚ) ^ q := by
    simp [FromALS.sig0, List.replicate_succ]
  rw [h0, kap_sig_eq]
  have h1 : (4 * (I.2.2.1.length : ℚ) + 4) ≠ 0 := by positivity
  have h2 : ((2 ^ (2 * q) + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have h3 : (((2 ^ (2 * q) + 1) * (I.2.2.1.length + 1) : ℕ) : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

private theorem ratBitLen_mu_sig (I : ALS.Instance) {q : ℕ} (hq : 1 ≤ q) :
    ratBitLen (FromALS.mu I (List.replicate (I.2.2.1.length + 1) ((1 / 2 : ℚ) ^ q))) ≤
      alsSz I + 2 * q + 4 := by
  have hb : 0 < (2 ^ (2 * q) + 1) * (I.2.2.1.length + 1) := by positivity
  have h1 := ratBitLen_of_eq_div _ 1 ((2 ^ (2 * q) + 1) * (I.2.2.1.length + 1)) hb (mu_sig_eq I q)
  have hbl1 : natBitLen (1 : ℤ).natAbs = 1 := rfl
  have h2 := bl_mul (2 ^ (2 * q) + 1) (I.2.2.1.length + 1)
  have hb_lt : 2 ^ (2 * q) + 1 < 2 ^ (2 * q + 1) := by
    have : 2 ≤ 2 ^ (2 * q) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (2 * q) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 2 ^ (2 * q + 1) = 2 * 2 ^ (2 * q) := by rw [pow_succ]; ring
    omega
  have h3 := bl_le_of_lt hb_lt (by omega)
  have h5 := len_I221_le I
  have h6 : natBitLen (I.2.2.1.length + 1) ≤ alsSz I + 1 := by
    have := bl_mono (show I.2.2.1.length + 1 ≤ alsSz I + 1 by omega)
    have h7 : natBitLen (alsSz I + 1) ≤ alsSz I + 1 := by
      have : 1 ≤ alsSz I := one_le_alsSz I
      apply bl_le_of_lt _ (by omega)
      calc alsSz I + 1 ≤ 2 * alsSz I := by omega
        _ < 2 * 2 ^ alsSz I := Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (by norm_num)
        _ = 2 ^ (alsSz I + 1) := by rw [pow_succ]; ring
    omega
  omega

/-! ## Bounds on the tests of `FromALS.gen` -/

private theorem linBit_form_one (f : ALS.Form) :
    linBit (FromALS.form 1 f) ≤ 2 * formSz f := by
  unfold linBit FromALS.form
  simp only [one_mul, List.map_append, List.map_map, Function.comp_def, List.sum_append,
    ratBitLen_int]
  have h1 : (f.1.map fun t => natBitLen t.2.natAbs + 2).sum ≤
      (f.1.map fun t => 2 * (natBitLen t.2.natAbs + 1)).sum :=
    List.sum_le_sum fun _ _ => by omega
  have h2 : (f.2.1.map fun t => natBitLen t.2.natAbs + 2).sum ≤
      (f.2.1.map fun t => 2 * (natBitLen t.2.natAbs + 1)).sum :=
    List.sum_le_sum fun _ _ => by omega
  rw [List.sum_map_mul_left] at h1 h2
  unfold formSz
  omega

private theorem linBit_form_scaled (I : ALS.Instance) (f : ALS.Form) :
    linBit (FromALS.form (-1 / FromALS.scale I) f) ≤
      (2 * alsSz I + 3) * formSz f := by
  have hq : ∀ c : ℤ, ratBitLen (-1 / FromALS.scale I * (c : ℚ)) ≤
      natBitLen c.natAbs + 2 * alsSz I + 1 := by
    intro c
    have hs : 0 < scaleNat I := by unfold scaleNat; omega
    have heq : -1 / FromALS.scale I * (c : ℚ) = ((-c : ℤ) : ℚ) / ((scaleNat I : ℕ) : ℚ) := by
      rw [← scaleNat_cast]; push_cast; ring
    have h1 := ratBitLen_of_eq_div _ (-c) (scaleNat I) hs heq
    rw [Int.natAbs_neg] at h1
    have h2 := bl_scaleNat I
    omega
  unfold linBit FromALS.form
  simp only [List.map_append, List.map_map, Function.comp_def, List.sum_append]
  have h1 : (f.1.map fun t => ratBitLen (-1 / FromALS.scale I * (t.2 : ℚ))).sum ≤
      (f.1.map fun t => (2 * alsSz I + 3) * (natBitLen t.2.natAbs + 1)).sum := by
    apply List.sum_le_sum; intro t _
    have := hq t.2
    have := one_le_bl t.2.natAbs
    nlinarith
  have h2 : (f.2.1.map fun t => ratBitLen (-1 / FromALS.scale I * (t.2 : ℚ))).sum ≤
      (f.2.1.map fun t => (2 * alsSz I + 3) * (natBitLen t.2.natAbs + 1)).sum := by
    apply List.sum_le_sum; intro t _
    have := hq t.2
    have := one_le_bl t.2.natAbs
    nlinarith
  have h3 := hq f.2.2
  have h4 := one_le_bl f.2.2.natAbs
  rw [List.sum_map_mul_left] at h1 h2
  unfold formSz
  nlinarith

private theorem mem_eqs_bounds {T T0 : Lin} {L B : ℕ}
    (hT : T ∈ Lin.eqs T0) (hl : T0.1.length ≤ L) (hb : linBit T0 ≤ B) :
    T.1.length ≤ L ∧ linBit T ≤ B := by
  simp only [Lin.eqs, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl
  · exact ⟨hl, hb⟩
  · exact ⟨by simpa [Lin.smul] using hl, by rw [linBit_smul_neg_one]; exact hb⟩

private theorem stageTests_bounds {i k q S : ℕ} (hq : 4 ≤ q) (hS : 1 ≤ S) (hk : k < 3 * q + 9)
    {T : Lin} (hT : T ∈ FromALS.stageTests i k) :
    T.1.length ≤ 3 * (S + q) ∧ linBit T ≤ 20 * (S + q) ^ 2 := by
  have hrc := ratBitLen_rc_tq k
  have hrs := ratBitLen_rs_tq k
  have h3 := ratBitLen_three
  have hN : 5 ≤ S + q := by omega
  simp only [FromALS.stageTests, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by simp; omega, ?_⟩ <;>
    (simp only [linBit, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      ratBitLen_neg, ratBitLen_zero, ratBitLen_one]; nlinarith)

private theorem mapTests_bounds (I : ALS.Instance) {q : ℕ} (hq : 4 ≤ q) {i : ℕ}
    (hi : i < I.2.2.1.length) {T : Lin}
    (hT : T ∈ FromALS.mapTests (FromALS.scale I)
      (FromALS.mu I (List.replicate (I.2.2.1.length + 1) ((1 / 2 : ℚ) ^ q))) i
      (FromALS.mapAt I i) ((1 / 2 : ℚ) ^ q)) :
    T.1.length ≤ 3 * (alsSz I + q) ∧ linBit T ≤ 20 * (alsSz I + q) ^ 2 := by
  set σ := (1 / 2 : ℚ) ^ q
  set σs := List.replicate (I.2.2.1.length + 1) σ
  have hS : 1 ≤ alsSz I := one_le_alsSz I
  have hst : stages σ ≤ 3 * q + 9 := by have := stages_pow_half_le q; omega
  have hμbl : ratBitLen (FromALS.mu I σs) ≤ alsSz I + 2 * q + 4 := ratBitLen_mu_sig I (by omega)
  have hrc : ratBitLen (rc σ) ≤ 4 * q + 3 := ratBitLen_rc_sig (by omega)
  have hrs : ratBitLen (rs σ) ≤ 4 * q + 3 := ratBitLen_rs_sig (by omega)
  have hec : ratBitLen (ec σ) ≤ 8 * q + 7 := ratBitLen_ec_sig (by omega)
  have hes : ratBitLen (es σ) ≤ 8 * q + 7 := ratBitLen_es_sig (by omega)
  have hfm := formSz_mapAt hi
  simp only [FromALS.mapTests, List.mem_append, List.mem_flatMap, List.mem_range] at hT
  rcases hT with (((((hT | hT) | ⟨k, hk, hT⟩) | hT) | hT) | hT)
  · apply mem_eqs_bounds hT
    · have := form_len_le (FromALS.mapAt I i).1
      simp only [Lin.add, FromALS.form, List.length_append, List.length_cons,
        List.length_nil, List.length_map]
      omega
    · have hfb := linBit_form_scaled I (FromALS.mapAt I i).1
      have hadd : linBit (Lin.add ([(Var.re (FromALS.uIdx i 0 0), 1)], 0)
          (FromALS.form (-1 / FromALS.scale I) (FromALS.mapAt I i).1)) ≤
          3 + linBit (FromALS.form (-1 / FromALS.scale I) (FromALS.mapAt I i).1) := by
        simp only [linBit, Lin.add, zero_add, List.map_append, List.map_cons, List.map_nil,
          List.sum_append, List.sum_cons, List.sum_nil, ratBitLen_one]
        omega
      nlinarith
  · apply mem_eqs_bounds hT
    · have := form_len_le (FromALS.mapAt I i).2
      simp only [Lin.add, FromALS.form, List.length_append, List.length_cons,
        List.length_nil, List.length_map]
      omega
    · have hfb := linBit_form_scaled I (FromALS.mapAt I i).2
      have hadd : linBit (Lin.add ([(Var.re (FromALS.uIdx i 0 1), 1)], 0)
          (FromALS.form (-1 / FromALS.scale I) (FromALS.mapAt I i).2)) ≤
          3 + linBit (FromALS.form (-1 / FromALS.scale I) (FromALS.mapAt I i).2) := by
        simp only [linBit, Lin.add, zero_add, List.map_append, List.map_cons, List.map_nil,
          List.sum_append, List.sum_cons, List.sum_nil, ratBitLen_one]
        omega
      nlinarith
  · exact stageTests_bounds hq hS (by omega) hT
  · have hmr := (ratBitLen_mul (FromALS.mu I σs) (rc σ)).trans (add_le_add hμbl hrc)
    have hms := (ratBitLen_mul (FromALS.mu I σs) (rs σ)).trans (add_le_add hμbl hrs)
    apply mem_eqs_bounds hT (by simp; omega)
    simp only [linBit, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      ratBitLen_neg, ratBitLen_zero, ratBitLen_one]
    nlinarith
  · have hmr := (ratBitLen_mul (FromALS.mu I σs) (rc σ)).trans (add_le_add hμbl hrc)
    have hms := (ratBitLen_mul (FromALS.mu I σs) (rs σ)).trans (add_le_add hμbl hrs)
    apply mem_eqs_bounds hT (by simp; omega)
    simp only [linBit, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      ratBitLen_neg, ratBitLen_zero]
    nlinarith
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl <;>
      refine ⟨by simp; omega, ?_⟩ <;>
      (simp only [linBit, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        ratBitLen_neg, ratBitLen_zero, ratBitLen_one]; nlinarith)

private theorem balance_bounds (I : ALS.Instance) {q : ℕ} (hq : 4 ≤ q) {T : Lin}
    (hT : T ∈ FromALS.balance I.2.2.1.length (FromALS.kap ((1 / 2 : ℚ) ^ q))
      (FromALS.mu I (List.replicate (I.2.2.1.length + 1) ((1 / 2 : ℚ) ^ q)))) :
    T.1.length ≤ 3 * (alsSz I + q) ∧ linBit T ≤ 20 * (alsSz I + q) ^ 2 := by
  set σ := (1 / 2 : ℚ) ^ q
  set σs := List.replicate (I.2.2.1.length + 1) σ
  have hS : 1 ≤ alsSz I := one_le_alsSz I
  have hlen3 := len_I221_le I
  have hμbl : ratBitLen (FromALS.mu I σs) ≤ alsSz I + 2 * q + 4 := ratBitLen_mu_sig I (by omega)
  have hκbl : ratBitLen (FromALS.kap σ) ≤ 2 * q + 5 := ratBitLen_kap_sig (by omega)
  have hxy_len : (FromALS.xyTerms I.2.2.1.length).length = 2 * I.2.2.1.length := by
    simp [FromALS.xyTerms, List.length_flatMap, List.map_const', List.sum_replicate]; ring
  have hxy_bit : ((FromALS.xyTerms I.2.2.1.length).map fun u => ratBitLen u.2).sum ≤
      6 * I.2.2.1.length := by
    have h := sum_map_le_mul (FromALS.xyTerms I.2.2.1.length) (fun u => ratBitLen u.2) 3 (by
      intro u hu
      simp only [FromALS.xyTerms, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
        or_false] at hu
      rcases hu with ⟨_, _, rfl | rfl⟩ <;> simp [ratBitLen_one])
    rw [hxy_len] at h
    omega
  have h2h : ratBitLen (-(2 * (I.2.2.1.length : ℚ) * FromALS.mu I σs)) ≤
      3 * alsSz I + 2 * q + 8 := by
    rw [ratBitLen_neg]
    have h1 := ratBitLen_mul (2 * (I.2.2.1.length : ℚ)) (FromALS.mu I σs)
    have h2 : ratBitLen (2 * (I.2.2.1.length : ℚ)) = natBitLen (2 * I.2.2.1.length) + 2 := by
      have e : (2 * (I.2.2.1.length : ℚ)) = (((2 * I.2.2.1.length : ℕ) : ℤ) : ℚ) := by
        push_cast; rfl
      rw [e, ratBitLen_int, Int.natAbs_natCast]
    have h3 := bl_le_succ (2 * I.2.2.1.length)
    omega
  simp only [FromALS.balance, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with hT | rfl
  · apply mem_eqs_bounds hT (by simp [hxy_len]; omega)
    simp only [linBit, List.map_cons, List.sum_cons]
    nlinarith
  · refine ⟨by simp; omega, ?_⟩
    simp only [linBit, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      ratBitLen_neg, ratBitLen_zero, ratBitLen_one]
    nlinarith

private theorem gen_test_bounds (I : ALS.Instance) {q : ℕ} (hq : 4 ≤ q) :
    let σ := (1 / 2 : ℚ) ^ q
    let σs := List.replicate (I.2.2.1.length + 1) σ
    (FromALS.gen I σs).1.length ≤ 45 * (alsSz I + q) ^ 2 ∧
      ∀ T ∈ (FromALS.gen I σs).1,
        T.1.length ≤ 3 * (alsSz I + q) ∧ linBit T ≤ 20 * (alsSz I + q) ^ 2 := by
  intro σ σs
  have hS : 1 ≤ alsSz I := one_le_alsSz I
  have hlen1 := len_I1_le I
  have hlen2 := len_I21_le I
  have hlen3 := len_I221_le I
  have hsig0 : FromALS.sig0 σs = σ := by simp [σs, FromALS.sig0, List.replicate_succ]
  have hsigAt : ∀ i < I.2.2.1.length, FromALS.sigAt σs i = σ := by
    intro i hi
    simp only [σs, FromALS.sigAt, List.replicate_succ, List.tail_cons]
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_replicate]
  have hst : stages σ ≤ 3 * q + 9 := by have := stages_pow_half_le q; omega
  constructor
  · simp only [FromALS.gen, List.length_append, List.length_map, List.length_flatMap]
    have hl1 : (I.1.map fun f => (Lin.eqs (FromALS.form 1 f)).length).sum = 2 * I.1.length := by
      simp [Lin.eqs, List.map_const', List.sum_replicate]; ring
    have hl3 : ((List.range I.2.2.1.length).map fun i =>
        (FromALS.mapTests (FromALS.scale I) (FromALS.mu I σs) i
          (FromALS.mapAt I i) (FromALS.sigAt σs i)).length).sum ≤
        I.2.2.1.length * (24 * q + 82) := by
      have h := sum_map_le_mul (List.range I.2.2.1.length)
        (fun i => (FromALS.mapTests (FromALS.scale I) (FromALS.mu I σs) i
          (FromALS.mapAt I i) (FromALS.sigAt σs i)).length) (24 * q + 82) (by
          intro i hi
          rw [List.mem_range] at hi
          rw [hsigAt i hi]
          simp only [FromALS.mapTests, List.length_append, Lin.eqs, List.length_cons,
            List.length_nil, List.length_flatMap, FromALS.stageTests, List.map_const',
            List.sum_replicate, List.length_range, smul_eq_mul]
          omega)
      simpa using h
    have hl4 : (FromALS.balance I.2.2.1.length (FromALS.kap (FromALS.sig0 σs))
        (FromALS.mu I σs)).length = 3 := by
      simp [FromALS.balance, Lin.eqs]
    nlinarith
  · intro T hT
    simp only [FromALS.gen, List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_range] at hT
    rcases hT with (((⟨f, hf, hT⟩ | ⟨f, hf, rfl⟩) | ⟨i, hi, hT⟩) | hT)
    · have hfs := formSz_mem_I1 hf
      have hfl := form_len_le f
      have hfb := linBit_form_one f
      apply mem_eqs_bounds hT
      · simp only [FromALS.form, List.length_append, List.length_map]; omega
      · nlinarith
    · have hfs := formSz_mem_I21 hf
      have hfl := form_len_le f
      have hfb := linBit_form_one f
      refine ⟨?_, ?_⟩
      · simp only [FromALS.form, List.length_append, List.length_map]; omega
      · nlinarith
    · rw [hsigAt i hi] at hT
      exact mapTests_bounds I hq hi hT
    · rw [hsig0] at hT
      exact balance_bounds I hq hT

/-! ## Polynomial size bound on `Core.toCore` -/

private theorem pow_half_bounds {q : ℕ} (hq : 4 ≤ q) :
    0 < ((1 / 2 : ℚ) ^ q) ∧ ((1 / 2 : ℚ) ^ q) ≤ 1 / 10 := by
  constructor
  · positivity
  · calc ((1 / 2 : ℚ) ^ q) ≤ (1 / 2 : ℚ) ^ 4 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hq
      _ ≤ 1 / 10 := by norm_num

/-- **Polynomial size bound**: for `4 ≤ q`, `Core.Expand.sz` of `toCore I (replicate (h+1) (1/2)^q)`
is at most `2 ^ 19 * (alsSz I + q) ^ 5`. -/
theorem sz_toCore_le (I : ALS.Instance) {q : ℕ} (hq : 4 ≤ q) :
    let σ := (1 / 2 : ℚ) ^ q
    let C := Core.toCore I (List.replicate (I.2.2.1.length + 1) σ)
    Core.Expand.sz C ≤ 2 ^ 19 * (alsSz I + q) ^ 5 := by
  intro σ C
  set σs := List.replicate (I.2.2.1.length + 1) σ
  set N := alsSz I + q with hNeq
  have hS : 1 ≤ alsSz I := one_le_alsSz I
  have hN : 5 ≤ N := by omega
  have hWF : Core.WF C :=
    Core.toCore_WF I σs (fun s hs => by rw [List.eq_of_mem_replicate hs]; exact pow_half_bounds hq)
      (List.length_replicate)
  have hsz := Core.Expand.sz_le_of_WF hWF
  have hnT : nT C ≤ 4 * C.1.length := by
    rw [nT_eq]
    have h := sum_map_le_mul C.1 (fun T => T.1.length) 4 (fun T hT => (hWF.1 T hT).1)
    omega
  have hnO : nO C = I.2.2.1.length + 1 := by
    simp [nO, C, Core.toCore, nf, FromALS.gen]
  have hlenO : nO C ≤ N + 1 := by have := len_I221_le I; omega
  obtain ⟨hGlen, hGT⟩ := gen_test_bounds I hq
  rw [← hNeq] at hGlen
  have hsum : ((FromALS.gen I σs).1.map compileCost).sum ≤ 15165 * N ^ 5 := by
    have h1 := sum_map_le_mul (FromALS.gen I σs).1 compileCost (337 * N ^ 3) (by
      intro T hT
      obtain ⟨hl, hb⟩ := hGT T hT
      rw [← hNeq] at hl hb
      unfold compileCost
      have h1' : T.1.length + 1 ≤ 4 * N := by omega
      have h2' : linBit T + 2 ≤ 21 * N ^ 2 := by nlinarith
      have h3' : (T.1.length + 1) * (linBit T + 2) ≤ (4 * N) * (21 * N ^ 2) :=
        Nat.mul_le_mul h1' h2'
      have hN3 : 125 ≤ N ^ 3 := by nlinarith
      nlinarith)
    calc ((FromALS.gen I σs).1.map compileCost).sum
        ≤ (FromALS.gen I σs).1.length * (337 * N ^ 3) := h1
      _ ≤ (45 * N ^ 2) * (337 * N ^ 3) := Nat.mul_le_mul_right _ hGlen
      _ = 15165 * N ^ 5 := by ring
  have hC1 : C.1.length ≤ 15170 * N ^ 5 := by
    have hnf := nf_tests_length_le (FromALS.gen I σs)
    have hG21 : (FromALS.gen I σs).2.1.length = I.2.2.1.length + 1 := by simp [FromALS.gen]
    have hlen3 := len_I221_le I
    have hN5 : N ≤ N ^ 5 := by
      calc N = N ^ 1 := by ring
        _ ≤ N ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
    show (nf (FromALS.gen I σs)).1.length ≤ 15170 * N ^ 5
    omega
  have hN5 : N ≤ N ^ 5 := by
    calc N = N ^ 1 := by ring
      _ ≤ N ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have : 1 ≤ N ^ 5 := by omega
  omega

/-! ## Bound on `mOf C (kOf C)` and the angle exponent `qOf` -/

private theorem mOf_le (C : Core.Instance) (k : ℕ) :
    mOf C k ≤ (21 + 6 * k) * Core.Expand.sz C := by
  have hsz1 : 1 ≤ Core.Expand.sz C := by unfold Core.Expand.sz; omega
  have hnO : nO C ≤ Core.Expand.sz C := by unfold Core.Expand.sz; omega
  have hnT : nT C ≤ Core.Expand.sz C := by unfold Core.Expand.sz; omega
  have hnB : nB C ≤ Core.Expand.sz C := (nB_le (C := C)).trans hnT
  have hnS : nS C ≤ 4 * Core.Expand.sz C := by rw [nS_eq]; omega
  have hfix : (fixedRows C).length ≤ 10 * Core.Expand.sz C := by
    have h1 : (fixedRows C).length ≤ nR C := by
      simp [nR, rows]
    have h2 := nR_add_one_le (C := C)
    omega
  have hhalv : (Sys.halvAll C k).length = 4 * k * nO C := by
    simp only [Sys.halvAll, List.length_flatMap, List.length_append, Sys.halvRaw,
      List.length_cons, List.length_nil, List.map_const', List.sum_replicate,
      List.length_range, smul_eq_mul]
    ring
  have hord : Sys.nOrd C k = (fixedRows C).length + 4 * k * nO C := by
    simp [Sys.nOrd, Sys.ordRaw, hhalv]
  have htests : (Sys.tests C k).length = 2 * nB C + (fixedRows C).length + 4 * k * nO C + 2 * nO C := by
    rw [Sys.length_tests, hord]; ring
  have hsig : Sys.nSig C k = nS C + (2 * k + 1) * nO C := rfl
  unfold mOf
  rw [htests, hsig]
  have hko : k * nO C ≤ k * Core.Expand.sz C := Nat.mul_le_mul_left k hnO
  nlinarith

private theorem twelve_mOf_le (C : Core.Instance) :
    12 * mOf C (kOf C) + 6 ≤ 2 ^ 21 * (Core.Expand.sz C) ^ 4 := by
  set s := Core.Expand.sz C
  have hs1 : 1 ≤ s := by unfold s Core.Expand.sz; omega
  have hs3 : 1 ≤ s ^ 3 := Nat.one_le_pow _ _ hs1
  have hs4 : 1 ≤ s ^ 4 := Nat.one_le_pow _ _ hs1
  have hk : kOf C ≤ 22000 * s ^ 3 := by
    unfold kOf
    nlinarith
  have hm := mOf_le C (kOf C)
  have hm2 : (21 + 6 * kOf C) * s ≤ 132021 * s ^ 4 := by
    have : 21 + 6 * kOf C ≤ 132021 * s ^ 3 := by nlinarith
    calc (21 + 6 * kOf C) * s ≤ (132021 * s ^ 3) * s := Nat.mul_le_mul_right s this
      _ = 132021 * s ^ 4 := by ring
  nlinarith

private theorem thousand_mul_le_two_pow : ∀ t : ℕ, 15 ≤ t → 1000 * (t + 1) ≤ 2 ^ t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    omega

def qC0 : ℕ := 1

def qC1 : ℕ := 15000

def qOf (I : ALS.Instance) : ℕ := qC0 * alsSz I + qC1

def coreOf (I : ALS.Instance) : Core.Instance :=
  Core.toCore I (List.replicate (I.2.2.1.length + 1) ((1 / 2 : ℚ) ^ qOf I))

/-- **Parameter condition**: `qOf I ≥ 4` and the geometric angle exponent bound holds for
`coreOf I`. -/
theorem qOf_ge (I : ALS.Instance) :
    4 ≤ qOf I ∧
      let C := Core.toCore I (List.replicate (I.2.2.1.length + 1) ((1 / 2 : ℚ) ^ qOf I))
      33 * (Nat.log 2 (12 * (Core.Expand.nO C +
        (Sys.tests C (2 * 10 ^ 4 * (Core.Expand.sz C) ^ 3 + 2000)).length +
        Sys.nSig C (2 * 10 ^ 4 * (Core.Expand.sz C) ^ 3 + 2000) + 1) + 6) + 1) + 340 ≤ qOf I := by
  have hq_eq : qOf I = alsSz I + 15000 := by
    rw [qOf, show qC0 = 1 from rfl, show qC1 = 15000 from rfl, one_mul]
  set q := qOf I
  have hq15 : 15000 ≤ q := by omega
  have hq4 : 4 ≤ q := by omega
  have hSq0 : alsSz I + q ≤ 2 * q := by omega
  refine ⟨hq4, ?_⟩
  set C := Core.toCore I (List.replicate (I.2.2.1.length + 1) ((1 / 2 : ℚ) ^ q))
  set M := 12 * mOf C (kOf C) + 6
  change 33 * natBitLen M + 340 ≤ q
  have hsz : Core.Expand.sz C ≤ 2 ^ 19 * (alsSz I + q) ^ 5 := sz_toCore_le I hq4
  have hsz2 : Core.Expand.sz C ≤ 2 ^ 24 * q ^ 5 := by
    calc Core.Expand.sz C ≤ 2 ^ 19 * (alsSz I + q) ^ 5 := hsz
      _ ≤ 2 ^ 19 * (2 * q) ^ 5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hSq0 5)
      _ = 2 ^ 24 * q ^ 5 := by ring
  have hM : M ≤ 2 ^ 117 * q ^ 20 := by
    calc M ≤ 2 ^ 21 * (Core.Expand.sz C) ^ 4 := twelve_mOf_le C
      _ ≤ 2 ^ 21 * (2 ^ 24 * q ^ 5) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsz2 4)
      _ = 2 ^ 117 * q ^ 20 := by ring
  set t := q / 1000
  have ht15 : 15 ≤ t := by omega
  have hqt : q < 2 ^ t := by
    have h1 : q < 1000 * (t + 1) := by omega
    exact h1.trans_le (thousand_mul_le_two_pow t ht15)
  have hq20 : q ^ 20 < 2 ^ (20 * t) := by
    calc q ^ 20 < (2 ^ t) ^ 20 := Nat.pow_lt_pow_left hqt (by norm_num)
      _ = 2 ^ (20 * t) := by rw [← pow_mul, mul_comm]
  have hM_lt : M < 2 ^ (117 + 20 * t) := by
    calc M ≤ 2 ^ 117 * q ^ 20 := hM
      _ < 2 ^ 117 * 2 ^ (20 * t) := Nat.mul_lt_mul_of_pos_left hq20 (by positivity)
      _ = 2 ^ (117 + 20 * t) := by rw [← pow_add]
  have hbl : natBitLen M ≤ 117 + 20 * t := bl_le_of_lt hM_lt (by omega)
  omega

/-! ## Basic properties of `coreOf` -/

theorem coreOf_WF (I : ALS.Instance) : Core.WF (coreOf I) :=
  Core.toCore_WF I _
    (fun s hs => by rw [List.eq_of_mem_replicate hs]; exact pow_half_bounds (qOf_ge I).1)
    List.length_replicate

theorem coreOf_angles (I : ALS.Instance) :
    ∀ o ∈ (coreOf I).2.1, o.2.2 = (1 / 2 : ℚ) ^ qOf I := by
  intro o ho
  have hmem : o.2.2 ∈ (coreOf I).2.1.map (fun o => o.2.2) := List.mem_map_of_mem ho
  rw [coreOf, Core.toCore_angles I _ List.length_replicate] at hmem
  exact List.eq_of_mem_replicate hmem

theorem coreOf_correct (I : ALS.Instance) : ALS.yes I ↔ Core.yes (coreOf I) :=
  Core.toCore_correct I _
    (fun s hs => by rw [List.eq_of_mem_replicate hs]; exact pow_half_bounds (qOf_ge I).1)
    List.length_replicate

end Hull.Per.CoreSize
