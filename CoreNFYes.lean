import CoreNF

/-!
# The normal-form compiler preserves the answer

`nf_yes`: a general core and its compiled core `nf G` have the same answer, provided the outputs
are nonnegative on the solutions of the tests. A solution of `nf G` restricts to a solution of `G`
(the halving chains and the chains of partial sums force the exact values); a solution of `G`
extends to `nf G` by the values `s / 2^j` and the partial sums of the atoms, all in `[-1, 1]`.
-/

namespace Hull.Core.NF

open ConnLean

/-! ## Values -/

/-- The value of a source: the constant one or a variable. -/
noncomputable def srcVal (z : ℕ → ℝ) (β : ℕ → Bool) : Option Var → ℝ
  | none => 1
  | some w => val z β w

/-- The value `± s / 2^j` of an atom. -/
noncomputable def av (z : ℕ → ℝ) (β : ℕ → Bool) (a : Atom) : ℝ :=
  (a.1 : ℝ) * srcVal z β a.2.1 / 2 ^ a.2.2

/-- The left-hand side `∑ (c/2) w` of a list of terms in half units. -/
noncomputable def lhs (l : List (Var × ℤ)) (z : ℕ → ℝ) (β : ℕ → Bool) : ℝ :=
  (l.map fun t => ((t.2 : ℝ) / 2) * val z β t.1).sum

@[simp] theorem lhs_nil (z : ℕ → ℝ) (β : ℕ → Bool) : lhs [] z β = 0 := rfl

@[simp] theorem lhs_cons (w : Var) (c : ℤ) (l : List (Var × ℤ)) (z : ℕ → ℝ) (β : ℕ → Bool) :
    lhs ((w, c) :: l) z β = (c : ℝ) / 2 * val z β w + lhs l z β := by
  simp [lhs]

@[simp] theorem val_re (z : ℕ → ℝ) (β : ℕ → Bool) (k : ℕ) : val z β (.re k) = z k := rfl

theorem evalT_eq (l : List (Var × ℤ)) (c : ℤ) (z : ℕ → ℝ) (β : ℕ → Bool) :
    evalT (l, c) z β = lhs l z β + (c : ℝ) / 2 := rfl

theorem eqT_iff (l : List (Var × ℤ)) (z : ℕ → ℝ) (β : ℕ → Bool) :
    (∀ T ∈ eqT l, evalT T z β ≤ 0) ↔ lhs l z β = 0 := by
  have e : lhs (l.map fun t => (t.1, -t.2)) z β = -lhs l z β := by
    have f : (fun t : Var × ℤ => (((-t.2 : ℤ) : ℝ) / 2) * val z β t.1) =
        fun t => -1 * (((t.2 : ℝ) / 2) * val z β t.1) := by
      funext t; push_cast; ring
    simp only [lhs, List.map_map, Function.comp_def]
    rw [f, List.sum_map_mul_left]
    ring
  simp only [eqT, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    evalT_eq, e]
  constructor
  · rintro ⟨h1, h2⟩; push_cast at h1 h2; linarith
  · intro h; rw [h]; norm_num

theorem srcVal_abs {z : ℕ → ℝ} (hz : ∀ k, |z k| ≤ 1) (β : ℕ → Bool) (s : Option Var) :
    |srcVal z β s| ≤ 1 := by
  rcases s with _ | (k | j)
  · simp [srcVal]
  · exact hz k
  · simp only [srcVal, val]; split_ifs <;> simp

theorem val_img (z : ℕ → ℝ) (β : ℕ → Bool) (w : Var) :
    val z β (img w) = val (fun k => z (2 * k)) β w := by
  cases w <;> rfl

/-! ## Sums of atoms -/

theorem digits_sum : ∀ N p : ℕ, ((digits N p).map fun j => ((2 : ℝ) ^ j)⁻¹).sum = N / 2 ^ p
  | N, 0 => by simp [digits]
  | N, p + 1 => by
    rw [digits, List.map_append, List.sum_append, digits_sum (N / 2) p]
    have hN : (N : ℝ) = (N % 2 : ℕ) + 2 * (N / 2 : ℕ) := by exact_mod_cast (Nat.mod_add_div N 2).symm
    rw [hN]
    rcases Nat.mod_two_eq_zero_or_one N with h | h
    · rw [if_neg (by omega), h]
      simp only [List.map_nil, List.sum_nil, Nat.cast_zero, pow_succ]
      field_simp
      ring
    · rw [if_pos h, h]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.cast_one, pow_succ]
      field_simp
      ring

theorem den_pos (T : Lin) : 0 < den T := by
  refine List.prod_pos_iff_forall_pos_nat.2 ?_
  intro a ha
  obtain ⟨c, _, rfl⟩ := List.mem_map.1 ha
  exact c.den_pos

theorem den_dvd_const (T : Lin) : T.2.den ∣ den T :=
  List.dvd_prod (List.mem_map.2 ⟨T.2, by simp, rfl⟩)

theorem den_dvd_term {T : Lin} {u : Var × ℚ} (hu : u ∈ T.1) : u.2.den ∣ den T :=
  List.dvd_prod (List.mem_map.2 ⟨u.2, List.mem_cons_of_mem _ (List.mem_map.2 ⟨u, hu, rfl⟩), rfl⟩)

theorem numer_cast {L : ℕ} {c : ℚ} (h : c.den ∣ L) : ((numer L c : ℤ) : ℝ) = (c : ℝ) * L := by
  obtain ⟨m, rfl⟩ := h
  have e : ((numer (c.den * m) c : ℤ) : ℚ) = c * ((c.den * m : ℕ) : ℚ) := by
    unfold numer
    rw [Nat.mul_div_cancel_left _ c.den_pos]
    push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  exact_mod_cast e

theorem sgn_mul_natAbs (N : ℤ) : (sgn N : ℝ) * (N.natAbs : ℝ) = N := by
  rw [← abs_intCast_real]
  unfold sgn
  split_ifs with h
  · have : (N : ℝ) < 0 := by exact_mod_cast h
    rw [abs_of_neg this]; push_cast; ring
  · have : (0 : ℝ) ≤ N := by exact_mod_cast not_lt.1 h
    rw [abs_of_nonneg this]; push_cast; ring

theorem termAtoms_sum (z : ℕ → ℝ) (β : ℕ → Bool) (L p : ℕ) (s : Option Var) (c : ℚ) :
    ((termAtoms L p s c).map (av z β)).sum = (numer L c : ℝ) * srcVal z β s / 2 ^ p := by
  have f : (fun j : ℕ => av z β (sgn (numer L c), s, j)) =
      fun j => ((sgn (numer L c) : ℝ) * srcVal z β s) * ((2 : ℝ) ^ j)⁻¹ := by
    funext j; simp only [av]; ring
  simp only [termAtoms, List.map_map, Function.comp_def]
  rw [f, List.sum_map_mul_left, digits_sum, ← sgn_mul_natAbs (numer L c)]
  ring

theorem termAtoms_weight (L p : ℕ) (s : Option Var) (c : ℚ) :
    ((termAtoms L p s c).map fun a => ((2 : ℝ) ^ a.2.2)⁻¹).sum = (numer L c).natAbs / 2 ^ p := by
  simp only [termAtoms, List.map_map, Function.comp_def]
  exact digits_sum _ _

theorem terms_sum (z : ℕ → ℝ) (β : ℕ → Bool) (L p : ℕ) :
    ∀ l : List (Var × ℚ), (∀ u ∈ l, u.2.den ∣ L) →
      ((l.flatMap fun u => termAtoms L p (some u.1) u.2).map (av z β)).sum =
        L / 2 ^ p * (l.map fun t => (t.2 : ℝ) * val z β t.1).sum
  | [], _ => by simp
  | u :: l, h => by
    rw [List.flatMap_cons, List.map_append, List.sum_append, termAtoms_sum,
      terms_sum z β L p l (fun v hv => h v (by simp [hv])), numer_cast (h u (by simp))]
    simp only [srcVal, List.map_cons, List.sum_cons]
    ring

theorem terms_weight (L p : ℕ) (l : List (Var × ℚ)) :
    ((l.flatMap fun u => termAtoms L p (some u.1) u.2).map fun a => ((2 : ℝ) ^ a.2.2)⁻¹).sum =
      ((l.map fun u => (numer L u.2).natAbs).sum : ℕ) / 2 ^ p := by
  induction l with
  | nil => simp
  | cons u l ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, termAtoms_weight, ih]
    simp only [List.map_cons, List.sum_cons]
    push_cast
    ring

/-- The atoms of a test add up to the test, scaled by `L / 2^p`. -/
theorem atoms_sum (z : ℕ → ℝ) (β : ℕ → Bool) (T : Lin) :
    ((atoms T).map (av z β)).sum = den T / 2 ^ depth T * evalL T z β := by
  rw [atoms, List.map_append, List.sum_append, terms_sum z β _ _ T.1 (fun u hu => den_dvd_term hu),
    termAtoms_sum, numer_cast (den_dvd_const T)]
  simp only [srcVal, evalL]
  ring

theorem atoms_weight (T : Lin) :
    ((atoms T).map fun a => ((2 : ℝ) ^ a.2.2)⁻¹).sum < 1 := by
  rw [atoms, List.map_append, List.sum_append, terms_weight, termAtoms_weight, ← add_div]
  have hm : mass T < 2 ^ depth T := Nat.lt_pow_succ_log_self (by norm_num) _
  have hm' : (mass T : ℝ) < 2 ^ depth T := by exact_mod_cast hm
  rw [div_lt_one (by positivity)]
  unfold mass at hm'
  push_cast at hm' ⊢
  exact hm'

/-! ## Soundness: a solution of `nf G` gives a solution of `G` -/

theorem halving_sound {z : ℕ → ℝ} {β : ℕ → Bool} {s : Option Var} {p : ℕ}
    (h : ∀ T ∈ halving s p, evalT T z β ≤ 0) :
    ∀ j ≤ p, val z β (hv s j) = val z β (hv s 0) / 2 ^ j
  | 0, _ => by simp
  | j + 1, hj => by
    have ih := halving_sound h j (by omega)
    have e := (eqT_iff _ z β).1 (fun T hT => h T (by
      simp only [halving, List.mem_flatMap, List.mem_range]; exact ⟨j, by omega, hT⟩))
    simp only [lhs_cons, lhs_nil] at e
    rw [pow_succ, ← div_div, ← ih]
    push_cast at e
    linarith

theorem chain_sound {z : ℕ → ℝ} {β : ℕ → Bool} {t : ℕ} :
    ∀ (as : List Atom) (k : ℕ), (∀ T ∈ chain t k as, evalT T z β ≤ 0) →
      (as.map fun a => (a.1 : ℝ) * val z β (hv a.2.1 a.2.2)).sum + z (sIdx t k) ≤ 0
  | [], k, h => by
    have := h ([(.re (sIdx t k), 2)], 0) (by simp [chain])
    simp only [evalT_eq, lhs_cons, lhs_nil, val_re] at this
    simp only [List.map_nil, List.sum_nil]
    push_cast at this
    linarith
  | a :: as, k, h => by
    have e := (eqT_iff _ z β).1 (fun T hT => h T (by
      simp only [chain, List.mem_append]; exact Or.inl hT))
    have ih := chain_sound as (k + 1) (fun T hT => h T (by
      simp only [chain, List.mem_append]; exact Or.inr hT))
    simp only [lhs_cons, lhs_nil, val_re] at e
    simp only [List.map_cons, List.sum_cons]
    push_cast at e
    linarith

theorem compile_sound {z : ℕ → ℝ} {β : ℕ → Bool} {t : ℕ} {T : Lin}
    (h : ∀ T' ∈ compile t T, evalT T' z β ≤ 0) (h1 : z 1 = 1) :
    evalL T (fun k => z (2 * k)) β ≤ 0 := by
  have h0 : z (sIdx t 0) = 0 := by
    have e := (eqT_iff [(.re (sIdx t 0), 2)] z β).1 (fun T' hT' => h T' (by
      simp only [compile, List.mem_append]; exact Or.inl (Or.inl (Or.inl hT'))))
    simp only [lhs_cons, lhs_nil, val_re] at e
    push_cast at e
    linarith
  have hc := chain_sound (t := t) (atoms T) 0 (fun T' hT' => h T' (by
    simp only [compile, List.mem_append]; exact Or.inr hT'))
  have hH : ∀ a ∈ atoms T,
      (a.1 : ℝ) * val z β (hv a.2.1 a.2.2) = av (fun k => z (2 * k)) β a := by
    intro a ha
    obtain ⟨_, hj, hs⟩ := mem_atoms ha
    have key : ∀ s : Option Var, (∀ T' ∈ halving s (depth T), evalT T' z β ≤ 0) →
        a.2.1 = s → (a.1 : ℝ) * val z β (hv a.2.1 a.2.2) = av (fun k => z (2 * k)) β a := by
      rintro s hs rfl
      rw [halving_sound hs _ hj, av]
      rcases a with ⟨_, _ | w, _⟩
      · simp [hv, oneVar, val, h1, srcVal]; ring
      · simp only [hv, Option.elim, val_img, srcVal]; ring
    rcases hs with hs | ⟨u, hu, hs⟩
    · exact key none (fun T' hT' => h T' (by
        simp only [compile, List.mem_append]; exact Or.inl (Or.inr hT'))) hs
    · exact key (some u.1) (fun T' hT' => h T' (by
        simp only [compile, List.mem_append, List.mem_flatMap]
        exact Or.inl (Or.inl (Or.inr ⟨u, hu, hT'⟩)))) hs
  rw [List.map_congr_left hH, atoms_sum, h0, add_zero] at hc
  have hp : (0 : ℝ) < den T / 2 ^ depth T := by
    have := den_pos T
    positivity
  nlinarith

theorem clipSum_outImg (O : List Out) (z : ℕ → ℝ) :
    clipSum (O.map outImg) z = clipSum O (fun k => z (2 * k)) := by
  simp [clipSum, outImg, Function.comp_def]

theorem nf_sound (G : Gen) : Core.yes (nf G) → Gen.yes G := by
  rintro ⟨z, hz, β, hT, hc⟩
  have h1 : z 1 = 1 := by
    have := hT oneTest (by simp [nf])
    simp only [oneTest, evalT_eq, lhs_cons, lhs_nil, oneVar, val_re] at this
    have := (abs_le.1 (hz 1)).2
    push_cast at *
    linarith
  refine ⟨fun k => z (2 * k), fun k => hz _, β, ?_, ?_⟩
  · intro T hT'
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 hT'
    refine compile_sound (t := t) (fun T' h' => hT T' ?_) h1
    simp only [nf, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range]
    refine Or.inl (Or.inr ⟨t, ht, ?_⟩)
    rwa [List.getD_eq_getElem _ _ ht]
  · have e := clipSum_outImg G.2.1 z
    simp only [nf] at hc
    rw [e] at hc
    exact hc

/-! ## Completeness: a solution of `G` extends to a solution of `nf G` -/

/-- The partial sum of the first `k` atoms. -/
noncomputable def psum (z : ℕ → ℝ) (β : ℕ → Bool) (l : List Atom) (k : ℕ) : ℝ :=
  ((l.take k).map (av z β)).sum

/-- The extension of a solution of `G` to the fresh variables of `nf G`. -/
noncomputable def ext (G : Gen) (z : ℕ → ℝ) (β : ℕ → Bool) (n : ℕ) : ℝ :=
  if n % 2 = 0 then z (n / 2)
  else if n / 2 = 0 then 1
  else if n / 2 % 3 = 1 then
    srcVal z β (sdecode (n / 2 / 3).unpair.1) / 2 ^ ((n / 2 / 3).unpair.2 + 1)
  else if n / 2 % 3 = 2 then
    psum z β (atoms (G.1.getD (n / 2 / 3).unpair.1 ([], 0))) (n / 2 / 3).unpair.2
  else 0

theorem ext_even (G : Gen) (z : ℕ → ℝ) (β : ℕ → Bool) (k : ℕ) : ext G z β (2 * k) = z k := by
  simp only [ext]
  rw [if_pos (by omega)]
  congr 1
  omega

theorem ext_one (G : Gen) (z : ℕ → ℝ) (β : ℕ → Bool) : ext G z β 1 = 1 := by
  simp [ext]

theorem ext_h (G : Gen) (z : ℕ → ℝ) (β : ℕ → Bool) (s : Option Var) (j : ℕ) :
    ext G z β (hIdx s j) = srcVal z β s / 2 ^ (j + 1) := by
  have h2 : hIdx s j / 2 = 3 * Nat.pair (scode s) j + 1 := by unfold hIdx; omega
  have h3 : (3 * Nat.pair (scode s) j + 1) / 3 = Nat.pair (scode s) j := by omega
  simp only [ext]
  rw [if_neg (by unfold hIdx; omega), h2, if_neg (by omega), if_pos (by omega), h3,
    Nat.unpair_pair, sdecode_scode]

theorem ext_s (G : Gen) (z : ℕ → ℝ) (β : ℕ → Bool) (t k : ℕ) :
    ext G z β (sIdx t k) = psum z β (atoms (G.1.getD t ([], 0))) k := by
  have h2 : sIdx t k / 2 = 3 * Nat.pair t k + 2 := by unfold sIdx; omega
  have h3 : (3 * Nat.pair t k + 2) / 3 = Nat.pair t k := by omega
  simp only [ext]
  rw [if_neg (by unfold sIdx; omega), h2, if_neg (by omega), if_neg (by omega), if_pos (by omega),
    h3, Nat.unpair_pair]

theorem val_ext_hv (G : Gen) (z : ℕ → ℝ) (β : ℕ → Bool) (s : Option Var) :
    ∀ j, val (ext G z β) β (hv s j) = srcVal z β s / 2 ^ j
  | 0 => by
    rcases s with _ | w
    · simp [hv, oneVar, val, ext_one, srcVal]
    · simp only [hv, Option.elim, val_img, ext_even, srcVal]
      simp
  | j + 1 => by simp only [hv, val, ext_h]

theorem psum_le (z : ℕ → ℝ) (hz : ∀ k, |z k| ≤ 1) (β : ℕ → Bool) (T : Lin) (k : ℕ) :
    |psum z β (atoms T) k| ≤ 1 := by
  have hb : ∀ a ∈ atoms T, |av z β a| ≤ ((2 : ℝ) ^ a.2.2)⁻¹ := by
    intro a ha
    rcases (mem_atoms ha).1 with h | h <;>
    · simp only [av, h, abs_div, abs_mul, abs_pow]
      have := srcVal_abs hz β a.2.1
      rw [div_le_iff₀ (by positivity)]
      norm_num
      field_simp
      linarith
  have hw := atoms_weight T
  unfold psum
  calc |((List.take k (atoms T)).map (av z β)).sum|
      ≤ (((List.take k (atoms T)).map (av z β)).map abs).sum := list_abs_sum_le _
    _ ≤ ((List.take k (atoms T)).map fun a => ((2 : ℝ) ^ a.2.2)⁻¹).sum := by
      rw [List.map_map]
      exact List.sum_le_sum (fun a ha => hb a (List.mem_of_mem_take ha))
    _ ≤ ((atoms T).map fun a => ((2 : ℝ) ^ a.2.2)⁻¹).sum := by
      conv_rhs => rw [← List.take_append_drop k (atoms T)]
      rw [List.map_append, List.sum_append]
      have : 0 ≤ ((List.drop k (atoms T)).map fun a => ((2 : ℝ) ^ a.2.2)⁻¹).sum :=
        List.sum_nonneg (by simp only [List.mem_map]; rintro _ ⟨a, _, rfl⟩; positivity)
      linarith
    _ ≤ 1 := hw.le

theorem ext_box (G : Gen) {z : ℕ → ℝ} (hz : ∀ k, |z k| ≤ 1) (β : ℕ → Bool) (n : ℕ) :
    |ext G z β n| ≤ 1 := by
  unfold ext
  split_ifs
  · exact hz _
  · simp
  · rw [abs_div, abs_pow, abs_two, div_le_one (by positivity)]
    exact (srcVal_abs hz β _).trans (one_le_pow₀ (by norm_num))
  · exact psum_le z hz β _ _
  · simp

theorem psum_succ (z : ℕ → ℝ) (β : ℕ → Bool) {l as : List Atom} {k : ℕ} {a : Atom}
    (h : l.drop k = a :: as) : psum z β l (k + 1) = psum z β l k + av z β a := by
  have hk : l[k]? = some a := by rw [← List.head?_drop, h]; rfl
  simp only [psum, List.take_add_one, hk, Option.toList_some, List.map_append, List.sum_append,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

theorem chain_complete {zc : ℕ → ℝ} {β : ℕ → Bool} {t : ℕ} {z : ℕ → ℝ} {l : List Atom}
    (hl : (l.map (av z β)).sum ≤ 0) (hS : ∀ k, zc (sIdx t k) = psum z β l k)
    (hH : ∀ a ∈ l, (a.1 : ℝ) * val zc β (hv a.2.1 a.2.2) = av z β a) :
    ∀ (as : List Atom) (k : ℕ), l.drop k = as → ∀ T ∈ chain t k as, evalT T zc β ≤ 0
  | [], k, h => by
    have e : psum z β l k = (l.map (av z β)).sum := by
      rw [psum, List.take_of_length_le (List.drop_eq_nil_iff.1 h)]
    simp only [chain, List.mem_cons, List.not_mem_nil, or_false, forall_eq, evalT_eq, lhs_cons,
      lhs_nil, val_re, hS, e]
    push_cast
    linarith
  | a :: as, k, h => by
    have ha : a ∈ l := List.mem_of_mem_drop (h ▸ List.mem_cons_self)
    have hd : l.drop (k + 1) = as := by rw [← List.drop_drop, h]; rfl
    intro T hT
    simp only [chain, List.mem_append] at hT
    rcases hT with hT | hT
    · refine (eqT_iff _ zc β).2 ?_ T hT
      simp only [lhs_cons, lhs_nil, val_re, hS, psum_succ z β h]
      have := hH a ha
      push_cast
      linarith
    · exact chain_complete hl hS hH as (k + 1) hd T hT

theorem compile_complete (G : Gen) {z : ℕ → ℝ} {β : ℕ → Bool} {t : ℕ}
    (hT : evalL (G.1.getD t ([], 0)) z β ≤ 0) :
    ∀ T' ∈ compile t (G.1.getD t ([], 0)), evalT T' (ext G z β) β ≤ 0 := by
  set T := G.1.getD t ([], 0) with hTdef
  have hhalf : ∀ s p, ∀ T' ∈ halving s p, evalT T' (ext G z β) β ≤ 0 := by
    intro s p T' hT'
    simp only [halving, List.mem_flatMap, List.mem_range] at hT'
    obtain ⟨j, _, hT'⟩ := hT'
    refine (eqT_iff _ _ β).2 ?_ T' hT'
    simp only [lhs_cons, lhs_nil, val_ext_hv, pow_succ]
    field_simp
    ring
  intro T' hT'
  simp only [compile, List.mem_append, List.mem_flatMap] at hT'
  rcases hT' with ((h | ⟨u, _, h⟩) | h) | h
  · refine (eqT_iff _ _ β).2 ?_ T' h
    simp [ext_s, psum]
  · exact hhalf _ _ T' h
  · exact hhalf _ _ T' h
  · have hsum : ((atoms T).map (av z β)).sum ≤ 0 := by
      rw [atoms_sum]
      have := den_pos T
      have : (0 : ℝ) ≤ den T / 2 ^ depth T := by positivity
      nlinarith
    refine chain_complete hsum (fun k => ext_s G z β t k) ?_ (atoms T) 0 rfl T' h
    intro a _
    rw [val_ext_hv, av]
    ring

theorem nf_complete (G : Gen)
    (hout : ∀ o ∈ G.2.1, ∀ z β, (∀ T ∈ G.1, evalL T z β ≤ 0) → 0 ≤ z o.1 ∧ 0 ≤ z o.2.1) :
    Gen.yes G → Core.yes (nf G) := by
  rintro ⟨z, hz, β, hT, hc⟩
  refine ⟨ext G z β, ext_box G hz β, β, ?_, ?_⟩
  · intro T hT'
    simp only [nf, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range] at hT'
    rcases hT' with (rfl | ⟨t, ht, hT'⟩) | ⟨o, ho, hT'⟩
    · simp [oneTest, evalT_eq, oneVar, ext_one]
    · exact compile_complete G (hT _ (by rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht))
        T hT'
    · have h := hout o ho z β hT
      simp only [outTests, List.mem_cons, List.not_mem_nil, or_false] at hT'
      rcases hT' with rfl | rfl <;>
      · simp only [evalT_eq, lhs_cons, lhs_nil, val_re, ext_even]
        push_cast
        linarith [h.1, h.2]
  · simp only [nf]
    rw [clipSum_outImg]
    simpa only [ext_even] using hc

/-- **The compiler preserves the answer.** -/
theorem nf_yes (G : Gen)
    (hout : ∀ o ∈ G.2.1, ∀ z β, (∀ T ∈ G.1, evalL T z β ≤ 0) → 0 ≤ z o.1 ∧ 0 ≤ z o.2.1) :
    Core.yes (nf G) ↔ Gen.yes G :=
  ⟨nf_sound G, nf_complete G hout⟩

end Hull.Core.NF
