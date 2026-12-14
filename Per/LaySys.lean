import Per.LayLam
import CoreExpHof

/-!
# The geometric system of a core instance

From a core instance `C` (`Core.lean`) and its expansion `Σ'` (`CoreExp.lean`) we build the
geometric system `GSys` that the perimeter grid computes (`PERIM-C.md` §1–2):

* signals: the signals of `Σ'`, then for each output `p` the halving signals of `X_p`, a join
  signal `z_p`, and the halving signals of `Y_p` (`k ≥ 1` halvings each);
* tests: first the bit tests (two per bit, scale `16`, plug slots `0` and `1`), then the
  *ordinary* tests (the rows of `Σ'` without the bits, then the halving equations), ordinary test
  `i` with its own scale `γo i ∈ (16, 24)`, then the two join tests `z = c_v v - c_u u` of each
  output (scale `1024`);
* cuts: one per output, on the last halving signals `u`, `v` of `X_p`, `Y_p` and on `z_p`.

Every term carries the code of its step factor (`TCode`); the codes are chosen so that a
designated junction is determined by its signal and code (`own`).
-/

namespace Hull.Per

open Hull.Core Hull.Core.Expand

namespace Sys

variable (C : Instance) (k : ℕ)

/-! ## Signals -/

/-- The first signal of the halving block of output `p`. -/
def hb (p : ℕ) : ℕ := nS C + (2 * k + 1) * p

/-- The `i`-th halving signal of `X_p` (`i = 0` is the copy of `X_p` in `Σ'`). -/
def hX (p i : ℕ) : ℕ := if i = 0 then xSig C p else hb C k p + (i - 1)

/-- The join signal of output `p`. -/
def zS (p : ℕ) : ℕ := hb C k p + k

/-- The `i`-th halving signal of `Y_p`. -/
def hY (p i : ℕ) : ℕ := if i = 0 then ySig C p else hb C k p + k + i

/-- The number of signals. -/
def nSig : ℕ := nS C + (2 * k + 1) * nO C

/-! ## Tests -/

/-- A test without scale and codes: terms and constant. -/
abbrev Raw := List (ℕ × ℚ) × ℚ

/-- The test of a row of `Σ'`, its terms sorted by signal. -/
def rowRaw (r : Row) : Raw := (r.coef.mergeSort (fun x y => decide (x.1 ≤ y.1)), r.cst)

/-- The two tests of a halving equation `2 s' = s`. -/
def halvRaw (s s' : ℕ) : List Raw := [([(s, -1), (s', 2)], 0), ([(s, 1), (s', -2)], 0)]

/-- The halving tests. -/
def halvAll : List Raw :=
  (List.range (nO C)).flatMap fun p => (List.range k).flatMap fun i =>
    halvRaw (hX C k p i) (hX C k p (i + 1)) ++ halvRaw (hY C k p i) (hY C k p (i + 1))

/-- The ordinary tests: the rows of `Σ'` that do not depend on the bits, then the halvings. -/
def ordRaw : List Raw := (fixedRows C).map rowRaw ++ halvAll C k

/-- The number of ordinary tests. -/
def nOrd : ℕ := (ordRaw C k).length

/-- The bound of the code indices. -/
def nC : ℕ := nOrd C k + nO C

/-- The exponent of the factor `κ = 2^e / 4`. -/
def ecode (κ : ℚ) : Fin 4 := if κ = 1 / 4 then 0 else if κ = 1 / 2 then 1 else if κ = 1 then 2 else 3

/-- The scale of ordinary test `i`. -/
def γo (n i : ℕ) : ℚ := 16 * (1 + ((i + 1 : ℕ) : ℚ) / (2 * (n + 1)))

/-- Ordinary test `i`. -/
def ordTest (n i : ℕ) (R : Raw) : GTest :=
  ⟨R.1.map fun t => (t.1, t.2, .ord (ecode (GSys.kap t.2)) (i + 1)), R.2, γo n i, none⟩

/-- The bit tests of bit `b`: `B - u ≤ 0` in slot `0` and `u - 1 + (1 - B) ≤ 0` in slot `1`. -/
def bitT (b e : ℕ) : GTest :=
  if e = 0 then ⟨[(bBase C + b, -1, .ord 2 0)], 0, 16, some (b, 0)⟩
  else ⟨[(bBase C + b, 1, .ord 1 0)], -1, 16, some (b, 1)⟩

/-- The join tests of output `p`: `c_u u + z - c_v v ≤ 0` (`e = 0`) and its negation. -/
def joinT (n p e : ℕ) : GTest :=
  if e = 0 then
    ⟨[(hX C k p k, ccu n p, .jn 0 (2 * p)), (zS C k p, 1, .jz 0),
      (hY C k p k, -ccv n p, .jn 1 (2 * p + 1))], 0, 1024, none⟩
  else
    ⟨[(hX C k p k, -ccu n p, .jn 1 (2 * p)), (zS C k p, -1, .jz 1),
      (hY C k p k, ccv n p, .jn 0 (2 * p + 1))], 0, 1024, none⟩

/-- All tests. -/
def tests : List GTest :=
  (List.range (2 * nB C)).map (fun i => bitT C (i / 2) (i % 2)) ++
    ((ordRaw C k).mapIdx fun i R => ordTest (nC C k) i R) ++
    (List.range (2 * nO C)).map (fun i => joinT C k (nC C k) (i / 2) (i % 2))

/-- The cuts. -/
def cuts : List GCut := (List.range (nO C)).map fun p => ⟨hX C k p k, zS C k p, hY C k p k⟩

/-- **The geometric system of `C`** with `k` halvings, angle parameter `σ` and amplitude spacing
`αη`. -/
def sys (σ αη : ℚ) : GSys where
  nS := nSig C k
  α a := 1 / 4 + αη * a
  σ := σ
  n := nC C k
  cuts := cuts C k
  tests := tests C k
  nBit := nB C
  γbit := 16

/-! ## Signals: bounds and order -/

theorem xSig_lt {p : ℕ} (hp : p < nO C) : xSig C p < nS C := by
  rw [nS_eq]; unfold xSig; omega

theorem ySig_lt {p : ℕ} (hp : p < nO C) : ySig C p < nS C := by
  rw [nS_eq]; unfold ySig; omega

theorem hb_add_lt {p i : ℕ} (hp : p < nO C) (hi : i < 2 * k + 1) : hb C k p + i < nSig C k := by
  unfold hb nSig
  have : (2 * k + 1) * p + i < (2 * k + 1) * nO C := by
    have : (2 * k + 1) * (p + 1) ≤ (2 * k + 1) * nO C := Nat.mul_le_mul_left _ hp
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  omega

theorem nS_le_nSig : nS C ≤ nSig C k := by unfold nSig; omega

theorem hX_lt {p i : ℕ} (hp : p < nO C) (hi : i ≤ k) : hX C k p i < nSig C k := by
  unfold hX
  split_ifs with h
  · exact (xSig_lt C hp).trans_le (nS_le_nSig C k)
  · have := hb_add_lt C k hp (i := i - 1) (by omega); omega

theorem hY_lt {p i : ℕ} (hp : p < nO C) (hi : i ≤ k) : hY C k p i < nSig C k := by
  unfold hY
  split_ifs with h
  · exact (ySig_lt C hp).trans_le (nS_le_nSig C k)
  · have := hb_add_lt C k hp (i := k + i) (by omega); omega

theorem zS_lt {p : ℕ} (hp : p < nO C) : zS C k p < nSig C k := hb_add_lt C k hp (by omega)

variable {k} in
theorem hX_k (hk : 1 ≤ k) (p : ℕ) : hX C k p k = hb C k p + (k - 1) := by
  unfold hX; rw [if_neg (by omega)]

variable {k} in
theorem hY_k (hk : 1 ≤ k) (p : ℕ) : hY C k p k = hb C k p + 2 * k := by
  unfold hY; rw [if_neg (by omega)]; ring

/-- The block of a signal of the halving block of `p`. -/
theorem blk_eq {p i : ℕ} (hi : i < 2 * k + 1) : (hb C k p + i - nS C) / (2 * k + 1) = p := by
  unfold hb
  rw [show nS C + (2 * k + 1) * p + i - nS C = i + (2 * k + 1) * p by omega,
    Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hi, zero_add]

/-! ## The tests by index -/

theorem length_tests :
    (tests C k).length = 2 * nB C + nOrd C k + 2 * nO C := by
  simp [tests, nOrd]; ring

theorem range_get {n i j : ℕ} (h : (List.range n)[i]? = some j) : i < n ∧ j = i := by
  rw [List.getElem?_eq_some_iff] at h
  obtain ⟨hi, hj⟩ := h
  simp only [List.length_range, List.getElem_range] at hi hj
  exact ⟨hi, hj.symm⟩

theorem tests_bit {i : ℕ} (hi : i < 2 * nB C) : (tests C k)[i]? = some (bitT C (i / 2) (i % 2)) := by
  unfold tests
  rw [List.append_assoc, List.getElem?_append_left (by simpa using hi)]
  simp [hi]

theorem tests_ord {i : ℕ} (h1 : 2 * nB C ≤ i) :
    (tests C k)[i]? = if i - 2 * nB C < nOrd C k then
      ((ordRaw C k)[i - 2 * nB C]?).map (ordTest (nC C k) (i - 2 * nB C))
    else ((List.range (2 * nO C)).map (fun i => joinT C k (nC C k) (i / 2) (i % 2)))[
      i - 2 * nB C - nOrd C k]? := by
  unfold tests
  rw [List.append_assoc, List.getElem?_append_right (by simpa using h1)]
  simp only [List.length_map, List.length_range]
  split_ifs with h2
  · rw [List.getElem?_append_left (by simpa [nOrd] using h2), List.getElem?_mapIdx]
  · rw [List.getElem?_append_right (by simpa [nOrd] using h2)]
    simp [nOrd]

theorem tests_get {i : ℕ} {T : GTest} (h : (tests C k)[i]? = some T) :
    (i < 2 * nB C ∧ T = bitT C (i / 2) (i % 2)) ∨
      (2 * nB C ≤ i ∧ i - 2 * nB C < nOrd C k ∧ ∃ R, (ordRaw C k)[i - 2 * nB C]? = some R ∧
        T = ordTest (nC C k) (i - 2 * nB C) R) ∨
      (2 * nB C + nOrd C k ≤ i ∧ i - 2 * nB C - nOrd C k < 2 * nO C ∧
        T = joinT C k (nC C k) ((i - 2 * nB C - nOrd C k) / 2) ((i - 2 * nB C - nOrd C k) % 2)) := by
  by_cases h1 : i < 2 * nB C
  · rw [tests_bit C k h1] at h
    exact Or.inl ⟨h1, (Option.some.inj h).symm⟩
  · rw [tests_ord C k (by omega)] at h
    split_ifs at h with h2
    · obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
      exact Or.inr (Or.inl ⟨by omega, h2, R, hR, rfl⟩)
    · rw [List.getElem?_map] at h
      obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨hj1, rfl⟩ := range_get hj
      exact Or.inr (Or.inr ⟨by omega, hj1, rfl⟩)

theorem cuts_get {p : ℕ} {G : GCut} (h : (cuts C k)[p]? = some G) :
    p < nO C ∧ G = ⟨hX C k p k, zS C k p, hY C k p k⟩ := by
  unfold cuts at h
  rw [List.getElem?_map] at h
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hj1, rfl⟩ := range_get hj
  exact ⟨hj1, rfl⟩

theorem length_cuts : (cuts C k).length = nO C := by simp [cuts]

/-! ## The ordinary tests are well formed -/

/-- The factors `κ` of ordinary steps. -/
def K4 (κ : ℚ) : Prop := κ = 1 / 4 ∨ κ = 1 / 2 ∨ κ = 1 ∨ κ = 2

/-- A raw test with at most four terms, strictly increasing signals below `n` and factors in
`K4`. -/
structure RawOK (n : ℕ) (R : Raw) : Prop where
  len : R.1.length ≤ 4
  sorted : R.1.Pairwise (fun x y => x.1 < y.1)
  kap : ∀ t ∈ R.1, K4 (GSys.kap t.2)
  lt : ∀ t ∈ R.1, t.1 < n

theorem mem_useAux_role {Ts : List Test} {t o : ℕ} {r : Row} (hr : r ∈ useAux Ts t o) :
    ∃ T ∈ Ts, ∃ t' o', r = ⟨.use t', copyTerms T.1 o', T.2⟩ := by
  induction Ts generalizing t o with
  | nil => simp [useAux] at hr
  | cons T Ts ih =>
    simp only [useAux, List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact ⟨T, by simp, t, o, rfl⟩
    · obtain ⟨T', hT', t', o', h⟩ := ih hr
      exact ⟨T', by simp [hT'], t', o', h⟩

theorem mem_copyTerms_snd {ws : List (Var × ℤ)} {o : ℕ} {t : ℕ × ℤ} (ht : t ∈ copyTerms ws o) :
    t.2 ∈ ws.map Prod.snd := by
  rw [← copyTerms_snd ws o]; exact List.mem_map_of_mem ht

variable {C} in
/-- The coefficients of the rows of `Σ'` without the bits: `okCoef` in half units, or `±1`. -/
theorem fixedRows_coef (hC : WF C) {r : Row} (hr : r ∈ fixedRows C) {t : ℕ × ℤ}
    (ht : t ∈ r.terms) : (r.role.den = 2 ∧ okCoef t.2) ∨ (r.role.den = 1 ∧ (t.2 = 1 ∨ t.2 = -1)) := by
  simp only [fixedRows, List.mem_append, chainRows, boxRows, List.mem_flatMap,
    List.mem_range] at hr
  rcases hr with (hr | ⟨x, -, hr⟩) | ⟨x, -, hr⟩
  · obtain ⟨T, hT, t', o', rfl⟩ := mem_useAux_role hr
    left
    refine ⟨rfl, ?_⟩
    have := mem_copyTerms_snd ht
    obtain ⟨w, hw, he⟩ := List.mem_map.mp this
    rw [← he]
    exact (hC.1 T hT).2.2.1 w hw
  · right
    cases h : next C x with
    | none => simp [chainPair_none h] at hr
    | some b =>
      rw [chainPair_some h] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at ht <;>
        rcases ht with rfl | rfl <;> exact ⟨rfl, by simp⟩
  · right
    simp only [boxPair, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at ht <;>
      subst ht <;> exact ⟨rfl, by simp⟩

theorem kap_half {c : ℤ} (h : okCoef c) : K4 (GSys.kap ((c : ℚ) / 2)) := by
  unfold okCoef at h
  unfold K4 GSys.kap
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem kap_one {c : ℤ} (h : c = 1 ∨ c = -1) : K4 (GSys.kap ((c : ℚ) / 1)) := by
  unfold K4 GSys.kap
  rcases h with rfl | rfl <;> norm_num

theorem fixedRows_sub {r : Row} (hr : r ∈ fixedRows C) : r ∈ rows C (fun _ => false) := by
  simp only [rows, List.mem_append]; exact Or.inl hr

variable {C} in
theorem rowRaw_ok (hC : WF C) {r : Row} (hr : r ∈ fixedRows C) : RawOK (nSig C k) (rowRaw r) := by
  have hr' := fixedRows_sub C hr
  obtain ⟨hlen, hnd⟩ := rows_terms hC _ hr'
  have hperm := List.mergeSort_perm r.coef (fun x y => decide (x.1 ≤ y.1))
  have hcoef : r.coef.map Prod.fst = r.sigs := by simp [Row.coef, Row.sigs, Function.comp_def]
  have hmem : ∀ t ∈ (rowRaw r).1, ∃ u ∈ r.terms, t = (u.1, (u.2 : ℚ) / r.role.den) := by
    intro t ht
    have := hperm.mem_iff.mp ht
    simp only [Row.coef, List.mem_map] at this
    obtain ⟨u, hu, rfl⟩ := this
    exact ⟨u, hu, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (r.coef.mergeSort _).length ≤ 4
    rw [hperm.length_eq]; simpa [Row.coef] using hlen
  · have h1 := List.pairwise_mergeSort (le := fun x y : ℕ × ℚ => decide (x.1 ≤ y.1))
      (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) r.coef
    have h2 : ((r.coef.mergeSort fun x y => decide (x.1 ≤ y.1)).map Prod.fst).Nodup := by
      rw [(hperm.map Prod.fst).nodup_iff, hcoef]; exact hnd
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at h2
    show (r.coef.mergeSort _).Pairwise _
    exact (h1.and h2).imp fun h => by
      obtain ⟨h1, h2⟩ := h
      simp only [decide_eq_true_eq] at h1
      omega
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := hmem t ht
    rcases fixedRows_coef hC hr hu with ⟨hd, hc⟩ | ⟨hd, hc⟩
    · rw [hd]; push_cast; exact kap_half hc
    · rw [hd]; push_cast; exact kap_one hc
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := hmem t ht
    exact (terms_lt hr' u hu).trans_le (nS_le_nSig C k)

theorem hX_lt_succ {p i : ℕ} (hp : p < nO C) : hX C k p i < hX C k p (i + 1) := by
  simp only [hX, show i + 1 ≠ 0 by omega, if_false]
  split_ifs with h
  · have := xSig_lt C hp; unfold hb; omega
  · omega

theorem hY_lt_succ {p i : ℕ} (hp : p < nO C) : hY C k p i < hY C k p (i + 1) := by
  simp only [hY, show i + 1 ≠ 0 by omega, if_false]
  split_ifs with h
  · have := ySig_lt C hp; unfold hb; omega
  · omega

theorem halvRaw_ok {s s' n : ℕ} (h : s < s') (hs' : s' < n) {R : Raw} (hR : R ∈ halvRaw s s') :
    RawOK n R := by
  simp only [halvRaw, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl <;> refine ⟨by simp, by simpa using h, ?_, ?_⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] <;> rintro t (rfl | rfl) <;>
    first
    | (unfold K4 GSys.kap; norm_num)
    | (simp only; omega)

variable {C} in
theorem ordRaw_ok (hC : WF C) {R : Raw} (hR : R ∈ ordRaw C k) : RawOK (nSig C k) R := by
  simp only [ordRaw, List.mem_append, List.mem_map] at hR
  rcases hR with ⟨r, hr, rfl⟩ | hR
  · exact rowRaw_ok k hC hr
  · simp only [halvAll, List.mem_flatMap, List.mem_range, List.mem_append] at hR
    obtain ⟨p, hp, i, hi, hR | hR⟩ := hR
    · exact halvRaw_ok (hX_lt_succ C k hp) (hX_lt C k hp (by omega)) hR
    · exact halvRaw_ok (hY_lt_succ C k hp) (hY_lt C k hp (by omega)) hR

/-! ## Owners of the codes -/

/-- The block of the designated junction with signal `a` and code `x`. -/
def own (a : ℕ) : TCode → ℕ
  | .ord e 0 => nO C + 2 * (a - bBase C) + (if (e : ℕ) = 2 then 0 else 1)
  | .ord _ (j + 1) => nO C + 2 * nB C + j
  | .jn e q => nO C + 2 * nB C + nOrd C k + 2 * (q / 2) + (if q % 2 = 0 then (e : ℕ) else 1 - e)
  | .jz e => nO C + 2 * nB C + nOrd C k + 2 * ((a - nS C) / (2 * k + 1)) + e
  | .cz => (a - nS C) / (2 * k + 1)
  | .c1 p => p
  | .c2 p => p
  | .c4 p => p

/-- The properties of the terms of test `i`: their block, their codes in range, their signals
below `nSig`. -/
def TermsOK (i : ℕ) (T : GTest) : Prop :=
  (T.terms.map Prod.fst).Nodup ∧ ∀ t ∈ T.terms, own C k t.1 t.2.2 = nO C + i ∧
    t.2.2.Ok (nC C k) ∧ t.1 < nSig C k

theorem zS_blk (p : ℕ) : (zS C k p - nS C) / (2 * k + 1) = p := blk_eq C k (by omega)

variable {C k} in
theorem termsOK (hC : WF C) (hk : 1 ≤ k) {i : ℕ} {T : GTest} (h : (tests C k)[i]? = some T) :
    TermsOK C k i T := by
  rcases tests_get C k h with ⟨hi, rfl⟩ | ⟨hi1, hi2, R, hR, rfl⟩ | ⟨hi1, hi2, rfl⟩
  · have hb : i / 2 < nB C := by omega
    have hlt := bBase_add_lt (C := C) hb
    unfold bitT
    split_ifs with he
    · refine ⟨by simp, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, own]
      refine ⟨?_, by simp [TCode.Ok], hlt.trans_le (nS_le_nSig C k)⟩
      simp only [Fin.isValue, Fin.val_two, if_true]
      show nO C + 2 * (bBase C + i / 2 - bBase C) + 0 = nO C + i
      omega
    · refine ⟨by simp, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, own]
      refine ⟨?_, by simp [TCode.Ok], hlt.trans_le (nS_le_nSig C k)⟩
      simp only [Fin.isValue, Fin.val_one]
      show nO C + 2 * (bBase C + i / 2 - bBase C) + (if 1 = 2 then 0 else 1) = nO C + i
      simp only [show ¬ (1 = 2) by omega, if_false]
      omega
  · have hok := ordRaw_ok k hC (List.mem_of_getElem? hR)
    refine ⟨?_, ?_⟩
    · simp only [ordTest, List.map_map, Function.comp_def]
      have := hok.sorted
      rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
      exact this.imp fun h => by omega
    · intro t ht
      simp only [ordTest, List.mem_map] at ht
      obtain ⟨u, hu, rfl⟩ := ht
      refine ⟨by simp only [own]; show nO C + 2 * nB C + (i - 2 * nB C) = nO C + i; omega, ?_,
        (hok.lt u hu)⟩
      simp only [TCode.Ok, nC]; omega
  · set i' := i - 2 * nB C - nOrd C k with hi'
    have hp : i' / 2 < nO C := by omega
    have h1 := hX_lt C k hp (le_refl k)
    have h2 := zS_lt C k hp
    have h3 := hY_lt C k hp (le_refl k)
    have hu : hX C k (i' / 2) k < zS C k (i' / 2) := by rw [hX_k C hk]; unfold zS; omega
    have hv : zS C k (i' / 2) < hY C k (i' / 2) k := by rw [hY_k C hk]; unfold zS; omega
    have hz := zS_blk C k (i' / 2)
    have hq1 : (2 * (i' / 2) + 1) / 2 = i' / 2 := by omega
    have hq0 : (2 * (i' / 2)) / 2 = i' / 2 := by omega
    unfold joinT
    split_ifs with he
    · refine ⟨by simp; omega, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, own,
        TCode.Ok]
      refine ⟨⟨?_, ?_, h1⟩, ⟨?_, trivial, h2⟩, ⟨?_, ?_, h3⟩⟩
      · rw [hq0]; simp; omega
      · simp only [nC]; omega
      · rw [hz]; simp; omega
      · rw [hq1]; simp; omega
      · simp only [nC]; omega
    · refine ⟨by simp; omega, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, own,
        TCode.Ok]
      refine ⟨⟨?_, ?_, h1⟩, ⟨?_, trivial, h2⟩, ⟨?_, ?_, h3⟩⟩
      · rw [hq0]; simp; omega
      · simp only [nC]; omega
      · rw [hz]; simp; omega
      · rw [hq1]; simp; omega
      · simp only [nC]; omega

/-! ## Distinct slopes -/

variable {C k} in
/-- Every designated junction lies in the block of the owner of its code, with its code in range
and its signal below `nSig`. -/
theorem info_own (hC : WF C) (hk : 1 ≤ k) {σ αη : ℚ} {r s a : ℕ} {x : TCode}
    (h : (sys C k σ αη).stepInfo r s = some (a, x)) :
    (s - 1) / 12 = own C k a x ∧ x.Ok (nC C k) ∧ a < nSig C k := by
  obtain ⟨-, ⟨hj, G, hG, hi⟩ | ⟨hj, T, hT, hi⟩⟩ := (sys C k σ αη).stepInfo_some h
  · obtain ⟨hp, rfl⟩ := cuts_get C k hG
    have hn : (s - 1) / 12 < nC C k := by unfold nC; omega
    rcases GSys.cutInfo_some hi with ⟨-, -, rfl, rfl⟩ | ⟨-, -, rfl, rfl⟩ | ⟨-, -, rfl, rfl⟩ |
        ⟨-, -, rfl, rfl⟩
    · exact ⟨rfl, hn, hX_lt C k hp le_rfl⟩
    · exact ⟨rfl, hn, hX_lt C k hp le_rfl⟩
    · exact ⟨(zS_blk C k _).symm, trivial, zS_lt C k hp⟩
    · exact ⟨rfl, hn, hY_lt C k hp le_rfl⟩
  · obtain ⟨l, t, ht, rfl, rfl, -⟩ := GSys.testInfo_some hi
    have hT' := (termsOK hC hk hT).2 t (List.mem_of_getElem? ht)
    have hc : (sys C k σ αη).cuts.length = nO C := length_cuts C k
    rw [hc] at hj
    refine ⟨?_, hT'.2.1, hT'.2.2⟩
    rw [hT'.1, hc]; omega

variable {C k} in
theorem sys_nodup (hC : WF C) (hk : 1 ≤ k) {σ αη : ℚ} :
    ∀ T ∈ (sys C k σ αη).tests, (T.terms.map Prod.fst).Nodup := by
  intro T hT
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hT
  exact (termsOK hC hk hi).1

variable {C k} in
/-- **The slopes of the system are distinct.** -/
theorem sys_lamOK (hC : WF C) (hk : 1 ≤ k) {σ αη : ℚ} (hαη : 0 ≤ αη)
    (hcl : 1024 * (αη * nSig C k) / (1 / 4) ^ 2 ≤
      dlt (nC C k) / (2 * (1 / 4 + αη * nSig C k))) :
    (sys C k σ αη).LamOK (1 / 4) (1 / 4 + αη * nSig C k) αη where
  ok h := (info_own hC hk h).2
  inj h h' := GSys.inj_of_owner _ (own C k) (fun h => (info_own hC hk h).1)
    (sys_nodup hC hk) h h'
  α0 := by norm_num
  α a ha := by
    show 1 / 4 ≤ 1 / 4 + αη * a ∧ 1 / 4 + αη * a ≤ 1 / 4 + αη * nSig C k
    have : (a : ℚ) ≤ nSig C k := by exact_mod_cast ha.le
    constructor <;> nlinarith
  αi a a' _ _ hne := by
    show αη ≤ |1 / 4 + αη * a - (1 / 4 + αη * a')|
    rw [show 1 / 4 + αη * a - (1 / 4 + αη * a') = αη * a - αη * a' by ring]
    exact TCode.gap_nat hne hαη le_rfl
  dα0 := hαη
  close := by
    show 1024 * (1 / 4 + αη * nSig C k - 1 / 4) / (1 / 4) ^ 2 ≤ _
    rw [show 1 / 4 + αη * nSig C k - 1 / 4 = αη * nSig C k by ring]
    exact hcl

end Sys

end Hull.Per
