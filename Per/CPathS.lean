import Per.CPath
import Per.TopVal

/-!
# The path values at a solution (completeness): the values

Let the signals `u` of the core system solve every test (with the plug bonuses `bonT` of a plug
distribution `tall` on the bit tests), `|u a| ≤ 2`, and let the rows carry the ideal displacements
`U a = ε α_a u_a` (`lenU`), the bottom row the floors `fl s = pfl tall s` of the placement. Then the
ideal path values `Vp` of the perimeter grid at the top row are:

* `0` at every tip (`Vp_tip`): the posts and the unused centers have no designated junction and
  floor `0`, and at the center of a test the value is `max 0 (γ ε · tv) = 0` (`Vp_test`);
* exactly the four support values `-k₁ ε u`, `c_u ε u`, `c_v ε v`, `(c_v - k₄) ε v` at the four
  columns of cut `p` (`Vp_cut`);
* bounded by `ε · 1024 (F + 50)` everywhere (`Vp_bound`).

The generic tool (`CPath.Vp_chain`): along a chain of designated junctions starting at a column
without designated junction, whose intermediate floors lie below the partial sums of the steps,
the path value is exactly `max (floor) (partial sum)` — the lower bound is `PathVal.climb`, the
upper bound the column potential `CPath.gpot`. A column without designated junction keeps its
floor at every row (`CPath.Vp_none`).

The intermediate floors of a test are `-γ ε F`; with coefficients `|c| ≤ 4`, `|c₀| ≤ 2`, a
nonnegative bonus and at most three terms before the last, the partial sums stay above them when
`26 ≤ F`.
-/

namespace Hull.Per

open Hull.Core Hull.Core.Expand PIneqs

noncomputable section

namespace CPath

variable {L : PLay} {nS : ℕ} {U fl : ℕ → ℝ} {Ml : ℝ}

/-- **A column without designated junctions keeps its floor** at every row. -/
theorem Vp_none (hP : PathOK L Ml) {s : ℕ} (h : ¬ HasStep L s) :
    ∀ r, Vp L nS U fl r s = fl s
  | 0 => rfl
  | r + 1 => by
    have hd : L.des (r + 1) s = false := by
      by_contra hd
      rw [Bool.not_eq_false] at hd
      obtain ⟨-, hrN, -⟩ := hP.des _ _ hd
      exact h ⟨r, by omega, hd⟩
    simp only [Vp, hd, Bool.false_eq_true, if_false]
    exact Vp_none hP h r

/-- The partial sums of the steps along the designated junctions `(rw l + 1, s₀ + l + 1)`, from
the floor of column `s₀`. -/
def psum (L : PLay) (nS : ℕ) (U fl : ℕ → ℝ) (s₀ : ℕ) (rw : ℕ → ℕ) (n : ℕ) : ℝ :=
  fl s₀ + ∑ l ∈ Finset.range n, stp L nS U (rw l) (s₀ + l + 1)

theorem psum_zero (s₀ : ℕ) (rw : ℕ → ℕ) : psum L nS U fl s₀ rw 0 = fl s₀ := by
  simp [psum]

theorem psum_succ (s₀ : ℕ) (rw : ℕ → ℕ) (n : ℕ) :
    psum L nS U fl s₀ rw (n + 1) = psum L nS U fl s₀ rw n + stp L nS U (rw n) (s₀ + n + 1) := by
  simp only [psum, Finset.sum_range_succ]; ring

/-- The column potential along a chain. -/
theorem gpot_chain (hu : ColUniq L) (hP : PathOK L Ml) {s₀ : ℕ} {rw : ℕ → ℕ} {n : ℕ}
    (h0 : ¬ HasStep L s₀) (hd : ∀ l < n, L.des (rw l + 1) (s₀ + l + 1) = true)
    (hfl : ∀ l, 1 ≤ l → l < n → fl (s₀ + l) ≤ psum L nS U fl s₀ rw l) :
    ∀ l, l ≤ n → gpot L nS U fl (s₀ + l) = max (fl (s₀ + l)) (psum L nS U fl s₀ rw l) := by
  intro l
  induction l with
  | zero =>
    intro _
    rw [Nat.add_zero, gpot_none h0, psum_zero, max_self]
  | succ l ih =>
    intro hl
    have hdl := hd l (by omega)
    obtain ⟨-, hrN, -⟩ := hP.des _ _ hdl
    rw [show s₀ + (l + 1) = s₀ + l + 1 by omega, gpot_some hu (by omega) (by omega) hdl,
      Nat.add_sub_cancel, ih (by omega), psum_succ]
    have : max (fl (s₀ + l)) (psum L nS U fl s₀ rw l) = psum L nS U fl s₀ rw l := by
      rcases Nat.eq_zero_or_pos l with rfl | hl0
      · rw [psum_zero, Nat.add_zero, max_self]
      · exact max_eq_right (hfl l hl0 (by omega))
    rw [this]

/-- **The exact path value along a chain** of designated junctions `(rw l + 1, s₀ + l + 1)`,
`l < n`, with increasing rows, starting at a column `s₀` without designated junction, whose
intermediate floors lie below the partial sums: above the last junction used, the value of column
`s₀ + m` is `max (fl (s₀ + m)) (psum m)`. -/
theorem Vp_chain (hu : ColUniq L) (hP : PathOK L Ml) {s₀ : ℕ} {rw : ℕ → ℕ} {n : ℕ}
    (hinc : ∀ l, l + 1 < n → rw l < rw (l + 1))
    (h0 : ¬ HasStep L s₀) (hd : ∀ l < n, L.des (rw l + 1) (s₀ + l + 1) = true)
    (hfl : ∀ l, 1 ≤ l → l < n → fl (s₀ + l) ≤ psum L nS U fl s₀ rw l) {m r : ℕ} (hm : m ≤ n)
    (hr : m = 0 ∨ rw (m - 1) + 1 ≤ r) :
    Vp L nS U fl r (s₀ + m) = max (fl (s₀ + m)) (psum L nS U fl s₀ rw m) := by
  refine le_antisymm ?_ (max_le (PathVal.fl_le_Vp r _) ?_)
  · rw [← gpot_chain hu hP h0 hd hfl m hm]
    exact Vp_le_gpot hu hP r _
  · exact PathVal.climb s₀ rw n hinc m hm (fun l hl => hd l (by omega)) r hr

/-- **A bound of the column potential**: floors at most `A`, designated steps at most `M`. -/
theorem gpot_le (hu : ColUniq L) (hP : PathOK L Ml) {A M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ s, fl s ≤ A) (hst : ∀ r s, r < L.N → L.des (r + 1) s = true → stp L nS U r s ≤ M) :
    ∀ s, gpot L nS U fl s ≤ A + (((s + 11) % 12 : ℕ) : ℝ) * M := by
  have hpos : ∀ s : ℕ, 0 ≤ (((s + 11) % 12 : ℕ) : ℝ) * M := fun s => by positivity
  intro s
  induction s with
  | zero => have := hpos 0; simp only [gpot]; linarith [hA 0]
  | succ s ih =>
    simp only [gpot]
    split_ifs with hs
    · obtain ⟨r, hr, hd⟩ := hasStep_iff.1 hs
      obtain ⟨-, -, -, -, h12⟩ := hP.des _ _ hd
      rw [colStep_eq hu hr hd]
      have e : (((s + 1 + 11) % 12 : ℕ) : ℝ) = (((s + 11) % 12 : ℕ) : ℝ) + 1 := by
        rw [show (s + 1 + 11) % 12 = (s + 11) % 12 + 1 by omega]; push_cast; ring
      rw [e]
      refine max_le ?_ ?_
      · have := hpos s; linarith [hA (s + 1)]
      · have := hst r (s + 1) hr hd; nlinarith
    · have := hpos (s + 1); linarith [hA (s + 1)]

end CPath

namespace Sys

variable {C : Instance} {k : ℕ} {σ αη : ℚ} {Pa : LPar}

/-- The ideal horizontal displacements of the signals `u`: `U a = ε α_a u_a`. -/
def lenU (αη : ℚ) (ε : ℝ) (u : ℕ → ℝ) (a : ℕ) : ℝ := ε * ((1 / 4 + αη * a : ℚ) : ℝ) * u a

theorem alpha_ne (hαη : 0 ≤ αη) (a : ℕ) : ((1 / 4 + αη * a : ℚ) : ℝ) ≠ 0 := by
  have : (0 : ℚ) < 1 / 4 + αη * a := by positivity
  exact_mod_cast this.ne'

/-- The core signals read back from `lenU` are `u`. -/
theorem uhat_lenU {ε : ℝ} (hε : ε ≠ 0) (hαη : 0 ≤ αη) (u : ℕ → ℝ) :
    uhat αη ε (lenU αη ε u) = u := by
  funext a
  unfold uhat lenU
  have := alpha_ne hαη a
  field_simp

theorem des_iff {r s : ℕ} : ((sys C k σ αη).play Pa).des r s = true ↔
    ∃ a x, (sys C k σ αη).stepInfo r s = some (a, x) := by
  simp only [GSys.play, GSys.stepAt, Option.isSome_map]
  constructor
  · intro hd
    obtain ⟨⟨a, x⟩, hax⟩ := Option.isSome_iff_exists.1 hd
    exact ⟨a, x, hax⟩
  · rintro ⟨a, x, hax⟩
    rw [hax]; rfl

theorem noStep {s : ℕ} (h : ∀ r a x, (sys C k σ αη).stepInfo r s ≠ some (a, x)) :
    ¬ CPath.HasStep ((sys C k σ αη).play Pa) s := by
  rintro ⟨r, -, hd⟩
  obtain ⟨a, x, hax⟩ := des_iff.1 hd
  exact h _ _ _ hax

/-- **The step of a designated junction** at the displacements `lenU`: `-ε val u_a` on the lower
row `3a + 2` of signal `a`, `2 ε val u_a` on the upper row `3a + 3`. -/
theorem stp_info (h : SysPar C k σ αη Pa) (ε : ℝ) (u : ℕ → ℝ) {r s a : ℕ} {x : TCode}
    (hs : (sys C k σ αη).stepInfo (r + 1) s = some (a, x)) :
    CPath.stp ((sys C k σ αη).play Pa) (nSig C k) (lenU αη ε u) r s =
      ε * (x.val (nC C k) : ℝ) * u a * (if r + 1 = 3 * a + 2 then -1 else 2) := by
  have ha : a < nSig C k := (info_own h.hC h.hk hs).2.2
  have hα := alpha_ne h.αη0.le a
  unfold CPath.stp
  rw [GSys.play_lam_some Pa hs]
  change (((x.val (nC C k) / (1 / 4 + αη * a)) : ℚ) : ℝ) * _ = _
  rcases (h.step_pos hs).1 with e | e
  · obtain rfl : r = 3 * a + 1 := by omega
    have x1 : xs (nSig C k) (lenU αη ε u) (3 * a + 1) = 0 := xs_un (by omega)
    have x2 : xs (nSig C k) (lenU αη ε u) (3 * a + 1 + 1) = lenU αη ε u a := xs_lo ha
    rw [if_pos e, x1, x2]
    unfold lenU
    rw [Rat.cast_div]
    generalize ((1 / 4 + αη * a : ℚ) : ℝ) = A at hα ⊢
    field_simp
    ring
  · obtain rfl : r = 3 * a + 2 := by omega
    have x1 : xs (nSig C k) (lenU αη ε u) (3 * a + 2) = lenU αη ε u a := xs_lo ha
    have x2 : xs (nSig C k) (lenU αη ε u) (3 * a + 2 + 1) = -lenU αη ε u a := xs_hi ha
    rw [if_neg (by omega), x1, x2]
    unfold lenU
    rw [Rat.cast_div]
    generalize ((1 / 4 + αη * a : ℚ) : ℝ) = A at hα ⊢
    field_simp
    ring

/-- **The step of term `l` of a test**: `ε γ c u_a`. -/
theorem stp_test (h : SysPar C k σ αη Pa) (ε : ℝ) (u : ℕ → ℝ) {i : ℕ} {T : GTest}
    (hT : (tests C k)[i]? = some T) {l : ℕ} (hl : l < T.terms.length) :
    CPath.stp ((sys C k σ αη).play Pa) (nSig C k) (lenU αη ε u)
        (GSys.stepRow (T.terms.getD l t0).1 (T.terms.getD l t0).2.1 - 1)
        (GSys.ctr (nO C + i) - T.terms.length + l + 1) =
      ε * (T.γ : ℝ) * ((T.terms.getD l t0).2.1 : ℝ) * u (T.terms.getD l t0).1 := by
  have hsi := stepInfo_test h hT hl
  have hmem : T.terms.getD l t0 ∈ T.terms := by
    rw [List.getD_eq_getElem _ _ hl]; exact List.getElem_mem hl
  have hval := (tests_termV h.hk h.hC hT).2 _ hmem
  generalize T.terms.getD l t0 = t at hsi hmem hval ⊢
  have hrow := stepRow_mem t.1 t.2.1
  have hr1 : GSys.stepRow t.1 t.2.1 - 1 + 1 = GSys.stepRow t.1 t.2.1 := by
    rcases hrow with e | e <;> omega
  rw [← hr1] at hsi
  rw [stp_info h ε u hsi, hval, hr1]
  unfold GSys.stepRow GSys.kap
  by_cases hneg : t.2.1 < 0
  · simp only [hneg, if_true]; push_cast; ring
  · simp only [hneg, if_false, show 3 * t.1 + 3 ≠ 3 * t.1 + 2 by omega]; push_cast; ring

/-! ## Floors -/

theorem oSlot_sc (b : Fin ((sys C k σ αη).play Pa).nB) (e : Fin 2) :
    ((sys C k σ αη).play Pa).oSlot (((sys C k σ αη).play Pa).sc b e) = some (b, e) := by
  rcases hs : ((sys C k σ αη).play Pa).oSlot (((sys C k σ αη).play Pa).sc b e) with _ | ⟨b', e'⟩
  · exact absurd rfl (PLay.oSlot_none hs b e)
  · have h1 := PLay.oSlot_spec hs
    simp only at h1
    rw [sc_eq, sc_eq] at h1
    have := e.isLt; have := e'.isLt
    have hb : (b' : ℕ) = b := by omega
    have he : (e' : ℕ) = e := by omega
    rw [Fin.ext hb, Fin.ext he]

theorem pbon_sc (tall : Fin ((sys C k σ αη).play Pa).nB → Fin 2 → Bool)
    (b : Fin ((sys C k σ αη).play Pa).nB) (e : Fin 2) :
    ((sys C k σ αη).play Pa).pbon tall (((sys C k σ αη).play Pa).sc b e) =
      if tall b e then Pa.ε * 16 else 0 := by
  unfold PLay.pbon; rw [oSlot_sc]; rfl

theorem pbon_bd (hε : 0 ≤ Pa.ε) (tall : Fin ((sys C k σ αη).play Pa).nB → Fin 2 → Bool)
    (s : ℕ) : 0 ≤ ((sys C k σ αη).play Pa).pbon tall s ∧
      ((sys C k σ αη).play Pa).pbon tall s ≤ Pa.ε * 16 := by
  unfold PLay.pbon
  split
  · split_ifs
    · exact ⟨by show 0 ≤ Pa.ε * 16; positivity, le_of_eq rfl⟩
    · exact ⟨le_rfl, by positivity⟩
  · exact ⟨le_rfl, by positivity⟩

theorem fl_eq (tall : Fin ((sys C k σ αη).play Pa).nB → Fin 2 → Bool) (s : ℕ) :
    ((((sys C k σ αη).play Pa).pfl tall s : ℚ) : ℝ) =
      Pa.ε * ((sys C k σ αη).flo Pa.F s : ℝ) + (((sys C k σ αη).play Pa).pbon tall s : ℝ) := by
  simp only [PLay.pfl, GSys.play]; push_cast; ring

theorem bonT_nonneg (nb : ℕ) (tall : Fin nb → Fin 2 → Bool) (i : ℕ) : 0 ≤ bonT nb tall i := by
  unfold bonT; split_ifs <;> norm_num

/-- The floor of the starting column of a test with terms: `γ ε (c₀ + bonus)`. -/
theorem fl_start (h : SysPar C k σ αη Pa)
    (tall : Fin ((sys C k σ αη).play Pa).nB → Fin 2 → Bool)
    {i : ℕ} {T : GTest} (hT : (tests C k)[i]? = some T) (h0 : T.terms.length ≠ 0) :
    ((((sys C k σ αη).play Pa).pfl tall (GSys.ctr (nO C + i) - T.terms.length) : ℚ) : ℝ) =
      Pa.ε * T.γ * (T.c0 + bonT ((sys C k σ αη).play Pa).nB tall i) := by
  have hc : GSys.ctr (nO C + i) = 12 * (nO C + i) + 6 := rfl
  have hlen4 := tests_len (k := k) h.hC hT
  rw [fl_eq, flo_test hT (by rw [hc]; omega) (by rw [hc]; omega)]
  unfold GSys.testFloor
  rw [if_neg h0, if_pos rfl]
  by_cases hib : i < 2 * nB C
  · have hTb := test_bit hT hib
    have hl1 : T.terms.length = 1 := by rw [hTb, bitT_len]
    have hγ : T.γ = 16 := by rw [hTb]; unfold bitT; split_ifs <;> rfl
    have hb : i / 2 < ((sys C k σ αη).play Pa).nB := by show i / 2 < nB C; omega
    have he : i % 2 < 2 := by omega
    have hsc : GSys.ctr (nO C + i) - T.terms.length =
        ((sys C k σ αη).play Pa).sc ⟨i / 2, hb⟩ ⟨i % 2, he⟩ := by
      rw [sc_eq, hl1, hc]; simp only; omega
    have hbon : bonT ((sys C k σ αη).play Pa).nB tall i =
        if tall ⟨i / 2, hb⟩ ⟨i % 2, he⟩ then 1 else 0 := by
      unfold bonT; exact dif_pos hib
    rw [hsc, pbon_sc, hbon, hγ]
    split_ifs <;> push_cast <;> ring
  · have hbon : bonT ((sys C k σ αη).play Pa).nB tall i = 0 := by
      unfold bonT; exact dif_neg hib
    rw [Sys.pbon_none tall fun b e => by
      rw [sc_eq, hc]; have : (b : ℕ) < nB C := b.isLt; omega, hbon]
    push_cast; ring

/-- The coefficients of the tests are at most `4` in absolute value. -/
theorem tests_coef (h : SysPar C k σ αη Pa) {i : ℕ} {T : GTest} (hT : (tests C k)[i]? = some T)
    {t : ℕ × ℚ × TCode} (ht : t ∈ T.terms) : |t.2.1| ≤ 4 := by
  rcases tests_get C k hT with ⟨-, rfl⟩ | ⟨-, -, R, hR, rfl⟩ | ⟨-, hi2, rfl⟩
  · unfold bitT at ht
    split_ifs at ht <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at ht <;>
      subst ht <;> norm_num
  · have hok := ordRaw_ok k h.hC (List.mem_of_getElem? hR)
    simp only [ordTest, List.mem_map] at ht
    obtain ⟨t', ht', rfl⟩ := ht
    have := hok.kap t' ht'
    unfold K4 GSys.kap at this
    dsimp only
    split_ifs at this with hc
    · rw [abs_of_neg hc]; rcases this with e | e | e | e <;> linarith
    · rw [abs_of_nonneg (not_lt.1 hc)]; rcases this with e | e | e | e <;> linarith
  · set p := (i - 2 * nB C - nOrd C k) / 2
    have hp : p < nO C := by omega
    have hpn : p < nC C k := lt_of_lt_of_le hp h.nO_le_nC
    have h1 := TCode.mul_dlt_lt hpn
    have h2 := TCode.dlt_pos (nC C k)
    have h3 := TCode.dlt_le (nC C k)
    have hcu : 0 ≤ ccu (nC C k) p ∧ ccu (nC C k) p ≤ 1 := by
      unfold ccu; constructor <;> nlinarith
    have hcv : 0 ≤ ccv (nC C k) p ∧ ccv (nC C k) p ≤ 1 := by
      unfold ccv; constructor <;> nlinarith
    unfold joinT at ht
    split_ifs at ht <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at ht <;>
      rcases ht with rfl | rfl | rfl <;> rw [abs_le] <;> constructor <;> dsimp only <;>
      linarith

/-! ## Tests -/

/-- The partial sums along a test with terms: `γ ε (c₀ + bonus + ∑_{l' < l} c u)`. -/
theorem psum_test (h : SysPar C k σ αη Pa)
    (tall : Fin ((sys C k σ αη).play Pa).nB → Fin 2 → Bool) (u : ℕ → ℝ)
    {i : ℕ} {T : GTest} (hT : (tests C k)[i]? = some T) (h0 : T.terms.length ≠ 0) :
    ∀ l, l ≤ T.terms.length →
      CPath.psum ((sys C k σ αη).play Pa) (nSig C k) (lenU αη Pa.ε u)
        (fun s => (((sys C k σ αη).play Pa).pfl tall s : ℝ))
        (GSys.ctr (nO C + i) - T.terms.length)
        (fun l => GSys.stepRow (T.terms.getD l t0).1 (T.terms.getD l t0).2.1 - 1) l =
      Pa.ε * T.γ * (T.c0 + bonT ((sys C k σ αη).play Pa).nB tall i +
        ∑ l' ∈ Finset.range l, ((T.terms.getD l' t0).2.1 : ℝ) * u (T.terms.getD l' t0).1) := by
  intro l
  induction l with
  | zero =>
    intro _
    simp only [CPath.psum_zero]
    rw [fl_start h tall hT h0]
    simp
  | succ l ih =>
    intro hl
    rw [CPath.psum_succ, ih (by omega)]
    rw [stp_test h _ u hT (by omega), Finset.sum_range_succ]
    ring

/-- **The value at the center of a test** is `0` when the test holds. -/
theorem Vp_test (h : SysPar C k σ αη Pa) (hε : (0 : ℝ) ≤ Pa.ε) (hF : 26 ≤ Pa.F)
    {u : ℕ → ℝ} (hu : ∀ a, |u a| ≤ 2) (tall : Fin ((sys C k σ αη).play Pa).nB → Fin 2 → Bool)
    {i : ℕ} {T : GTest} (hT : (tests C k)[i]? = some T)
    (htv : tv T (bonT ((sys C k σ αη).play Pa).nB tall i) u ≤ 0) :
    Vp ((sys C k σ αη).play Pa) (nSig C k) (lenU αη Pa.ε u)
      (fun s => (((sys C k σ αη).play Pa).pfl tall s : ℝ)) (Pa.N - 1)
      (GSys.ctr (nO C + i)) = 0 := by
  have hc : GSys.ctr (nO C + i) = 12 * (nO C + i) + 6 := rfl
  have hblk := h.blocks
  have hrows := h.rows
  have hN : Pa.N = 12 * Pa.m + 6 := rfl
  have hlen4 := tests_len (k := k) h.hC hT
  have hcl : (sys C k σ αη).cuts.length = nO C := length_cuts C k
  obtain ⟨hγ0, -, hc0⟩ := tests_γc (k := k) h.hC hT
  have hγ' : (0 : ℝ) ≤ T.γ := by exact_mod_cast hγ0
  have hεγ : (0 : ℝ) ≤ Pa.ε * T.γ := mul_nonneg hε hγ'
  have hpc : ((sys C k σ αη).play Pa).pbon tall (GSys.ctr (nO C + i)) = 0 :=
    Sys.pbon_none tall fun b e => by rw [sc_eq, hc]; omega
  have hbit : i < 2 * nB C → T.terms.length = 1 := fun hb => by rw [test_bit hT hb, bitT_len]
  -- no designated junction up to the start column of the block
  have hns : ∀ s, 12 * (nO C + i) + 1 ≤ s → s ≤ GSys.ctr (nO C + i) - T.terms.length →
      ¬ CPath.HasStep ((sys C k σ αη).play Pa) s := by
    intro s hs1 hs2
    refine noStep fun r a x hax => ?_
    obtain ⟨-, ⟨hj, -⟩ | ⟨-, T', hT', hti⟩⟩ := (sys C k σ αη).stepInfo_some hax
    · rw [hcl] at hj; rw [hc] at hs2; omega
    · have hj : (s - 1) / 12 = nO C + i := by rw [hc] at hs2; omega
      rw [hj, hcl, show nO C + i - nO C = i by omega] at hT'
      change (tests C k)[i]? = some T' at hT'
      rw [hT] at hT'
      obtain rfl := Option.some.inj hT'
      rw [hj] at hti
      obtain ⟨-, -, -, -, -, -, -, hlt, -⟩ := GSys.testInfo_some hti
      omega
  by_cases h0 : T.terms.length = 0
  · -- no terms: the center keeps its floor `max 0 (γ c₀) = 0`
    have hib : ¬ i < 2 * nB C := fun hb => by have := hbit hb; omega
    have hbon : bonT ((sys C k σ αη).play Pa).nB tall i = 0 := by
      unfold bonT; exact dif_neg hib
    rw [CPath.Vp_none h.pathOK (hns _ (by rw [hc]; omega) (by omega))]
    rw [fl_eq, hpc, flo_test hT (by rw [hc]; omega) (by rw [hc]; omega)]
    unfold GSys.testFloor
    rw [if_pos h0, if_pos rfl]
    have hnil : T.terms = [] := List.length_eq_zero_iff.1 h0
    unfold tv at htv
    rw [hbon, hnil] at htv
    simp only [List.map_nil, List.sum_nil, add_zero] at htv
    have : T.γ * T.c0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hγ0 (by exact_mod_cast htv)
    rw [max_eq_left this]; simp
  · -- the chain of the test
    have hTV := tests_termV h.hk h.hC hT
    have hTO := termsOK h.hC h.hk hT
    have hmem : ∀ l < T.terms.length, T.terms.getD l t0 ∈ T.terms := fun l hl => by
      rw [List.getD_eq_getElem _ _ hl]; exact List.getElem_mem hl
    have hrow : ∀ l, GSys.stepRow (T.terms.getD l t0).1 (T.terms.getD l t0).2.1 =
        3 * (T.terms.getD l t0).1 + 2 ∨
        GSys.stepRow (T.terms.getD l t0).1 (T.terms.getD l t0).2.1 =
        3 * (T.terms.getD l t0).1 + 3 := fun l => stepRow_mem _ _
    have hinc : ∀ l, l + 1 < T.terms.length →
        GSys.stepRow (T.terms.getD l t0).1 (T.terms.getD l t0).2.1 - 1 <
        GSys.stepRow (T.terms.getD (l + 1) t0).1 (T.terms.getD (l + 1) t0).2.1 - 1 := by
      intro l hl
      have hlt : (T.terms.getD l t0).1 < (T.terms.getD (l + 1) t0).1 := by
        simp only [List.getD_eq_getElem _ _ (show l < T.terms.length by omega),
          List.getD_eq_getElem _ _ hl]
        exact List.pairwise_iff_getElem.1 hTV.1 l (l + 1) (by omega) hl (by omega)
      rcases hrow l with e | e <;> rcases hrow (l + 1) with e' | e' <;> rw [e, e'] <;> omega
    have hd : ∀ l < T.terms.length, ((sys C k σ αη).play Pa).des
        (GSys.stepRow (T.terms.getD l t0).1 (T.terms.getD l t0).2.1 - 1 + 1)
        (GSys.ctr (nO C + i) - T.terms.length + l + 1) = true := by
      intro l hl
      have e : GSys.stepRow (T.terms.getD l t0).1 (T.terms.getD l t0).2.1 - 1 + 1 =
          GSys.stepRow (T.terms.getD l t0).1 (T.terms.getD l t0).2.1 := by
        rcases hrow l with e | e <;> rw [e] <;> omega
      rw [e]
      exact des_iff.2 ⟨_, _, stepInfo_test h hT hl⟩
    -- the partial sums stay above the intermediate floors `-γ ε F`
    have hterm : ∀ l < T.terms.length,
        -8 ≤ ((T.terms.getD l t0).2.1 : ℝ) * u (T.terms.getD l t0).1 := by
      intro l hl
      have h1 : |((T.terms.getD l t0).2.1 : ℝ)| ≤ 4 := by
        have := tests_coef h hT (hmem l hl)
        exact_mod_cast this
      have h2 := hu (T.terms.getD l t0).1
      have : |((T.terms.getD l t0).2.1 : ℝ) * u (T.terms.getD l t0).1| ≤ 8 := by
        rw [abs_mul]
        nlinarith [abs_nonneg ((T.terms.getD l t0).2.1 : ℝ), abs_nonneg (u (T.terms.getD l t0).1)]
      linarith [neg_abs_le (((T.terms.getD l t0).2.1 : ℝ) * u (T.terms.getD l t0).1)]
    have hbon0 := bonT_nonneg ((sys C k σ αη).play Pa).nB tall i
    have hc0' : (-2 : ℝ) ≤ T.c0 := by
      have := (abs_le.1 hc0).1; exact_mod_cast this
    have hF' : (26 : ℝ) ≤ Pa.F := by exact_mod_cast hF
    have hfl : ∀ l, 1 ≤ l → l < T.terms.length →
        (((sys C k σ αη).play Pa).pfl tall (GSys.ctr (nO C + i) - T.terms.length + l) : ℝ) ≤
        CPath.psum ((sys C k σ αη).play Pa) (nSig C k) (lenU αη Pa.ε u)
          (fun s => (((sys C k σ αη).play Pa).pfl tall s : ℝ))
          (GSys.ctr (nO C + i) - T.terms.length)
          (fun l => GSys.stepRow (T.terms.getD l t0).1 (T.terms.getD l t0).2.1 - 1) l := by
      intro l hl1 hl2
      rw [psum_test h tall u hT h0 l hl2.le, fl_eq,
        flo_test hT (by rw [hc]; omega) (by rw [hc]; omega),
        Sys.pbon_none tall fun b e => by
          rw [sc_eq, hc]
          have : (b : ℕ) < nB C := b.isLt
          have := e.isLt
          by_cases hb : i < 2 * nB C
          · have := hbit hb; omega
          · omega]
      unfold GSys.testFloor
      rw [if_neg h0, if_neg (by omega), if_pos ⟨by omega, by rw [hc]; omega⟩]
      have hs : -(8 * (l : ℝ)) ≤ ∑ l' ∈ Finset.range l,
          ((T.terms.getD l' t0).2.1 : ℝ) * u (T.terms.getD l' t0).1 := by
        have := Finset.sum_le_sum (s := Finset.range l) (f := fun _ => (-8 : ℝ))
          (g := fun l' => ((T.terms.getD l' t0).2.1 : ℝ) * u (T.terms.getD l' t0).1)
          (fun l' hl' => hterm l' (by rw [Finset.mem_range] at hl'; omega))
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
        linarith
      have hl3 : (l : ℝ) ≤ 3 := by exact_mod_cast (show l ≤ 3 by omega)
      have key : -(Pa.F : ℝ) ≤ T.c0 + bonT ((sys C k σ αη).play Pa).nB tall i +
          ∑ l' ∈ Finset.range l, ((T.terms.getD l' t0).2.1 : ℝ) * u (T.terms.getD l' t0).1 := by
        linarith
      have := mul_le_mul_of_nonneg_left key hεγ
      push_cast
      linarith
    have hr : T.terms.length = 0 ∨ GSys.stepRow (T.terms.getD (T.terms.length - 1) t0).1
        (T.terms.getD (T.terms.length - 1) t0).2.1 - 1 + 1 ≤ Pa.N - 1 := by
      right
      have ha := (hTO.2 _ (hmem (T.terms.length - 1) (by omega))).2.2
      rcases hrow (T.terms.length - 1) with e | e <;> rw [e] <;> omega
    have hV := CPath.Vp_chain (nS := nSig C k) (U := lenU αη Pa.ε u)
      (fl := fun s => (((sys C k σ αη).play Pa).pfl tall s : ℝ)) (GSys.colUniq _ Pa) h.pathOK hinc
      (hns _ (by rw [hc]; omega) le_rfl) hd hfl le_rfl hr
    rw [show GSys.ctr (nO C + i) - T.terms.length + T.terms.length = GSys.ctr (nO C + i) by
      rw [hc]; omega] at hV
    rw [hV, psum_test h tall u hT h0 _ le_rfl]
    rw [fl_eq, hpc, flo_test hT (by rw [hc]; omega) (by rw [hc]; omega)]
    unfold GSys.testFloor
    rw [if_neg h0, if_neg (by omega), if_neg (by omega)]
    have htv' : T.c0 + bonT ((sys C k σ αη).play Pa).nB tall i +
        ∑ l' ∈ Finset.range T.terms.length,
          ((T.terms.getD l' t0).2.1 : ℝ) * u (T.terms.getD l' t0).1 ≤ 0 := by
      unfold tv at htv
      rw [list_sum_getD _ t0] at htv
      exact htv
    have := mul_nonpos_of_nonneg_of_nonpos hεγ htv'
    simp only [mul_zero, Rat.cast_zero, add_zero]
    exact max_eq_left this

/-! ## Cuts -/

theorem floor_le {ε F c x M : ℝ} (hε : 0 ≤ ε) (hc : |c| ≤ M) (hx : |x| ≤ 2) (hF : 2 * M ≤ F) :
    -(ε * F) ≤ ε * c * x := by
  have h1 : |c * x| ≤ M * 2 := by
    rw [abs_mul]; exact mul_le_mul hc hx (abs_nonneg _) ((abs_nonneg c).trans hc)
  have h2 : -F ≤ c * x := by linarith [neg_abs_le (c * x)]
  have := mul_le_mul_of_nonneg_left h2 hε
  rw [mul_assoc]; linarith

/-- Both join tests of output `p` hold: the join signal is `z = c_v v - c_u u`. -/
theorem join_sig (tall : Fin ((sys C k σ αη).play Pa).nB → Fin 2 → Bool) {u : ℕ → ℝ}
    (htv : ∀ i T, (tests C k)[i]? = some T →
      tv T (bonT ((sys C k σ αη).play Pa).nB tall i) u ≤ 0) {p : ℕ} (hp : p < nO C) :
    u (zS C k p) = (ccv (nC C k) p : ℝ) * u (hY C k p k) - (ccu (nC C k) p : ℝ) * u (hX C k p k) := by
  have t0 := tests_join (C := C) (k := k) hp (show 0 < 2 by omega)
  rw [add_zero] at t0
  have t1 := tests_join (C := C) (k := k) hp (show 1 < 2 by omega)
  have hnb : ((sys C k σ αη).play Pa).nB = nB C := rfl
  have b0 : bonT ((sys C k σ αη).play Pa).nB tall (jBase C k + 2 * p) = 0 := by
    unfold bonT; exact dif_neg (by rw [hnb]; unfold jBase; omega)
  have b1 : bonT ((sys C k σ αη).play Pa).nB tall (jBase C k + 2 * p + 1) = 0 := by
    unfold bonT; exact dif_neg (by rw [hnb]; unfold jBase; omega)
  have a0 := htv _ _ t0
  have a1 := htv _ _ t1
  rw [b0] at a0
  rw [b1] at a1
  simp [tv, joinT] at a0 a1
  linarith

/-- The floors of the four columns of a cut are `-F` (in units of `ε`). -/
theorem flo_cutcol {p : ℕ} (hp : p < nO C) {s : ℕ} (h1 : GSys.ctr p - 1 ≤ s)
    (h2 : s ≤ GSys.ctr p + 2) : (sys C k σ αη).flo Pa.F s = -Pa.F := by
  unfold GSys.flo
  unfold GSys.ctr at h1 h2
  rw [if_neg (by omega), show (s - 1) / 12 = p by omega]
  have hc : (sys C k σ αη).cuts.length = nO C := length_cuts C k
  rw [hc, if_pos hp]
  unfold GSys.cutFloor GSys.ctr
  rw [if_pos (by omega)]

/-- **The values at the four columns of a cut** are the four support values
`-k₁ ε u`, `c_u ε u`, `c_v ε v`, `(c_v - k₄) ε v`. -/
theorem Vp_cut (h : SysPar C k σ αη Pa) (hε : (0 : ℝ) ≤ Pa.ε) (hF : 8 ≤ Pa.F)
    {u : ℕ → ℝ} (hu : ∀ a, |u a| ≤ 2) (tall : Fin ((sys C k σ αη).play Pa).nB → Fin 2 → Bool)
    (htv : ∀ i T, (tests C k)[i]? = some T →
      tv T (bonT ((sys C k σ αη).play Pa).nB tall i) u ≤ 0) {p : ℕ} (hp : p < nO C) :
    Vp ((sys C k σ αη).play Pa) (nSig C k) (lenU αη Pa.ε u)
        (fun s => (((sys C k σ αη).play Pa).pfl tall s : ℝ)) (Pa.N - 1) (GSys.ctr p - 1) =
        -(Pa.ε * (ck1 (nC C k) p : ℝ) * u (hX C k p k)) ∧
      Vp ((sys C k σ αη).play Pa) (nSig C k) (lenU αη Pa.ε u)
        (fun s => (((sys C k σ αη).play Pa).pfl tall s : ℝ)) (Pa.N - 1) (GSys.ctr p) =
        Pa.ε * (ccu (nC C k) p : ℝ) * u (hX C k p k) ∧
      Vp ((sys C k σ αη).play Pa) (nSig C k) (lenU αη Pa.ε u)
        (fun s => (((sys C k σ αη).play Pa).pfl tall s : ℝ)) (Pa.N - 1) (GSys.ctr p + 1) =
        Pa.ε * (ccv (nC C k) p : ℝ) * u (hY C k p k) ∧
      Vp ((sys C k σ αη).play Pa) (nSig C k) (lenU αη Pa.ε u)
        (fun s => (((sys C k σ αη).play Pa).pfl tall s : ℝ)) (Pa.N - 1) (GSys.ctr p + 2) =
        Pa.ε * ((ccv (nC C k) p : ℝ) - (ck4 (nC C k) p : ℝ)) * u (hY C k p k) := by
  have hk := h.hk
  have hrows := h.rows
  have hblk := h.blocks
  have hN : Pa.N = 12 * Pa.m + 6 := rfl
  have hcp : GSys.ctr p = 12 * p + 6 := rfl
  have hcl : (sys C k σ αη).cuts.length = nO C := length_cuts C k
  set iu := hX C k p k with hiu_def
  set iz := zS C k p with hiz_def
  set iv := hY C k p k with hiv_def
  set ε : ℝ := (Pa.ε : ℝ) with hε_def
  set n := nC C k with hn_def
  set fl : ℕ → ℝ := fun s => (((sys C k σ αη).play Pa).pfl tall s : ℝ) with hfl_def
  have hiu := hX_lt C k hp (le_refl k)
  have hiz := zS_lt C k hp
  have hiv := hY_lt C k hp (le_refl k)
  have a1 : iu < iz := by rw [hiu_def, hiz_def, hX_k C hk]; unfold zS; omega
  have a2 : iz < iv := by rw [hiv_def, hiz_def, hY_k C hk]; unfold zS; omega
  -- the designated junctions
  have hcut := fun r s (hs : GSys.ctr p - 1 ≤ s ∧ s ≤ GSys.ctr p + 2) =>
    stepInfo_cut (k := k) (σ := σ) (αη := αη) hp (r := r) hs
  have si0 : (sys C k σ αη).stepInfo (3 * iu + 1 + 1) (GSys.ctr p - 1) = some (iu, .c2 p) := by
    rw [hcut _ _ (by omega)]; unfold GSys.cutInfo; dsimp only; rw [if_pos ⟨by omega, rfl⟩]
  have si1 : (sys C k σ αη).stepInfo (3 * iu + 2 + 1) (GSys.ctr p) = some (iu, .c1 p) := by
    rw [hcut _ _ (by omega)]; unfold GSys.cutInfo; dsimp only
    rw [if_neg (by omega), if_pos ⟨rfl, rfl⟩]
  have si2 : (sys C k σ αη).stepInfo (3 * iz + 2 + 1) (GSys.ctr p + 1) = some (iz, .cz) := by
    rw [hcut _ _ (by omega)]; unfold GSys.cutInfo; dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_pos ⟨rfl, rfl⟩]
  have si3 : (sys C k σ αη).stepInfo (3 * iv + 1 + 1) (GSys.ctr p + 2) = some (iv, .c4 p) := by
    rw [hcut _ _ (by omega)]; unfold GSys.cutInfo; dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ⟨rfl, by omega⟩]
  -- the steps
  have st0 : CPath.stp ((sys C k σ αη).play Pa) (nSig C k) (lenU αη ε u) (3 * iu + 1)
      (GSys.ctr p - 1) = -(ε * (ck1 n p : ℝ) * u iu) := by
    rw [stp_info h ε u si0, if_pos (by omega)]; simp only [ck1, hn_def]; ring
  have st1 : CPath.stp ((sys C k σ αη).play Pa) (nSig C k) (lenU αη ε u) (3 * iu + 2)
      (GSys.ctr p) = ε * (2 * ((TCode.c1 p).val n : ℝ)) * u iu := by
    rw [stp_info h ε u si1, if_neg (by omega)]; ring
  have st2 : CPath.stp ((sys C k σ αη).play Pa) (nSig C k) (lenU αη ε u) (3 * iz + 2)
      (GSys.ctr p + 1) = ε * u iz := by
    rw [stp_info h ε u si2, if_neg (by omega)]; simp only [TCode.val]; push_cast; ring
  have st3 : CPath.stp ((sys C k σ αη).play Pa) (nSig C k) (lenU αη ε u) (3 * iv + 1)
      (GSys.ctr p + 2) = -(ε * (ck4 n p : ℝ) * u iv) := by
    rw [stp_info h ε u si3, if_pos (by omega)]; simp only [ck4, hn_def]; ring
  -- the chain
  set rw := cutRw iu iz iv with hrw
  have r0 : rw 0 = 3 * iu + 1 := by simp [hrw, cutRw]
  have r1 : rw 1 = 3 * iu + 2 := by simp [hrw, cutRw]
  have r2 : rw 2 = 3 * iz + 2 := by simp [hrw, cutRw]
  have r3 : rw 3 = 3 * iv + 1 := by simp [hrw, cutRw]
  have hinc : ∀ l, l + 1 < 4 → rw l < rw (l + 1) := by
    intro l hl
    have : l < 3 := by omega
    interval_cases l
    · rw [r0, r1]; omega
    · rw [r1, r2]; omega
    · rw [r2, r3]; omega
  have hd : ∀ l < 4, ((sys C k σ αη).play Pa).des (rw l + 1) (GSys.ctr p - 2 + l + 1) = true := by
    intro l hl
    refine des_iff.2 ?_
    interval_cases l
    · rw [r0, show GSys.ctr p - 2 + 0 + 1 = GSys.ctr p - 1 by omega]; exact ⟨_, _, si0⟩
    · rw [r1, show GSys.ctr p - 2 + 1 + 1 = GSys.ctr p by omega]; exact ⟨_, _, si1⟩
    · rw [r2, show GSys.ctr p - 2 + 2 + 1 = GSys.ctr p + 1 by omega]; exact ⟨_, _, si2⟩
    · rw [r3, show GSys.ctr p - 2 + 3 + 1 = GSys.ctr p + 2 by omega]; exact ⟨_, _, si3⟩
  have h0 : ¬ CPath.HasStep ((sys C k σ αη).play Pa) (GSys.ctr p - 2) := by
    refine noStep fun r a x hax => ?_
    obtain ⟨-, ⟨-, C', -, hci⟩ | ⟨hj, -⟩⟩ := (sys C k σ αη).stepInfo_some hax
    · rw [show (GSys.ctr p - 2 - 1) / 12 = p by omega] at hci
      rcases GSys.cutInfo_some hci with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;> omega
    · rw [hcl] at hj; omega
  -- the floors
  have hpb : ∀ s, GSys.ctr p - 2 ≤ s → s ≤ GSys.ctr p + 2 →
      ((sys C k σ αη).play Pa).pbon tall s = 0 := fun s h1 h2 =>
    Sys.pbon_none tall fun b e => by rw [sc_eq]; omega
  have fl0 : fl (GSys.ctr p - 2) = 0 := by
    simp only [hfl_def]
    rw [fl_eq, hpb _ le_rfl (by omega), flo_cut hp]; simp
  have flc : ∀ s, GSys.ctr p - 1 ≤ s → s ≤ GSys.ctr p + 2 → fl s = -(ε * Pa.F) := by
    intro s h1 h2
    simp only [hfl_def]
    rw [fl_eq, hpb _ (by omega) h2, flo_cutcol hp h1 h2]; push_cast; ring
  -- the partial sums
  have hj := join_sig tall htv hp
  rw [← hiu_def, ← hiz_def, ← hiv_def, ← hn_def] at hj
  have ps1 : CPath.psum ((sys C k σ αη).play Pa) (nSig C k) (lenU αη ε u) fl (GSys.ctr p - 2)
      rw 1 = -(ε * (ck1 n p : ℝ) * u iu) := by
    rw [CPath.psum_succ, CPath.psum_zero, fl0, r0,
      show GSys.ctr p - 2 + 0 + 1 = GSys.ctr p - 1 by omega, st0, zero_add]
  have ps2 : CPath.psum ((sys C k σ αη).play Pa) (nSig C k) (lenU αη ε u) fl (GSys.ctr p - 2)
      rw 2 = ε * (ccu n p : ℝ) * u iu := by
    rw [CPath.psum_succ, ps1, r1, show GSys.ctr p - 2 + 1 + 1 = GSys.ctr p by omega, st1]
    simp only [ck1, ccu, TCode.val]; push_cast; ring
  have ps3 : CPath.psum ((sys C k σ αη).play Pa) (nSig C k) (lenU αη ε u) fl (GSys.ctr p - 2)
      rw 3 = ε * (ccv n p : ℝ) * u iv := by
    rw [CPath.psum_succ, ps2, r2, show GSys.ctr p - 2 + 2 + 1 = GSys.ctr p + 1 by omega, st2, hj]
    ring
  have ps4 : CPath.psum ((sys C k σ αη).play Pa) (nSig C k) (lenU αη ε u) fl (GSys.ctr p - 2)
      rw 4 = ε * ((ccv n p : ℝ) - (ck4 n p : ℝ)) * u iv := by
    rw [CPath.psum_succ, ps3, r3, show GSys.ctr p - 2 + 3 + 1 = GSys.ctr p + 2 by omega, st3]
    ring
  -- the constants
  have hpn : p < n := lt_of_lt_of_le hp h.nO_le_nC
  have d1 := TCode.mul_dlt_lt hpn
  have d2 := TCode.dlt_pos n
  have d3 := TCode.dlt_le n
  have k1b : |(ck1 n p : ℝ)| ≤ 4 := by
    have : |ck1 n p| ≤ 4 := by
      unfold ck1 TCode.val; rw [abs_le]; constructor <;> nlinarith
    exact_mod_cast this
  have cub : |(ccu n p : ℝ)| ≤ 4 := by
    have : |ccu n p| ≤ 4 := by unfold ccu; rw [abs_le]; constructor <;> nlinarith
    exact_mod_cast this
  have cvb : |(ccv n p : ℝ)| ≤ 4 := by
    have : |ccv n p| ≤ 4 := by unfold ccv; rw [abs_le]; constructor <;> nlinarith
    exact_mod_cast this
  have k4b : |(ccv n p : ℝ) - (ck4 n p : ℝ)| ≤ 4 := by
    have : |ccv n p - ck4 n p| ≤ 4 := by
      unfold ccv ck4 TCode.val; rw [abs_le]; constructor <;> nlinarith
    exact_mod_cast this
  have hF' : 2 * 4 ≤ (Pa.F : ℝ) := by
    have : (8 : ℝ) ≤ Pa.F := by exact_mod_cast hF
    linarith
  -- above the floors
  have g1 : -(ε * Pa.F) ≤ -(ε * (ck1 n p : ℝ) * u iu) := by
    have := floor_le hε (c := -(ck1 n p : ℝ)) (by rwa [abs_neg]) (hu iu) hF'
    linarith
  have g2 : -(ε * Pa.F) ≤ ε * (ccu n p : ℝ) * u iu := floor_le hε cub (hu iu) hF'
  have g3 : -(ε * Pa.F) ≤ ε * (ccv n p : ℝ) * u iv := floor_le hε cvb (hu iv) hF'
  have g4 : -(ε * Pa.F) ≤ ε * ((ccv n p : ℝ) - (ck4 n p : ℝ)) * u iv :=
    floor_le hε k4b (hu iv) hF'
  have hfl : ∀ l, 1 ≤ l → l < 4 → fl (GSys.ctr p - 2 + l) ≤
      CPath.psum ((sys C k σ αη).play Pa) (nSig C k) (lenU αη ε u) fl (GSys.ctr p - 2) rw l := by
    intro l hl1 hl2
    rw [flc _ (by omega) (by omega)]
    interval_cases l
    · rw [ps1]; exact g1
    · rw [ps2]; exact g2
    · rw [ps3]; exact g3
  have hV := fun m (hm : m ≤ 4) (hm1 : 1 ≤ m) =>
    CPath.Vp_chain (r := Pa.N - 1) (GSys.colUniq _ Pa) h.pathOK hinc h0 hd hfl hm
      (Or.inr (by
        have : rw (m - 1) ≤ 3 * iv + 1 := by
          have : m - 1 < 4 := by omega
          interval_cases (m - 1) <;> simp only [r0, r1, r2, r3] <;> omega
        omega))
  have v1 := hV 1 (by omega) le_rfl
  have v2 := hV 2 (by omega) (by omega)
  have v3 := hV 3 (by omega) (by omega)
  have v4 := hV 4 le_rfl (by omega)
  rw [ps1, flc _ (by omega) (by omega), max_eq_right g1,
    show GSys.ctr p - 2 + 1 = GSys.ctr p - 1 by omega] at v1
  rw [ps2, flc _ (by omega) (by omega), max_eq_right g2,
    show GSys.ctr p - 2 + 2 = GSys.ctr p by omega] at v2
  rw [ps3, flc _ (by omega) (by omega), max_eq_right g3,
    show GSys.ctr p - 2 + 3 = GSys.ctr p + 1 by omega] at v3
  rw [ps4, flc _ (by omega) (by omega), max_eq_right g4,
    show GSys.ctr p - 2 + 4 = GSys.ctr p + 2 by omega] at v4
  exact ⟨v1, v2, v3, v4⟩

/-! ## Tips -/

/-- **The values at the tips are `0`**: the posts and the centers of the unused blocks have no
designated junction and floor `0`; the center of a test has value `0` (`Vp_test`). -/
theorem Vp_tip (h : SysPar C k σ αη Pa) (hε : (0 : ℝ) ≤ Pa.ε) (hF : 26 ≤ Pa.F)
    {u : ℕ → ℝ} (hu : ∀ a, |u a| ≤ 2) (tall : Fin ((sys C k σ αη).play Pa).nB → Fin 2 → Bool)
    (htv : ∀ i T, (tests C k)[i]? = some T →
      tv T (bonT ((sys C k σ αη).play Pa).nB tall i) u ≤ 0) :
    ∀ s t, ((sys C k σ αη).play Pa).tip s = some t →
      Vp ((sys C k σ αη).play Pa) (nSig C k) (lenU αη Pa.ε u)
        (fun s => (((sys C k σ αη).play Pa).pfl tall s : ℝ)) (Pa.N - 1) s = 0 := by
  intro s t hst
  change (sys C k σ αη).tip Pa s = some t at hst
  have hcl : (sys C k σ αη).cuts.length = nO C := length_cuts C k
  have hblk := h.blocks
  have hN : Pa.N = 12 * Pa.m + 6 := rfl
  have hnb : ((sys C k σ αη).play Pa).nB = nB C := rfl
  have hlt : 2 * nB C ≤ (tests C k).length := by rw [length_tests]; omega
  unfold GSys.tip at hst
  split_ifs at hst with h0 h1 h2
  · -- the first post
    subst h0
    rw [CPath.Vp_none h.pathOK (fun ⟨r, _, hd⟩ => by
      have := (h.pathOK.des _ _ hd).2.2.1; omega)]
    rw [fl_eq, Sys.pbon_none tall (fun b e => by rw [sc_eq]; omega)]
    simp [GSys.flo]
  · -- the last post
    have hns : ¬ CPath.HasStep ((sys C k σ αη).play Pa) s := noStep fun r a x hax => by
      have := (h.step_pos hax).2.2.2; omega
    rw [CPath.Vp_none h.pathOK hns, fl_eq, Sys.pbon_none tall (fun b e => by
      rw [sc_eq]; have : (b : ℕ) < nB C := b.isLt; have := e.isLt; omega)]
    have hnone : (sys C k σ αη).tests[(s - 1) / 12 - (sys C k σ αη).cuts.length]? = none :=
      List.getElem?_eq_none (by change (tests C k).length ≤ _; rw [hcl]; omega)
    unfold GSys.flo
    rw [if_neg (by omega), if_neg (by rw [hcl]; omega), hnone]
    simp
  · obtain ⟨h6, hj1, hj2⟩ := h2
    rw [hcl] at hj1
    by_cases hjt : s / 12 - nO C < (tests C k).length
    · -- the center of a test
      have hT : (tests C k)[s / 12 - nO C]? = some (tests C k)[s / 12 - nO C] :=
        List.getElem?_eq_getElem hjt
      have hs : s = GSys.ctr (nO C + (s / 12 - nO C)) := by unfold GSys.ctr; omega
      rw [hs]
      exact Vp_test h hε hF hu tall hT (htv _ _ hT)
    · -- the center of an unused block
      have hns : ¬ CPath.HasStep ((sys C k σ αη).play Pa) s := noStep fun r a x hax => by
        obtain ⟨-, ⟨hj, -⟩ | ⟨-, T', hT', -⟩⟩ := (sys C k σ αη).stepInfo_some hax
        · rw [hcl] at hj; omega
        · have := (List.getElem?_eq_some_iff.1 hT').1
          change _ < (tests C k).length at this
          rw [hcl] at this
          omega
      have hnone : (sys C k σ αη).tests[(s - 1) / 12 - (sys C k σ αη).cuts.length]? = none :=
        List.getElem?_eq_none (by change (tests C k).length ≤ _; rw [hcl]; omega)
      rw [CPath.Vp_none h.pathOK hns, fl_eq, Sys.pbon_none tall (fun b e => by
        rw [sc_eq]; omega)]
      unfold GSys.flo
      rw [if_neg (by omega), if_neg (by rw [hcl]; omega), hnone]
      simp

/-! ## Bounds -/

/-- The floors are at most `ε (1024 (F + 2) + 16)` in absolute value. -/
theorem fl_bd (h : SysPar C k σ αη Pa) (hε' : (0 : ℝ) ≤ Pa.ε) (hF : 0 ≤ Pa.F)
    (tall : Fin ((sys C k σ αη).play Pa).nB → Fin 2 → Bool) (s : ℕ) :
    -((Pa.ε : ℝ) * (1024 * (Pa.F + 2))) ≤ (((sys C k σ αη).play Pa).pfl tall s : ℝ) ∧
      (((sys C k σ αη).play Pa).pfl tall s : ℝ) ≤ (Pa.ε : ℝ) * (1024 * (Pa.F + 2) + 16) := by
  have hε : 0 ≤ Pa.ε := by exact_mod_cast hε'
  have h1 := abs_le.1 (abs_flo_le (k := k) (σ := σ) (αη := αη) h.hC hF s)
  obtain ⟨b0, b1⟩ := pbon_bd (C := C) (k := k) (σ := σ) (αη := αη) hε tall s
  have q : -(Pa.ε * (1024 * (Pa.F + 2))) ≤ ((sys C k σ αη).play Pa).pfl tall s ∧
      ((sys C k σ αη).play Pa).pfl tall s ≤ Pa.ε * (1024 * (Pa.F + 2) + 16) := by
    have e : ((sys C k σ αη).play Pa).pfl tall s =
        Pa.ε * (sys C k σ αη).flo Pa.F s + ((sys C k σ αη).play Pa).pbon tall s := rfl
    rw [e]
    constructor <;> nlinarith
  exact ⟨by exact_mod_cast q.1, by exact_mod_cast q.2⟩

/-- The designated steps are at most `4096 ε`. -/
theorem stp_le (h : SysPar C k σ αη Pa) (hε : (0 : ℝ) ≤ Pa.ε) {u : ℕ → ℝ}
    (hu : ∀ a, |u a| ≤ 2) {r s : ℕ} (hd : ((sys C k σ αη).play Pa).des (r + 1) s = true) :
    CPath.stp ((sys C k σ αη).play Pa) (nSig C k) (lenU αη Pa.ε u) r s ≤ Pa.ε * 4096 := by
  obtain ⟨a, x, hax⟩ := des_iff.1 hd
  rw [stp_info h _ u hax]
  have hv := TCode.val_bounds (info_own h.hC h.hk hax).2.1
  have v0 : (0 : ℝ) ≤ (x.val (nC C k) : ℝ) := by
    have := hv.1; exact_mod_cast (by linarith : (0 : ℚ) ≤ x.val (nC C k))
  have v1 : (x.val (nC C k) : ℝ) ≤ 1024 := by exact_mod_cast hv.2
  obtain ⟨u1, u2⟩ := abs_le.1 (hu a)
  have key : (x.val (nC C k) : ℝ) * u a * (if r + 1 = 3 * a + 2 then -1 else 2) ≤ 4096 := by
    split_ifs
    · nlinarith [mul_nonneg v0 (by linarith : (0 : ℝ) ≤ u a + 2)]
    · nlinarith [mul_nonneg v0 (by linarith : (0 : ℝ) ≤ 2 - u a)]
  have := mul_le_mul_of_nonneg_left key hε
  linarith [show (Pa.ε : ℝ) * (x.val (nC C k) : ℝ) * u a * (if r + 1 = 3 * a + 2 then -1 else 2) =
    (Pa.ε : ℝ) * ((x.val (nC C k) : ℝ) * u a * (if r + 1 = 3 * a + 2 then -1 else 2)) by ring]

/-- **The path values and the floors are at most `ε · 1024 (F + 50)` in absolute value.** -/
theorem Vp_bound (h : SysPar C k σ αη Pa) (hε' : (0 : ℝ) ≤ Pa.ε) (hF : 0 ≤ Pa.F)
    {u : ℕ → ℝ} (hu : ∀ a, |u a| ≤ 2) (tall : Fin ((sys C k σ αη).play Pa).nB → Fin 2 → Bool) :
    (∀ s, |(((sys C k σ αη).play Pa).pfl tall s : ℝ)| ≤ (Pa.ε : ℝ) * (1024 * (Pa.F + 50))) ∧
      ∀ r s, |Vp ((sys C k σ αη).play Pa) (nSig C k) (lenU αη Pa.ε u)
        (fun s => (((sys C k σ αη).play Pa).pfl tall s : ℝ)) r s| ≤
        (Pa.ε : ℝ) * (1024 * (Pa.F + 50)) := by
  have hF' : (0 : ℝ) ≤ Pa.F := by exact_mod_cast hF
  have hεF : (0 : ℝ) ≤ Pa.ε * Pa.F := mul_nonneg hε' hF'
  have hg := CPath.gpot_le (nS := nSig C k) (U := lenU αη Pa.ε u)
    (fl := fun s => (((sys C k σ αη).play Pa).pfl tall s : ℝ)) (GSys.colUniq _ Pa) h.pathOK
    (A := (Pa.ε : ℝ) * (1024 * (Pa.F + 2) + 16)) (M := (Pa.ε : ℝ) * 4096) (by positivity)
    (fun s => (fl_bd h hε' hF tall s).2) (fun r s _ hd => stp_le h hε' hu hd)
  refine ⟨fun s => ?_, fun r s => ?_⟩
  · obtain ⟨l1, l2⟩ := fl_bd h hε' hF tall s
    rw [abs_le]; constructor <;> nlinarith
  · have lo := (fl_bd h hε' hF tall s).1
    have lo' := PathVal.fl_le_Vp (L := (sys C k σ αη).play Pa) (nS := nSig C k)
      (U := lenU αη Pa.ε u) (fl := fun s => (((sys C k σ αη).play Pa).pfl tall s : ℝ)) r s
    have hi := (CPath.Vp_le_gpot (nS := nSig C k) (U := lenU αη Pa.ε u)
      (fl := fun s => (((sys C k σ αη).play Pa).pfl tall s : ℝ)) (GSys.colUniq _ Pa)
      h.pathOK r s).trans (hg s)
    have h11 : (((s + 11) % 12 : ℕ) : ℝ) ≤ 11 := by
      have : (s + 11) % 12 ≤ 11 := by omega
      exact_mod_cast this
    have h11' : (((s + 11) % 12 : ℕ) : ℝ) * ((Pa.ε : ℝ) * 4096) ≤ 11 * ((Pa.ε : ℝ) * 4096) :=
      mul_le_mul_of_nonneg_right h11 (by positivity)
    rw [abs_le]; constructor <;> nlinarith

/-- **A column without designated junction keeps its floor** in the layout of a core
instance. -/
theorem Vp_noStep (h : SysPar C k σ αη Pa) {U fl : ℕ → ℝ} {s : ℕ}
    (hs : ¬ CPath.HasStep ((sys C k σ αη).play Pa) s) (r : ℕ) :
    Vp ((sys C k σ αη).play Pa) (nSig C k) U fl r s = fl s :=
  CPath.Vp_none h.pathOK hs r

end Sys

end

end Hull.Per
