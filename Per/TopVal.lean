import Per.PathVal
import Per.CutVal
import Per.PFloor
import Per.SysRes
import Per.CutSupp
import Per.RoofAng

/-!
# The top row of the grid: tips and cut supports

For a placement read through contact inequalities `I : PIneqs` of the layout of a core instance
(with `ReadOK`, `PathOK`), the cells of the top row are at most `2 B` off horizontally (`top_X`)
and at least `Vp - pe` high (`top_Y`). With the floors `pfl` of the placement (the layout floors,
raised under the tall plugs), this gives:

* at the tip of test `i`: a lift of at least `γ ε T⁺` (`tip_lift`), where `T` is the value of the
  test at the core signals `û a = U a / (ε α a)` with the plug bonus on the bit tests;
* at the four top cells of cut `p`: the supporting values of the two cut triangles at the nominal
  cut points `-8 ε u e(θ_p)` and `8 ε v e(θ_{p+1})` (`cut_supp`).

The layout condition `hfs` of `PPlace.ineqsAdj` holds with equality (`flo_slot`).

The errors are `pe ≤ C_p E`, `E = rf + Z` (`pe_le`).
-/

namespace Hull.Per

open Hull.Core Hull.Core.Expand Real

noncomputable section

namespace PIneqs

variable {L : PLay} {nS : ℕ} {A : AncMap L nS} {fl : ℕ → ℝ} {sl : ℕ → Bool} {Mf : ℝ}
  {I : PIneqs L nS A fl sl Mf} {α : ℝ}

theorem top_X (h : I.ReadOK α) (hrow : 3 * nS + 2 ≤ L.N - 1) {s : ℕ} (hs : s < L.N) :
    |I.X s (L.N - 1)| ≤ 2 * I.B α := by
  have := read h hs (r := L.N - 1) (by have := h.N2; omega)
  rwa [xs_un (by omega), sub_zero] at this

theorem top_Y (h : I.ReadOK α) {Ml : ℝ} (hP : PathOK L Ml) {s : ℕ} (hs : s < L.N) :
    Vp L nS I.U fl (L.N - 1) s - I.pe α Ml s ≤ I.Y s (L.N - 1) :=
  path h hP (by have := h.N2; omega) hs

/-- The size of the placement: the right filler and the two posts. -/
def E : ℝ := I.rf + I.Z

theorem E_nonneg (h : I.ReadOK α) : 0 ≤ I.E := by
  have := Z_nonneg h; have := h.rf0; unfold E; linarith

theorem B_le (h : I.ReadOK α) : I.B α ≤ (1 + α) * I.E := by
  have := Z_nonneg h; have := h.rf0; have := h.α0
  unfold B E; nlinarith

theorem pe_le (h : I.ReadOK α) {Ml : ℝ} (hMl : 0 ≤ Ml) (s : ℕ) :
    I.pe α Ml s ≤ (44 * Ml * (1 + α) + Mf) * I.E := by
  have hB := B_le h
  have hB0 := B_nonneg h
  have hE := E_nonneg h
  have hMf := h.Mf0
  have hrf : I.rf ≤ I.E := by have := Z_nonneg h; unfold E; linarith
  have h11 : (((s + 11) % 12 : ℕ) : ℝ) ≤ 11 := by
    have : (s + 11) % 12 ≤ 11 := by omega
    exact_mod_cast this
  unfold pe
  have a1 : (((s + 11) % 12 : ℕ) : ℝ) * (4 * Ml * I.B α) ≤ 11 * (4 * Ml * ((1 + α) * I.E)) :=
    mul_le_mul h11 (by gcongr) (by positivity) (by norm_num)
  have a2 : Mf * I.rf ≤ Mf * I.E := mul_le_mul_of_nonneg_left hrf hMf
  nlinarith

end PIneqs

theorem list_sum_getD {β : Type*} (l : List β) (d : β) (f : β → ℝ) :
    (l.map f).sum = ∑ i ∈ Finset.range l.length, f (l.getD i d) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring

namespace Sys

variable {C : Instance} {k : ℕ} {σ αη : ℚ} {P : LPar}

/-- The floors of the columns of a test block. -/
theorem flo_test {i : ℕ} {T : GTest} (hT : (tests C k)[i]? = some T) {s : ℕ}
    (h1 : 12 * (nO C + i) + 1 ≤ s) (h2 : s ≤ 12 * (nO C + i) + 12) :
    (sys C k σ αη).flo P.F s = GSys.testFloor T (GSys.ctr (nO C + i)) s P.F := by
  unfold GSys.flo
  rw [if_neg (by omega), show (s - 1) / 12 = nO C + i by omega]
  have hc : (sys C k σ αη).cuts.length = nO C := length_cuts C k
  rw [hc, if_neg (by omega), show nO C + i - nO C = i by omega]
  change (match (tests C k)[i]? with
    | some T => GSys.testFloor T (GSys.ctr (nO C + i)) s P.F
    | none => 0) = _
  rw [hT]

/-- The floor two columns left of the center of a cut block is `0`. -/
theorem flo_cut {p : ℕ} (hp : p < nO C) :
    (sys C k σ αη).flo P.F (GSys.ctr p - 2) = 0 := by
  unfold GSys.flo GSys.ctr
  rw [if_neg (by omega), show (12 * p + 6 - 2 - 1) / 12 = p by omega]
  have hc : (sys C k σ αη).cuts.length = nO C := length_cuts C k
  rw [hc, if_pos hp]
  unfold GSys.cutFloor
  rw [if_neg (by omega)]

/-- The slot columns are `≡ 5 (mod 12)`, in the blocks of the bit tests. -/
theorem sc_eq (b : Fin ((sys C k σ αη).play P).nB) (e : Fin 2) :
    ((sys C k σ αη).play P).sc b e = 12 * (nO C + 2 * b + e) + 5 := by
  show GSys.ctr ((sys C k σ αη).cuts.length + 2 * b + e) - 1 = _
  have hc : (sys C k σ αη).cuts.length = nO C := length_cuts C k
  rw [hc]; unfold GSys.ctr; omega

theorem pbon_none (tall : Fin ((sys C k σ αη).play P).nB → Fin 2 → Bool) {s : ℕ}
    (hs : ∀ (b : Fin ((sys C k σ αη).play P).nB) (e : Fin 2), ((sys C k σ αη).play P).sc b e ≠ s) :
    ((sys C k σ αη).play P).pbon tall s = 0 := by
  unfold PLay.pbon
  rcases h : ((sys C k σ αη).play P).oSlot s with _ | be
  · rfl
  · exact absurd (PLay.oSlot_spec h) (hs be.1 be.2)

/-- The core signals read from the length signals `U`. -/
def uhat (αη : ℚ) (ε : ℝ) (U : ℕ → ℝ) (a : ℕ) : ℝ := U a / (ε * ((1 / 4 + αη * a : ℚ) : ℝ))

/-- The plug bonus of test `i`: `1` on a bit test whose slot holds the tall plug. -/
def bonT (nb : ℕ) (tall : Fin nb → Fin 2 → Bool) (i : ℕ) : ℝ :=
  if h : i < 2 * nb then (if tall ⟨i / 2, by omega⟩ ⟨i % 2, by omega⟩ then 1 else 0) else 0

theorem bitT_len (b e : ℕ) : (bitT C b e).terms.length = 1 := by
  unfold bitT; split_ifs <;> rfl

theorem test_bit {i : ℕ} {T : GTest} (hT : (tests C k)[i]? = some T) (hi : i < 2 * nB C) :
    T = bitT C (i / 2) (i % 2) := by
  rcases tests_get C k hT with ⟨-, rfl⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
  · rfl
  · omega
  · omega

/-- **The lift at the tip of a test.** -/
theorem tip_lift (h : SysPar C k σ αη P) {wm fm : ℚ} (ho : ((sys C k σ αη).play P).OutOK wm fm)
    (tall : Fin ((sys C k σ αη).play P).nB → Fin 2 → Bool)
    {A : AncMap ((sys C k σ αη).play P) (nSig C k)}
    {sl : ℕ → Bool} {Mf : ℝ}
    {I : PIneqs ((sys C k σ αη).play P) (nSig C k) A
      (fun s => (((sys C k σ αη).play P).pfl tall s : ℝ)) sl Mf}
    {α Ml : ℝ} (hR : I.ReadOK α) (hP : PIneqs.PathOK ((sys C k σ αη).play P) Ml)
    (hε : (0 : ℝ) < P.ε) {i : ℕ} {T : GTest} (hT : (tests C k)[i]? = some T) :
    (T.γ : ℝ) * P.ε * max 0 (tv T (bonT ((sys C k σ αη).play P).nB tall i) (uhat αη P.ε I.U)) ≤
      I.Y (GSys.ctr (nO C + i)) (P.N - 1) + I.pe α Ml (GSys.ctr (nO C + i)) := by
  have hc : GSys.ctr (nO C + i) = 12 * (nO C + i) + 6 := rfl
  have hi : i < (tests C k).length := (List.getElem?_eq_some_iff.1 hT).1
  have hblk := h.blocks
  have hlen4 := tests_len (k := k) h.hC hT
  have hcN : GSys.ctr (nO C + i) < ((sys C k σ αη).play P).N := by
    show _ < 12 * P.m + 6
    rw [hc]; omega
  have hV := PIneqs.top_Y hR hP hcN
  have hγ := (tests_γc (k := k) h.hC hT).1
  have hγ' : (0 : ℝ) ≤ T.γ := by exact_mod_cast hγ
  have hflo : ∀ s, (((sys C k σ αη).play P).pfl tall s : ℝ) =
      P.ε * ((sys C k σ αη).flo P.F s : ℝ) + ((sys C k σ αη).play P).pbon tall s :=
    fun s => by simp only [PLay.pfl, GSys.play]; push_cast; ring
  have hpc : ((sys C k σ αη).play P).pbon tall (GSys.ctr (nO C + i)) = 0 :=
    Sys.pbon_none tall fun b e => by rw [sc_eq, hc]; omega
  suffices hs : (T.γ : ℝ) * P.ε * max 0 (tv T (bonT ((sys C k σ αη).play P).nB tall i) (uhat αη P.ε I.U)) ≤
      PIneqs.Vp ((sys C k σ αη).play P) (nSig C k) I.U
        (fun s => (((sys C k σ αη).play P).pfl tall s : ℝ)) (P.N - 1) (GSys.ctr (nO C + i)) by
    have : ((sys C k σ αη).play P).N = P.N := rfl
    rw [this] at hV
    linarith
  have hVc := PathVal.fl_le_Vp (L := (sys C k σ αη).play P) (nS := nSig C k) (U := I.U)
    (fl := fun s => (((sys C k σ αη).play P).pfl tall s : ℝ)) (P.N - 1) (GSys.ctr (nO C + i))
  rw [hflo, hpc, Rat.cast_zero, add_zero, flo_test hT (by rw [hc]; omega) (by rw [hc]; omega)]
    at hVc
  by_cases h0 : T.terms.length = 0
  · -- no terms: the center floor is `max 0 (γ c₀)`
    have hib : ¬ i < 2 * nB C := fun hb => by
      have := test_bit hT hb; rw [this, bitT_len] at h0; omega
    have hbon : bonT ((sys C k σ αη).play P).nB tall i = 0 := by
      unfold bonT; exact dif_neg hib
    have hnil : T.terms = [] := List.length_eq_zero_iff.1 h0
    unfold GSys.testFloor at hVc
    rw [if_pos h0, if_pos rfl] at hVc
    unfold tv
    rw [hbon, hnil]
    simp only [List.map_nil, List.sum_nil, add_zero]
    have e : (T.γ : ℝ) * P.ε * max 0 (T.c0 : ℝ) = P.ε * ((max 0 (T.γ * T.c0) : ℚ) : ℝ) := by
      push_cast
      rw [mul_comm (T.γ : ℝ) P.ε, mul_assoc, mul_max_of_nonneg _ _ hγ', mul_zero]
    rw [e]; exact hVc
  · -- the center floor is `0`, the start column floor is `γ ε (c₀ + bonus)`
    unfold GSys.testFloor at hVc
    rw [if_neg h0, if_neg (by rw [hc]; omega), if_neg (by omega)] at hVc
    simp only [Rat.cast_zero, mul_zero] at hVc
    have hVt := tip_val h hT I.U (fun s => (((sys C k σ αη).play P).pfl tall s : ℝ))
    have hst : (((sys C k σ αη).play P).pfl tall (GSys.ctr (nO C + i) - T.terms.length) : ℝ) =
        T.γ * P.ε * (T.c0 + bonT ((sys C k σ αη).play P).nB tall i) := by
      rw [hflo, flo_test hT (by rw [hc]; omega) (by rw [hc]; omega)]
      unfold GSys.testFloor
      rw [if_neg h0, if_pos rfl]
      by_cases hib : i < 2 * nB C
      · have hTb := test_bit hT hib
        have hl1 : T.terms.length = 1 := by rw [hTb, bitT_len]
        have hb : i / 2 < ((sys C k σ αη).play P).nB := by show i / 2 < nB C; omega
        have he : i % 2 < 2 := by omega
        have hsc : GSys.ctr (nO C + i) - T.terms.length =
            ((sys C k σ αη).play P).sc ⟨i / 2, hb⟩ ⟨i % 2, he⟩ := by
          rw [sc_eq, hl1, hc]; simp only; omega
        have hpb : ((sys C k σ αη).play P).pbon tall
            (((sys C k σ αη).play P).sc ⟨i / 2, hb⟩ ⟨i % 2, he⟩) =
              if tall ⟨i / 2, hb⟩ ⟨i % 2, he⟩ then ((sys C k σ αη).play P).ht else 0 := by
          unfold PLay.pbon; rw [ho.oSlot_eq]
        have hbon : bonT ((sys C k σ αη).play P).nB tall i =
            if tall ⟨i / 2, hb⟩ ⟨i % 2, he⟩ then 1 else 0 := by
          unfold bonT; exact dif_pos hib
        rw [hsc, hpb, hbon, hTb]
        have hht : ((sys C k σ αη).play P).ht = P.ε * 16 := rfl
        unfold bitT
        split_ifs <;> simp_all <;> ring
      · have hbon : bonT ((sys C k σ αη).play P).nB tall i = 0 := by
          unfold bonT; exact dif_neg hib
        rw [Sys.pbon_none tall fun b e => by
          rw [sc_eq, hc]; have := b.isLt; have : (b : ℕ) < nB C := this; omega, hbon]
        push_cast; ring
    have hsum : (T.γ : ℝ) * P.ε * tv T (bonT ((sys C k σ αη).play P).nB tall i) (uhat αη P.ε I.U) =
        (((sys C k σ αη).play P).pfl tall (GSys.ctr (nO C + i) - T.terms.length) : ℝ) +
          ∑ l ∈ Finset.range T.terms.length,
            (T.γ : ℝ) * ((T.terms.getD l t0).2.1 : ℝ) * I.U (T.terms.getD l t0).1 /
              ((1 / 4 + αη * (T.terms.getD l t0).1 : ℚ) : ℝ) := by
      rw [hst]
      unfold tv
      rw [list_sum_getD _ t0, mul_add, Finset.mul_sum]
      have hε0 : (P.ε : ℝ) ≠ 0 := hε.ne'
      have hα : ∀ a : ℕ, ((1 / 4 + αη * a : ℚ) : ℝ) ≠ 0 := fun a => by
        have : (0 : ℚ) < 1 / 4 + αη * a := by have := h.αη0; positivity
        exact_mod_cast this.ne'
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      unfold uhat
      have := hα (T.terms.getD l t0).1
      field_simp
    have hmax : (T.γ : ℝ) * P.ε * max 0 (tv T (bonT ((sys C k σ αη).play P).nB tall i)
        (uhat αη P.ε I.U)) = max 0 ((T.γ : ℝ) * P.ε *
          tv T (bonT ((sys C k σ αη).play P).nB tall i) (uhat αη P.ε I.U)) := by
      rw [mul_max_of_nonneg _ _ (mul_nonneg hγ' hε.le), mul_zero]
    rw [hmax, hsum]
    exact max_le hVc hVt

/-- The floor of a slot column is minus the raise of its taller plug: `flo (sc b e) + sh b e = 0`
(the layout condition `hfs` of `PPlace.ineqsAdj`). -/
theorem flo_slot (b : Fin ((sys C k σ αη).play P).nB) (e : Fin 2) :
    ((sys C k σ αη).play P).flo (((sys C k σ αη).play P).sc b e) +
      ((sys C k σ αη).play P).sh b e = 0 := by
  have hb : (b : ℕ) < nB C := b.isLt
  have he := e.isLt
  have hi : 2 * (b : ℕ) + e < (tests C k).length := by rw [length_tests]; omega
  have hT : (tests C k)[2 * (b : ℕ) + e]? = some (tests C k)[2 * (b : ℕ) + e] :=
    List.getElem?_eq_getElem hi
  have hTb := test_bit hT (by omega)
  rw [show (2 * (b : ℕ) + e) / 2 = b by omega, show (2 * (b : ℕ) + e) % 2 = e by omega] at hTb
  have hfl : ((sys C k σ αη).play P).flo (((sys C k σ αη).play P).sc b e) =
      P.ε * (sys C k σ αη).flo P.F (((sys C k σ αη).play P).sc b e) := rfl
  rw [hfl, flo_test hT (by rw [sc_eq]; omega) (by rw [sc_eq]; omega), hTb]
  unfold GSys.testFloor
  rw [bitT_len, if_neg (by omega), if_pos (by rw [sc_eq]; simp only [GSys.ctr]; omega)]
  show _ + (if e = 1 then P.ε * 16 else 0) = 0
  unfold bitT
  rcases Fin.exists_fin_two.mp ⟨e, rfl⟩ with h | h <;> subst h <;> simp

/-- **The supports of the cut triangles.** At the four top cells of cut `p`, the supporting
values of the two triangles at the nominal points `-8 ε u e(θ_p)` (left) and `8 ε v e(θ_{p+1})`
(right) are at least the read values, up to the path error, the horizontal travel, and (on the
right) the join residual `J = |c_u u + z - c_v v|`. -/
theorem cut_supp (h : SysPar C k σ αη P) (hrp : RoofPar (sys C k σ αη) P)
    (tall : Fin ((sys C k σ αη).play P).nB → Fin 2 → Bool)
    {A : AncMap ((sys C k σ αη).play P) (nSig C k)} {sl : ℕ → Bool} {Mf : ℝ}
    {I : PIneqs ((sys C k σ αη).play P) (nSig C k) A
      (fun s => (((sys C k σ αη).play P).pfl tall s : ℝ)) sl Mf}
    {α Ml : ℝ} (hR : I.ReadOK α) (hP : PIneqs.PathOK ((sys C k σ αη).play P) Ml)
    (hε : (0 : ℝ) < P.ε) {p : ℕ} (hp : p < nO C) :
    let ε : ℝ := P.ε
    let u := uhat αη ε I.U (hX C k p k)
    let z := uhat αη ε I.U (zS C k p)
    let v := uhat αη ε I.U (hY C k p k)
    let θ := θr (sys C k σ αη) P p
    let θ' := θr (sys C k σ αη) P (p + 1)
    let fL : ℝ := cfL (nC C k) p (cutT σ p)
    let gL : ℝ := cgL (nC C k) p (cutT σ p)
    let gR : ℝ := cgR (nC C k) p (cutT σ (p + 1))
    let fR : ℝ := cfR (nC C k) p (cutT σ (p + 1))
    let c := GSys.ctr p
    let J := abs ((ccu (nC C k) p : ℝ) * u + z - (ccv (nC C k) p : ℝ) * v)
    let B := I.B α
    let N1 := P.N - 1;
    -(8 * ε * u) * sin θ + fL * (-(8 * ε * u) * cos θ) - (I.pe α Ml (c - 1) + fL * (2 * B)) ≤
        I.Y (c - 1) N1 + fL * I.X (c - 1) N1 ∧
      -(8 * ε * u) * sin θ - gL * (-(8 * ε * u) * cos θ) - (I.pe α Ml c + gL * (2 * B)) ≤
        I.Y c N1 - gL * I.X c N1 ∧
      8 * ε * v * sin θ' + gR * (8 * ε * v * cos θ') - (I.pe α Ml (c + 1) + gR * (2 * B) + ε * J) ≤
        I.Y (c + 1) N1 + gR * I.X (c + 1) N1 ∧
      8 * ε * v * sin θ' - fR * (8 * ε * v * cos θ') - (I.pe α Ml (c + 2) + fR * (2 * B) + ε * J) ≤
        I.Y (c + 2) N1 - fR * I.X (c + 2) N1 := by
  intro ε u z v θ θ' fL gL gR fR c J B N1
  have hblk := h.blocks
  have hrows := h.rows
  have hN : ((sys C k σ αη).play P).N = P.N := rfl
  have hcN : c + 2 < P.N := by simp only [c, GSys.ctr, LPar.N]; omega
  have hrow : 3 * nSig C k + 2 ≤ ((sys C k σ αη).play P).N - 1 := by rw [hN]; omega
  have hcuts : (sys C k σ αη).cuts.length = nO C := length_cuts C k
  -- the angles
  have ht : ∀ j ≤ nO C, (sys C k σ αη).tIn P.D j = cutT σ j := fun j hj =>
    GSys.tIn_of_le _ _ (by rw [hcuts]; exact hj)
  have hθ : θ = 4 * arctan ((cutT σ p : ℚ) : ℝ) := by
    simp only [θ, θr, ht p hp.le]
  have hθ' : θ' = 4 * arctan ((cutT σ (p + 1) : ℚ) : ℝ) := by
    simp only [θ', θr, ht (p + 1) hp]
  have hpm : p + 1 ≤ P.m := by omega
  have hedc : ∀ j, j ≤ p + 1 → edc (cutT σ j) ≠ 0 := fun j hj => by
    have h1 := hrp.abs_tIn_le_real (j := j) (by omega)
    have h2 := hrp.angP_le
    rw [ht j (by omega)] at h1
    have h3 : |((cutT σ j : ℚ) : ℝ)| ≤ 1 / 3 := by linarith
    have h4 : ((cutT σ j : ℚ) : ℝ) ^ 2 ≤ 1 / 8 := by
      have := sq_abs ((cutT σ j : ℚ) : ℝ)
      nlinarith [abs_nonneg ((cutT σ j : ℚ) : ℝ)]
    have h5 : cutT σ j ^ 2 ≤ (1 / 8 : ℚ) := by
      have : ((cutT σ j ^ 2 : ℚ) : ℝ) ≤ ((1 / 8 : ℚ) : ℝ) := by push_cast; exact h4
      exact_mod_cast this
    exact (edc_pos h5).ne'
  obtain ⟨aL1, aL2⟩ := cutL_alg (nC C k) p (hedc p (by omega)) ε u
  obtain ⟨aR1, aR2⟩ := cutR_alg (nC C k) p (hedc (p + 1) le_rfl) ε v
  rw [← hθ] at aL1 aL2
  rw [← hθ'] at aR1 aR2
  -- the slopes
  have hsl := h.cutSlopes
  have hpn : p < nC C k := lt_of_lt_of_le hp h.nO_le_nC
  have sfL : (0 : ℝ) ≤ fL := by have := (hsl.fL p hpn).1; simp only [fL]; exact_mod_cast (by linarith)
  have sgL : (0 : ℝ) ≤ gL := by have := (hsl.gL p hpn).1; simp only [gL]; exact_mod_cast (by linarith)
  have sgR : (0 : ℝ) ≤ gR := by have := (hsl.gR p hpn).1; simp only [gR]; exact_mod_cast (by linarith)
  have sfR : (0 : ℝ) ≤ fR := by have := (hsl.fR p hpn).1; simp only [fR]; exact_mod_cast (by linarith)
  -- the read values
  have hS : ∀ a, I.U a / ((1 / 4 + αη * a : ℚ) : ℝ) = ε * uhat αη ε I.U a := fun a => by
    unfold uhat
    have : (0 : ℚ) < 1 / 4 + αη * a := by have := h.αη0; positivity
    have : ((1 / 4 + αη * a : ℚ) : ℝ) ≠ 0 := by exact_mod_cast this.ne'
    have hε0 : ε ≠ 0 := hε.ne'
    field_simp
  obtain ⟨v1, v2, v3, v4⟩ := cut_val h hp I.U (fun s => (((sys C k σ αη).play P).pfl tall s : ℝ))
  have hfl0 : (((sys C k σ αη).play P).pfl tall (GSys.ctr p - 2) : ℝ) = 0 := by
    have hpb : ((sys C k σ αη).play P).pbon tall (GSys.ctr p - 2) = 0 :=
      Sys.pbon_none tall fun b e => by rw [sc_eq]; simp only [GSys.ctr]; omega
    have hfl : (((sys C k σ αη).play P).pfl tall (GSys.ctr p - 2) : ℝ) =
        P.ε * ((sys C k σ αη).flo P.F (GSys.ctr p - 2) : ℝ) +
          ((sys C k σ αη).play P).pbon tall (GSys.ctr p - 2) := by
      simp only [PLay.pfl, GSys.play]; push_cast; ring
    rw [hfl, hpb, flo_cut hp]; simp
  simp only [hS, hfl0, zero_add, zero_sub] at v1 v2 v3 v4
  have hc1 : c - 1 < ((sys C k σ αη).play P).N := by rw [hN]; omega
  have hc0 : c < ((sys C k σ αη).play P).N := by rw [hN]; omega
  have hc2 : c + 1 < ((sys C k σ αη).play P).N := by rw [hN]; omega
  have hc3 : c + 2 < ((sys C k σ αη).play P).N := by rw [hN]; omega
  have y1 := PIneqs.top_Y hR hP hc1
  have y2 := PIneqs.top_Y hR hP hc0
  have y3 := PIneqs.top_Y hR hP hc2
  have y4 := PIneqs.top_Y hR hP hc3
  have x1 := abs_le.1 (PIneqs.top_X hR hrow hc1)
  have x2 := abs_le.1 (PIneqs.top_X hR hrow hc0)
  have x3 := abs_le.1 (PIneqs.top_X hR hrow hc2)
  have x4 := abs_le.1 (PIneqs.top_X hR hrow hc3)
  rw [hN] at y1 y2 y3 y4 x1 x2 x3 x4
  have hJ0 := mul_le_mul_of_nonneg_left
    (neg_abs_le ((ccu (nC C k) p : ℝ) * u + z - (ccv (nC C k) p : ℝ) * v)) hε.le
  have m1 := mul_le_mul_of_nonneg_left x1.1 sfL
  have m2 := mul_le_mul_of_nonneg_left x2.2 sgL
  have m3 := mul_le_mul_of_nonneg_left x3.1 sgR
  have m4 := mul_le_mul_of_nonneg_left x4.2 sfR
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [aL1]; linarith
  · rw [aL2]; linarith
  · rw [aR1]; linarith
  · rw [aR2]; linarith

end Sys

end

end Hull.Per
