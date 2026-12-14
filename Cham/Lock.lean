import Cham.LockCnf

/-!
# The locking lemma (lem:lock)

Template pieces given by integer half-planes, with a unique tiling up to a common translation,
are pinned down quantitatively: replacing them by convex pieces within sup-Hausdorff distance
`ρ`, any placement with disjoint interiors, one piece fixed and hull area at most `A + ρ`
moves every piece by less than `1 / E`.
-/

namespace Hull.Cham

open MeasureTheory Set Metric

noncomputable section

variable {N : ℕ}

/-- The template piece `i`. -/
def Kset (K : Fin N → HRep) (i : Fin N) : Set P := {x | Outer (K i) 0 0 x}

/-- The translate of a set. -/
def Shift (S : Set P) (t : P) : Set P := {x | x - t ∈ S}

theorem shift_eq (S : Set P) (t : P) : Shift S t = (fun x => x + -t) ⁻¹' S := by
  ext x; simp [Shift, sub_eq_add_neg]

theorem shift_eq_image (S : Set P) (t : P) : Shift S t = (fun x => x + t) '' S := by
  ext x; simp only [Shift, mem_setOf_eq, mem_image]
  exact ⟨fun h => ⟨x - t, h, by abel⟩, by rintro ⟨y, hy, rfl⟩; simpa using hy⟩

theorem volume_shift (S : Set P) (t : P) : volume (Shift S t) = volume S := by
  rw [shift_eq, measure_preimage_add_right]

theorem convex_shift {S : Set P} (hS : Convex ℝ S) (t : P) : Convex ℝ (Shift S t) := by
  intro x hx y hy a b ha hb hab
  simp only [Shift, mem_setOf_eq] at hx hy ⊢
  convert hS hx hy ha hb hab using 1
  calc a • x + b • y - t = a • x + b • y - (a + b) • t := by rw [hab, one_smul]
    _ = a • (x - t) + b • (y - t) := by module

theorem shift_zero (S : Set P) : Shift S 0 = S := by ext x; simp [Shift]

theorem outer_zero_iff (L : HRep) (x : P) : Outer L 0 0 x ↔ ∀ p ∈ L, dotZ p.1 x ≤ p.2 := by
  simp [Outer]

/-- A point within `q` of a piece satisfies its outward-moved half-planes. -/
theorem outer_of_near {L : HRep} {t z m : P} {q : ℝ} (hz : Outer L 0 0 z) (hm : ‖m - t - z‖ ≤ q) :
    Outer L t q m := by
  intro p hp
  have h1 := hz p hp
  simp only [sub_zero, zero_mul, add_zero] at h1
  have h2 := abs_dotZ_le p.1 (m - t - z)
  have h3 : dotZ p.1 (m - t) = dotZ p.1 z + dotZ p.1 (m - t - z) := by
    rw [← dotZ_add]; congr 1; abel
  have hl : (0 : ℝ) ≤ l1 p.1 := by unfold l1; positivity
  have h4 : (l1 p.1 : ℝ) * ‖m - t - z‖ ≤ q * l1 p.1 := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right hm hl
  rw [h3]
  linarith [(abs_le.1 h2).2]

/-- A perturbed piece still contains a square of half the radius. -/
theorem ball_subset_perturbed {S K' : Set P} (hcl : IsClosed K') (hc : Convex ℝ K') {x : P}
    {r ρ : ℝ} (hρ : 0 ≤ ρ) (hρr : ρ ≤ r) (hball : closedBall x (2 * r) ⊆ S)
    (hS : S ⊆ Thick K' ρ) : closedBall x r ⊆ K' := by
  intro y hy
  refine mem_of_thick hcl hc hρ fun b hb => hS (hball ?_)
  rw [mem_closedBall, dist_eq_norm] at hy ⊢
  calc ‖y + b - x‖ = ‖(y - x) + b‖ := by congr 1; abel
    _ ≤ ‖y - x‖ + ‖b‖ := norm_add_le _ _
    _ ≤ 2 * r := by linarith

theorem isOpen_inner (L : HRep) (t : P) (q : ℝ) : IsOpen {x | Inner L t q x} := by
  simp only [Inner, setOf_forall]
  exact (List.finite_toSet L).isOpen_biInter fun p _ =>
    isOpen_lt (by unfold dotZ; fun_prop) continuous_const

/-- With tolerance at least `ρ`, the inward-moved piece lies inside the perturbed piece. -/
theorem inner_subset_interior {L : HRep} {K' : Set P} (hcl : IsClosed K') (hc : Convex ℝ K')
    {t : P} {ρ q : ℝ} (hρ : 0 ≤ ρ) (hρq : ρ ≤ q) (hin : {x | Outer L 0 0 x} ⊆ Thick K' ρ) :
    {x | Inner L t q x} ⊆ interior (Shift K' t) := by
  refine interior_maximal (fun x hx => ?_) (isOpen_inner L t q)
  refine mem_of_thick hcl hc hρ fun b hb => hin fun p hp => ?_
  have h1 := hx p hp
  have h2 := abs_dotZ_le p.1 b
  have hl : (0 : ℝ) ≤ l1 p.1 := by unfold l1; positivity
  have h3 : (l1 p.1 : ℝ) * ‖b‖ ≤ q * l1 p.1 := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hb.trans hρq) hl
  simp only [sub_zero, zero_mul, add_zero, dotZ_add]
  linarith [(abs_le.1 h2).2]

/-- **The uncovered region is thin**: if the part of a convex set `H` outside a measurable set
`U ⊆ H` has area at most `X`, then every point of `H` is within `h` of `U`, provided a
homothetic copy of `H` of ratio `h / (2 D)` has area above `X`. -/
theorem near_union {U H : Set P} (hU : MeasurableSet U) (hUH : U ⊆ H) (hH : Convex ℝ H)
    (hfin : volume H ≠ ⊤) {D a₀ X h : ℝ} (hD : 0 < D) (hdiam : ∀ w ∈ H, ∀ p ∈ H, ‖w - p‖ ≤ D)
    (ha₀ : a₀ ≤ (volume H).toReal) (hX : (volume H).toReal - (volume U).toReal ≤ X)
    (hh : 0 < h) (hh2 : h ≤ 2 * D) (hsmall : X < (h / (2 * D)) ^ 2 * a₀) :
    ∀ p ∈ H, ∃ u ∈ U, ‖p - u‖ < h := by
  intro p hp
  by_contra hno
  push Not at hno
  set s := h / (2 * D) with hs
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := by rw [hs, div_le_one (by positivity)]; exact hh2
  set C := AffineMap.homothety p s '' H
  have hCH : C ⊆ H := homothety_subset hH hp hs0 hs1
  have hdisj : Disjoint U C := by
    rw [Set.disjoint_left]
    rintro u hu ⟨w, hw, rfl⟩
    have := hno _ hu
    rw [AffineMap.homothety_apply] at this
    simp only [vsub_eq_sub, vadd_eq_add, sub_add_cancel_right, norm_neg, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hs0] at this
    have h1 : s * ‖w - p‖ ≤ s * D := mul_le_mul_of_nonneg_left (hdiam w hw p hp) hs0
    have h2 : s * D = h / 2 := by rw [hs]; field_simp
    linarith
  have hsum : volume U + volume C ≤ volume H := by
    rw [← measure_union' hdisj hU]; exact measure_mono (union_subset hUH hCH)
  have hC : volume C = ENNReal.ofReal (s ^ 2) * volume H := volume_homothety p s H
  have hUfin : volume U ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono hUH)
  have hCfin : volume C ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono hCH)
  have hreal : (volume U).toReal + (volume C).toReal ≤ (volume H).toReal := by
    rw [← ENNReal.toReal_add hUfin hCfin]; exact ENNReal.toReal_mono hfin hsum
  rw [hC, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hreal
  have : s ^ 2 * a₀ ≤ s ^ 2 * (volume H).toReal :=
    mul_le_mul_of_nonneg_left ha₀ (by positivity)
  linarith

theorem norm_vec2_le {a b r : ℝ} (ha : |a| ≤ r) (hb : |b| ≤ r) : ‖(![a, b] : P)‖ ≤ r := by
  have hr : 0 ≤ r := (abs_nonneg a).trans ha
  refine (pi_norm_le_iff_of_nonneg hr).2 fun c => ?_
  fin_cases c <;> simpa

theorem mem_ball_add {p w : P} {r : ℝ} (hw : ‖w‖ ≤ r) : p + w ∈ closedBall p r := by
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hw

theorem mem_ball_sub {p w : P} {r : ℝ} (hw : ‖w‖ ≤ r) : p - w ∈ closedBall p r := by
  rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hw

theorem volume_closedBall_P (a : P) {r : ℝ} (hr : 0 ≤ r) :
    volume (closedBall a r) = ENNReal.ofReal ((2 * r) ^ 2) := by
  rw [Real.volume_pi_closedBall a hr]; simp

/-- Two squares of radius `r` in a convex set of area at most `V` are close in each
coordinate. -/
theorem coord_bound {H : Set P} (hH : Convex ℝ H) {p p' : P} {r V : ℝ} (hr : 0 < r)
    (hp : closedBall p r ⊆ H) (hp' : closedBall p' r ⊆ H) (hV : volume H ≤ ENNReal.ofReal V)
    (hV0 : 0 ≤ V) (c : Fin 2) : 2 * r * |(p' - p) c| ≤ V := by
  have hr0 : |(0 : ℝ)| ≤ r := by simpa using hr.le
  have hrr : |r| ≤ r := (abs_of_pos hr).le
  have key : ∀ e : P, ‖e‖ ≤ r → ENNReal.ofReal |(p' - p) 0 * (2 • e) 1 - (p' - p) 1 * (2 • e) 0|
      ≤ volume H := fun e he => by
    refine volume_ge_parallelogram hH (p - e) (p' - p) (2 • e) (hp (mem_ball_sub he)) ?_ ?_ ?_
    · have := hp' (mem_ball_sub he); convert this using 1; abel
    · have := hp (mem_ball_add he); convert this using 1; module
    · have := hp' (mem_ball_add he); convert this using 1; module
  have hle : ∀ x : ℝ, ENNReal.ofReal x ≤ volume H → x ≤ V := fun x hx =>
    (ENNReal.ofReal_le_ofReal_iff hV0).1 (hx.trans hV)
  fin_cases c
  · have := hle _ (key ![0, r] (norm_vec2_le hr0 hrr))
    simp only [Pi.smul_apply, Matrix.cons_val_one, Matrix.cons_val_zero, nsmul_eq_mul,
      Nat.cast_ofNat, mul_zero, sub_zero, abs_mul, abs_of_pos hr] at this
    simp only [Fin.zero_eta, Fin.isValue]
    rw [abs_two] at this; linarith
  · have := hle _ (key ![r, 0] (norm_vec2_le hrr hr0))
    simp only [Pi.smul_apply, Matrix.cons_val_one, Matrix.cons_val_zero, nsmul_eq_mul,
      Nat.cast_ofNat, mul_zero, zero_sub, abs_neg, abs_mul, abs_of_pos hr] at this
    simp only [Fin.mk_one, Fin.isValue]
    rw [abs_two] at this; linarith

/-- The parameter point with tolerance `q` and translations `t`. -/
def mkY (q : ℝ) (t : Fin N → P) : Fin (dim N) → ℝ := fun j => (ev.symm j).elim q fun ic => t ic.1 ic.2

theorem qOf_mkY (q : ℝ) (t : Fin N → P) : qOf (mkY q t) = q := by simp [qOf, mkY]

theorem tOf_mkY (q : ℝ) (t : Fin N → P) (i : Fin N) : tOf (mkY q t) i = t i := by
  funext c; simp [tOf, mkY]

/-! ## Constants -/

/-- The total area of the template pieces. -/
def Aof (K : Fin N → HRep) : ℝ := ∑ i, (volume (Kset K i)).toReal

/-- A bound on the translations. -/
def Tb (K : Fin N → HRep) (r Rb : ℝ) : ℝ := 2 * Rb + (Aof K + 1) / (2 * r)

/-- A bound on the diameter of the hull. -/
def Dl (K : Fin N → HRep) (r Rb : ℝ) : ℝ := 2 * (Rb + 1 + Tb K r Rb)

/-- The uncovered area is at most `C0 ρ`. -/
def C0 (N : ℕ) (r Rb : ℝ) : ℝ := 1 + 12 * N * (Rb + 1) ^ 2 / r

theorem Mt_pos (E M0 : ℕ) (h1 : 1 ≤ M0) : (0 : ℝ) < Mt E M0 := by
  have := coef_le E M0; exact_mod_cast (by omega : 0 < Mt E M0)

theorem q₀_pos (N E M0 : ℕ) (h1 : 1 ≤ M0) : 0 < q₀ N E M0 :=
  div_pos one_pos (mul_pos (by positivity) (pow_pos (Mt_pos E M0 h1) _))

theorem q₀_le_one (N E M0 : ℕ) (h1 : 1 ≤ M0) : q₀ N E M0 ≤ 1 := by
  have hM : (1 : ℝ) ≤ Mt E M0 := by
    have := coef_le E M0; exact_mod_cast (by omega : 1 ≤ Mt E M0)
  have hf : (1 : ℝ) ≤ (dim N).factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
  unfold q₀
  rw [div_le_one (by have := Mt_pos E M0 h1; positivity)]
  exact one_le_mul_of_one_le_of_one_le hf (one_le_pow₀ hM)

/-- **The locking lemma.** -/
theorem lock (K : Fin N → HRep) (i₀ : Fin N) (E M0 : ℕ) (hK : NBound K M0) (h1 : 1 ≤ M0)
    (hU : Unique K i₀) (xc : Fin N → P) (r Rb : ℝ) (hr : 0 < r)
    (hball : ∀ i, closedBall (xc i) (2 * r) ⊆ Kset K i) (hRb : ∀ i, Kset K i ⊆ closedBall 0 Rb)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρr : ρ ≤ r) (hρq : 4 * ρ < q₀ N E M0)
    (hρC : 4 * Dl K r Rb ^ 2 * C0 N r Rb * ρ < q₀ N E M0 ^ 2 * r ^ 2)
    (K' : Fin N → Set P) (hc : ∀ i, Convex ℝ (K' i)) (hcpt : ∀ i, IsCompact (K' i))
    (hout : ∀ i, K' i ⊆ Thick (Kset K i) ρ) (hin : ∀ i, Kset K i ⊆ Thick (K' i) ρ)
    (t : Fin N → P)
    (hdisj : ∀ i j, i ≠ j →
      Disjoint (interior (Shift (K' i) (t i))) (interior (Shift (K' j) (t j))))
    (ht0 : t i₀ = 0)
    (harea : volume (convexHull ℝ (⋃ i, Shift (K' i) (t i))) ≤ ENNReal.ofReal (Aof K + ρ)) :
    ∀ i c, (E : ℝ) * |t i c| < 1 := by
  set q0 := q₀ N E M0 with hq0def
  have hq0pos : 0 < q0 := q₀_pos N E M0 h1
  have hq01 : q0 ≤ 1 := q₀_le_one N E M0 h1
  have hcl : ∀ i, IsClosed (K' i) := fun i => (hcpt i).isClosed
  have hballK : ∀ i, closedBall (xc i) r ⊆ K' i := fun i =>
    ball_subset_perturbed (hcl i) (hc i) hρ0.le hρr (hball i) (hin i)
  set S : Fin N → Set P := fun i => Shift (K' i) (t i) with hSdef
  set U := ⋃ i, S i with hUdef
  set H := convexHull ℝ U with hHdef
  have hUH : U ⊆ H := subset_convexHull ℝ U
  have hHc : Convex ℝ H := convex_convexHull ℝ U
  have hSU : ∀ i, S i ⊆ U := fun i => subset_iUnion S i
  have hScpt : ∀ i, IsCompact (S i) := fun i => by
    simp only [hSdef]; rw [shift_eq_image]; exact (hcpt i).image (continuous_add_const (t i))
  have hSmeas : ∀ i, MeasurableSet (S i) := fun i => (hScpt i).isClosed.measurableSet
  have hUmeas : MeasurableSet U := MeasurableSet.iUnion hSmeas
  have hballS : ∀ i, closedBall (xc i + t i) r ⊆ S i := fun i y hy => by
    show y - t i ∈ K' i
    apply hballK i
    rw [mem_closedBall, dist_eq_norm] at hy ⊢
    convert hy using 2; abel
  have hballH : ∀ i, closedBall (xc i + t i) r ⊆ H := fun i =>
    (hballS i).trans ((hSU i).trans hUH)
  have hxc : ∀ i, ‖xc i‖ ≤ Rb := fun i => by
    have := hRb i (hball i (mem_closedBall_self (by linarith)))
    simpa using this
  have hRb0 : 0 ≤ Rb := (norm_nonneg _).trans (hxc i₀)
  have hA0 : 0 ≤ Aof K := Finset.sum_nonneg fun i _ => ENNReal.toReal_nonneg
  have hTb0 : 0 ≤ Tb K r Rb := by
    unfold Tb
    have : 0 ≤ (Aof K + 1) / (2 * r) := div_nonneg (by linarith) (by linarith)
    linarith
  -- the translations are bounded
  have harea1 : volume H ≤ ENNReal.ofReal (Aof K + 1) :=
    harea.trans (ENNReal.ofReal_le_ofReal (by linarith))
  have htb : ∀ i c, |t i c| ≤ Tb K r Rb := fun i c => by
    have h := coord_bound hHc hr (hballH i₀) (hballH i) harea1 (by linarith) c
    rw [ht0, add_zero] at h
    have e : t i c = (xc i + t i - xc i₀) c - xc i c + xc i₀ c := by simp; ring
    have h1 : |xc i c| ≤ Rb := by
      have := norm_le_pi_norm (xc i) c; rw [Real.norm_eq_abs] at this; linarith [hxc i]
    have h2 : |xc i₀ c| ≤ Rb := by
      have := norm_le_pi_norm (xc i₀) c; rw [Real.norm_eq_abs] at this; linarith [hxc i₀]
    have h3 : |(xc i + t i - xc i₀) c| ≤ (Aof K + 1) / (2 * r) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have := abs_le.1 h1; have := abs_le.1 h2; have := abs_le.1 h3
    unfold Tb
    rw [e, abs_le]; constructor <;> linarith
  have hnt : ∀ i, ‖t i‖ ≤ Tb K r Rb := fun i =>
    (pi_norm_le_iff_of_nonneg hTb0).2 fun c => by rw [Real.norm_eq_abs]; exact htb i c
  -- the hull is bounded
  have hUB : U ⊆ closedBall 0 (Rb + 1 + Tb K r Rb) := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    obtain ⟨k, hk, hkx⟩ := hout i hi
    have := hRb i hk
    rw [mem_closedBall, dist_zero_right] at this ⊢
    calc ‖x‖ = ‖(x - t i - k) + k + t i‖ := by congr 1; abel
      _ ≤ ‖x - t i - k‖ + ‖k‖ + ‖t i‖ := norm_add₃_le
      _ ≤ Rb + 1 + Tb K r Rb := by linarith [hnt i]
  have hHB : H ⊆ closedBall 0 (Rb + 1 + Tb K r Rb) :=
    convexHull_min hUB (convex_closedBall 0 _)
  have hdiam : ∀ w ∈ H, ∀ p ∈ H, ‖w - p‖ ≤ Dl K r Rb := fun w hw p hp => by
    have h1 := hHB hw; have h2 := hHB hp
    rw [mem_closedBall, dist_zero_right] at h1 h2
    unfold Dl
    linarith [norm_sub_le w p]
  have hHfin : volume H ≠ ⊤ :=
    ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono hHB)
  have ha0 : (2 * r) ^ 2 ≤ (volume H).toReal := by
    have := measure_mono (μ := volume) (hballH i₀)
    rw [volume_closedBall_P _ hr.le] at this
    have := ENNReal.toReal_mono hHfin this
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  -- the uncovered area is small
  have hvolU : volume U = ∑ i, volume (K' i) := by
    rw [hUdef, measure_iUnion₀ ?_ (fun i => (hSmeas i).nullMeasurableSet), tsum_fintype]
    · simp only [hSdef, volume_shift]
    · intro i j hij
      show volume (S i ∩ S j) = 0
      refine measure_mono_null (t := frontier (S i) ∪ frontier (S j)) ?_
        (measure_union_null ((convex_shift (hc i) _).addHaar_frontier volume)
          ((convex_shift (hc j) _).addHaar_frontier volume))
      rintro x ⟨hxi, hxj⟩
      by_cases h : x ∈ interior (S i)
      · right
        rw [frontier]
        exact ⟨subset_closure hxj, fun hj' => Set.disjoint_left.1 (hdisj i j hij) h hj'⟩
      · left
        rw [frontier]
        exact ⟨subset_closure hxi, h⟩
  have hvolK : ∀ i, (volume (Kset K i)).toReal ≤ (1 + ρ / r) ^ 2 * (volume (K' i)).toReal := by
    intro i
    have h := (measure_mono (hin i)).trans (volume_thick_le (hc i) hr hρ0.le (hballK i))
    have hfin' : volume (K' i) ≠ ⊤ := (hcpt i).measure_lt_top.ne
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin') h
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  have hK'le : ∀ i, (volume (K' i)).toReal ≤ (2 * (Rb + 1)) ^ 2 := by
    intro i
    have hsub : K' i ⊆ closedBall 0 (Rb + 1) := fun x hx => by
      obtain ⟨k, hk, hkx⟩ := hout i hx
      have := hRb i hk
      rw [mem_closedBall, dist_zero_right] at this ⊢
      calc ‖x‖ = ‖(x - k) + k‖ := by rw [sub_add_cancel]
        _ ≤ ‖x - k‖ + ‖k‖ := norm_add_le _ _
        _ ≤ Rb + 1 := by linarith
    have := ENNReal.toReal_mono measure_closedBall_lt_top.ne (measure_mono (μ := volume) hsub)
    rwa [volume_closedBall_P _ (by linarith), ENNReal.toReal_ofReal (by positivity)] at this
  have hdiff : ∀ i, (volume (Kset K i)).toReal - (volume (K' i)).toReal ≤
      12 * (Rb + 1) ^ 2 * ρ / r := by
    intro i
    have hx : ρ / r ≤ 1 := (div_le_one hr).2 hρr
    have hx0 : 0 ≤ ρ / r := by positivity
    have hb0 : 0 ≤ (volume (K' i)).toReal := ENNReal.toReal_nonneg
    have e : 12 * (Rb + 1) ^ 2 * ρ / r = 3 * (ρ / r) * (2 * (Rb + 1)) ^ 2 := by ring
    rw [e]
    nlinarith [hvolK i, mul_nonneg (sub_nonneg.2 hx) (mul_nonneg hx0 hb0),
      mul_nonneg (sub_nonneg.2 (hK'le i)) hx0]
  have hunc : (volume H).toReal - (volume U).toReal ≤ C0 N r Rb * ρ := by
    have hHle : (volume H).toReal ≤ Aof K + ρ := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top harea
      rwa [ENNReal.toReal_ofReal (by linarith)] at this
    have hU' : (volume U).toReal = ∑ i, (volume (K' i)).toReal := by
      rw [hvolU, ENNReal.toReal_sum (fun i _ => (hcpt i).measure_lt_top.ne)]
    have hsum : Aof K - ∑ i, (volume (K' i)).toReal ≤ N * (12 * (Rb + 1) ^ 2 * ρ / r) := by
      unfold Aof
      rw [← Finset.sum_sub_distrib]
      calc _ ≤ ∑ _i : Fin N, 12 * (Rb + 1) ^ 2 * ρ / r := Finset.sum_le_sum fun i _ => hdiff i
        _ = _ := by simp
    have e : C0 N r Rb * ρ = ρ + N * (12 * (Rb + 1) ^ 2 * ρ / r) := by unfold C0; ring
    rw [e]; linarith
  -- every point of the hull is near the union
  have hDl : 2 ≤ Dl K r Rb := by unfold Dl; linarith
  have hsmall : C0 N r Rb * ρ < (q0 / 2 / (2 * Dl K r Rb)) ^ 2 * (2 * r) ^ 2 := by
    have e : (q0 / 2 / (2 * Dl K r Rb)) ^ 2 * (2 * r) ^ 2 =
        q0 ^ 2 * r ^ 2 / (4 * Dl K r Rb ^ 2) := by field_simp; ring
    rw [e, lt_div_iff₀ (by positivity)]
    have : C0 N r Rb * ρ * (4 * Dl K r Rb ^ 2) = 4 * Dl K r Rb ^ 2 * C0 N r Rb * ρ := by ring
    linarith
  have hnear := near_union hUmeas hUH hHc hHfin (by linarith : 0 < Dl K r Rb) hdiam ha0 hunc
    (by linarith : 0 < q0 / 2) (by linarith) hsmall
  -- a good parameter with a small tolerance
  intro i c
  by_contra hlt
  push Not at hlt
  set q := 2 * ρ + q0 / 2 with hqdef
  have hgood : Good K i₀ ⌈Tb K r Rb⌉₊ E (mkY q t) := by
    simp only [Good, qOf_mkY, tOf_mkY]
    refine ⟨⟨by positivity, by linarith⟩, fun i c => (htb i c).trans (Nat.le_ceil _),
      fun c => by simp [ht0], ⟨i, c, hlt⟩, ?_, ?_⟩
    · intro i j hij x ⟨hi, hj⟩
      have hi' := inner_subset_interior (hcl i) (hc i) hρ0.le (by linarith : ρ ≤ q) (hin i) hi
      have hj' := inner_subset_interior (hcl j) (hc j) hρ0.le (by linarith : ρ ≤ q) (hin j) hj
      exact Set.disjoint_left.1 (hdisj i j hij) hi' hj'
    · intro i j a b ha hb
      obtain ⟨a', ha', haa⟩ := hin i ha
      obtain ⟨b', hb', hbb⟩ := hin j hb
      have hm' : (1 / 2 : ℝ) • (a' + t i + b' + t j) ∈ H := by
        have hA : a' + t i ∈ H := hUH (hSU i (show a' + t i - t i ∈ K' i by simpa using ha'))
        have hB : b' + t j ∈ H := hUH (hSU j (show b' + t j - t j ∈ K' j by simpa using hb'))
        have := hHc hA hB (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num)
        convert this using 1; module
      obtain ⟨u, hu, hmu⟩ := hnear _ hm'
      obtain ⟨k, hk⟩ := mem_iUnion.1 hu
      obtain ⟨z, hz, huz⟩ := hout k hk
      refine ⟨k, outer_of_near hz ?_⟩
      have e : (1 / 2 : ℝ) • (a + t i + b + t j) - t k - z = (1 / 2 : ℝ) • ((a - a') + (b - b')) +
          ((1 / 2 : ℝ) • (a' + t i + b' + t j) - u) + (u - t k - z) := by module
      have hab : ‖(1 / 2 : ℝ) • ((a - a') + (b - b'))‖ ≤ ρ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith [norm_add_le (a - a') (b - b')]
      rw [e]
      calc _ ≤ ‖(1 / 2 : ℝ) • ((a - a') + (b - b'))‖ +
            ‖(1 / 2 : ℝ) • (a' + t i + b' + t j) - u‖ + ‖u - t k - z‖ := norm_add₃_le
        _ ≤ q := by linarith
  have := good_q_bound K i₀ _ E M0 hK h1 hU _ hgood
  rw [qOf_mkY] at this
  linarith

end

end Hull.Cham

#print axioms Hull.Cham.lock
