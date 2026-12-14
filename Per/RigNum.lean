import Per.RigBnd
import Per.RigJun
import Per.RigId

/-!
# The gluing estimates in numbers

The design conditions of the upper pocket are bundled in `PT.Good`. For a placement whose shrink
ratio is at most `τ²`, every gluing along a sloping edge moves the two pieces together up to
`τ Kn` (`Cfg.tri_bnd` for the cut triangles), the diagonal neighbours at every junction move
together up to `τ Kj` (`Cfg.jn_bnd`), and the fillers sit at their displayed or reversed places up
to `τ Kf` (`Cfg.fill_bnd`).
-/

namespace Hull.Per

open Hull.Cham MeasureTheory Set Matrix
open scoped ENNReal symmDiff

noncomputable section

/-- **The design conditions of the upper pocket** used by the rigidity argument. -/
structure PT.Good (π : PT) (β gm δ M wm κ Vs : ℝ) : Prop where
  cov : π.CoverOK β
  cut : π.CutOK gm δ
  sep : π.Sep M
  ar3 : ∀ i, 3 ≤ π.g.ar i
  cc4 : ∀ c, 4 ≤ π.cc c
  six : ∃ m : ℕ, π.g.W = 12 * m + 6
  βN : 4 * β * (π.g.W : ℝ) ^ 2 ≤ 1 / 30
  wm0 : 0 < wm
  wm2 : wm ≤ 1 / 2
  wL : ∀ c, wm ≤ π.dL c / π.fL c
  wR : ∀ c, wm ≤ π.dR c / π.fR c
  /-- Every junction has a run of at least `wm`. -/
  wF : ∀ r s, π.Jn r s → wm ≤ π.g.X (r - 1) s - π.g.X r s
  /-- The bottom row is wider than the first column: the cell in column `t ≥ 1` of the bottom
  row is wider than the cell in row `t` of the first column by more than `κ`. This rules out the
  mirror image of the grid. -/
  wid : ∀ a b : Cell π.g.D, (a 0 : ℕ) = 0 → (b 1 : ℕ) = 0 → (a 1 : ℕ) = b 0 → 1 ≤ (b 0 : ℕ) →
    π.g.hi a 0 - π.g.lo a 0 + κ < π.g.hi b 0 - π.g.lo b 0
  κ1 : κ ≤ 1 / 50
  anc : π.AncOK M δ
  wA : wm ≤ 1 / 5
  small : ∑ j : PPc π, (if j.isSmall then volume (HSet (π.L0 j)) else 0) ≤ ENNReal.ofReal Vs
  Vs0 : 0 ≤ Vs

namespace PT

variable (π : PT)

/-- The constants of the gluing estimates. -/
def Kc (M δ : ℝ) : ℝ := 144 * π.N ^ 2 + 2 * π.Rb * (M + 11) / δ
def Kn (M δ : ℝ) : ℝ := π.Kc M δ + 1 + 3 * π.N
/-- The constant of the junction estimates: the cut sides of the junctions are steeper than the
cuts, so the gluing constant is that of the steep edges. -/
def Kj (M δ : ℝ) : ℝ := (1 + M) * (π.Kc (M ^ 2 + 12 * M + 5) δ + 1) + 3 * π.N

theorem Rb_nonneg : 0 ≤ π.Rb := by
  unfold Rb
  have : 0 ≤ ∑ j, (((π.L0 j).length : ℝ) + 1) := Finset.sum_nonneg fun _ _ => by positivity
  linarith

variable {π} {β gm δ M wm κ Vs : ℝ}

theorem Good.N3 (hP : π.Good β gm δ M wm κ Vs) : (3 : ℝ) ≤ π.N := by
  rw [N]; exact_mod_cast (show 3 ≤ π.g.W from hP.cov.sq ▸ hP.cov.grid.H3)

theorem Good.N0 (hP : π.Good β gm δ M wm κ Vs) : 0 ≤ π.N := by linarith [hP.N3]

theorem Good.δ0 (hP : π.Good β gm δ M wm κ Vs) : 0 < δ := hP.cut.δ0

theorem Good.M0 (hP : π.Good β gm δ M wm κ Vs) : 0 ≤ M + 11 := by linarith [hP.sep.M2]

theorem Good.Kc0 (hP : π.Good β gm δ M wm κ Vs) : 0 ≤ π.Kc M δ := by
  have := hP.δ0; have := hP.M0; have := π.Rb_nonneg
  unfold Kc; positivity

end PT

namespace Cfg

variable {π : PT} {C : Cfg π} {r β gm δ M wm κ Vs : ℝ}

/-- The center of a piece lies in the piece. -/
theorem OK.c_mem (hC : C.OK r) (j : PPc π) : C.c j ∈ HSet (π.L0 j) := by
  intro q hq
  have h := hC.margin j q hq
  have : 0 ≤ r * wt q.1 := mul_nonneg hC.r0.le (by unfold wt; positivity)
  linarith

theorem OK.c_abs (hC : C.OK r) (hP : π.Good β gm δ M wm κ Vs) {j : PPc π}
    (hj : j.isSmall = false) (i : Fin 2) : |C.c j i| ≤ 3 * π.N :=
  PT.abs_le_of_mem hP.cov hP.cut hP.anc hj (hC.c_mem j) i

/-- The uncovered area in numbers. -/
theorem uncov_num (hC : C.OK r) (hP : π.Good β gm δ M wm κ Vs) :
    volume (HSet π.pocket \ ⋃ k, HSet (C.V k)) ≤ ENNReal.ofReal (72 * C.s * π.N ^ 2) := by
  refine (uncov_le hC ⟨β, hP.cov⟩ hP.N0).trans ?_
  calc ENNReal.ofReal (2 * C.s) * volume (HSet π.pocket)
      ≤ ENNReal.ofReal (2 * C.s) * ENNReal.ofReal (36 * π.N ^ 2) := by
        gcongr; exact PT.volume_pocket_le hP.N0
    _ = ENNReal.ofReal (72 * C.s * π.N ^ 2) := by
        rw [← ENNReal.ofReal_mul (by linarith [hC.s0])]; ring_nf

/-- The gluing error times the length of the edge. -/
theorem gC_mul_le (S : PPc π) {A τ w : ℝ} (hs : C.s ≤ 1 / 2) (hA : 0 ≤ A)
    (hτ : 0 < τ) (hw : w ≠ 0) (hδ : 0 < δ) (hM : 0 ≤ M + 11) :
    C.gC S A τ w δ M * |w| ≤ 2 * A / τ + 2 * π.Rb * τ * (M + 11) / δ := by
  have hw0 : 0 < |w| := abs_pos.2 hw
  have h1s : 1 / 2 ≤ 1 - C.s := by linarith
  have hO := C.sum_obs_le S
  have hO0 : 0 ≤ ∑ k, ((C.obs S k).length : ℝ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hR := π.Rb_nonneg
  set O := ∑ k, ((C.obs S k).length : ℝ) with hOdef
  unfold gC
  rw [← hOdef, add_mul]
  have e1 : A / ((1 - C.s) * |w| * τ) * |w| = A / ((1 - C.s) * τ) := by
    field_simp
  have e2 : O * (τ * ((M + 11) / (δ * |w|) / (1 - C.s))) * |w| =
      O * τ * (M + 11) / (δ * (1 - C.s)) := by
    field_simp
  rw [e1, e2]
  have f1 : A / ((1 - C.s) * τ) ≤ 2 * A / τ := by
    rw [div_le_div_iff₀ (by positivity) hτ]
    have : 0 ≤ A * τ := by positivity
    nlinarith
  have f2 : O * τ * (M + 11) / (δ * (1 - C.s)) ≤ 2 * π.Rb * τ * (M + 11) / δ := by
    rw [div_le_div_iff₀ (by positivity) hδ]
    have g1 : O * τ * (M + 11) ≤ π.Rb * τ * (M + 11) := by gcongr
    have g2 : 0 ≤ π.Rb * τ * (M + 11) := by positivity
    have g3 : π.Rb * τ * (M + 11) * δ ≤ 2 * π.Rb * τ * (M + 11) * (δ * (1 - C.s)) := by
      have : δ ≤ 2 * (δ * (1 - C.s)) := by nlinarith
      nlinarith
    nlinarith
  linarith

/-- The gluing error in numbers: at most `τ Kc / |w|`. -/
theorem gC_num (hC : C.OK r) (hP : π.Good β gm δ M wm κ Vs) (S : PPc π) {τ w : ℝ}
    (hτ : 0 < τ) (hs : C.s ≤ τ ^ 2) (hs2 : C.s ≤ 1 / 2) (hw : w ≠ 0) :
    C.gC S (72 * C.s * π.N ^ 2) τ w δ M * |w| ≤ τ * π.Kc M δ := by
  have hs0 := hC.s0
  refine (gC_mul_le S hs2 (by positivity) hτ hw hP.δ0 hP.M0).trans ?_
  have : 2 * (72 * C.s * π.N ^ 2) / τ ≤ 144 * τ * π.N ^ 2 := by
    rw [div_le_iff₀ hτ]
    have : 0 ≤ π.N ^ 2 := sq_nonneg _
    nlinarith
  unfold PT.Kc
  have e : τ * (144 * π.N ^ 2 + 2 * π.Rb * (M + 11) / δ) =
      144 * τ * π.N ^ 2 + 2 * π.Rb * τ * (M + 11) / δ := by ring
  rw [e]; linarith

theorem gC_lt (hC : C.OK r) (hP : π.Good β gm δ M wm κ Vs) (S : PPc π) {τ w : ℝ}
    (hτ : 0 < τ) (hs : C.s ≤ τ ^ 2) (hs2 : C.s ≤ 1 / 2) (hw : wm ≤ |w|)
    (hτc : τ * π.Kc M δ ≤ wm / 2) :
    C.gC S (72 * C.s * π.N ^ 2) τ w δ M < 1 := by
  have hwm := hP.wm0
  have hw0 : w ≠ 0 := fun e => by rw [e, abs_zero] at hw; linarith
  have h := gC_num hC hP S hτ hs hs2 hw0
  by_contra hc
  push Not at hc
  have : |w| ≤ C.gC S (72 * C.s * π.N ^ 2) τ w δ M * |w| :=
    le_mul_of_one_le_left (abs_nonneg _) hc
  linarith

/-- **From a glued pair to the translations.** -/
theorem glue_num (hC : C.OK r) (hP : π.Good β gm δ M wm κ Vs) {a b : PPc π}
    (ha : a.isSmall = false) (hb : b.isSmall = false) {g τ : ℝ} (hτ : 0 < τ)
    (hs : C.s ≤ τ ^ 2) (hτ2 : τ ≤ 1 / 2) (hg : g ≤ τ * π.Kc M δ)
    (h : ∀ i, |(C.t a - C.t b + C.s • (C.c a - C.c b)) i| ≤ g + τ) (i : Fin 2) :
    |(C.t a - C.t b) i| ≤ τ * π.Kn M δ := by
  have h1 := h i
  have hca := hC.c_abs hP ha i
  have hcb := hC.c_abs hP hb i
  have hs0 := hC.s0
  have hN := hP.N0
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 ⊢
  have e : C.t a i - C.t b i =
      (C.t a i - C.t b i + C.s * (C.c a i - C.c b i)) - C.s * (C.c a i - C.c b i) := by ring
  have hc : |C.s * (C.c a i - C.c b i)| ≤ 3 * π.N * τ := by
    rw [abs_mul, abs_of_nonneg hs0]
    have : |C.c a i - C.c b i| ≤ 6 * π.N := by
      have := abs_sub (C.c a i) (C.c b i); linarith
    calc C.s * |C.c a i - C.c b i| ≤ τ ^ 2 * (6 * π.N) := by gcongr
      _ ≤ 3 * π.N * τ := by
          have := mul_le_mul_of_nonneg_left hτ2 (by positivity : (0 : ℝ) ≤ τ * (6 * π.N))
          nlinarith
  rw [e]
  refine (abs_sub _ _).trans ?_
  unfold PT.Kn
  nlinarith

/-- **The cut triangles move with their cells.** -/
theorem tri_bnd (hC : C.OK r) (hP : π.Good β gm δ M wm κ Vs) {τ : ℝ} (hτ : 0 < τ)
    (hτ2 : τ ≤ 1 / 2) (hs : C.s ≤ τ ^ 2) (hτc : τ * π.Kc M δ ≤ wm / 2) {k : Cell π.g.D}
    {c : Fin π.nC} {i : PT.Side} (hk : π.IsCut k c i) (i' : Fin 2) :
    |(C.t (.cell k) - C.t (π.pc c i)) i'| ≤ τ * π.Kn M δ := by
  have hs2 : C.s ≤ 1 / 2 := by nlinarith
  have hA0 : (0 : ℝ) ≤ 72 * C.s * π.N ^ 2 := by have := hC.s0; positivity
  have hA := uncov_num hC hP
  have hG := hP.cov.grid
  have hT := hP.cov.nT
  have hβ := hG.β_lt
  have hwm := hP.wm2
  obtain ⟨hk1, hk0⟩ := hk
  cases i with
  | li =>
    simp only [PT.Side.add, PT.Side.off, add_zero] at hk0
    have hgap := π.XT_gap hG (s := π.cc c) (by have := hP.cut.cc2 c; omega)
      (by have := hP.cut.ccW c; omega)
    have hw : wm ≤ |π.XT (π.cc c) - π.XT (π.cc c - 1)| := by
      rw [abs_of_pos (by linarith)]; linarith
    have hw0 : π.XT (π.cc c) - π.XT (π.cc c - 1) ≠ 0 := by linarith
    exact glue_num hC hP rfl rfl hτ hs hτ2 (gC_num hC hP _ hτ hs hs2 hw0)
      (tri_Li hC hP.sep hT hP.cut hG c k hk0.symm hk1 hτ hA0 hA
        (gC_lt hC hP _ hτ hs hs2 hw hτc)) i'
  | lo =>
    simp only [PT.Side.add, PT.Side.off, add_zero] at hk0
    have hw' := hP.wL c
    have hw : wm ≤ |π.dL c / π.fL c| := by
      rw [abs_of_pos (by linarith [hP.wm0])]; exact hw'
    have hw0 : π.dL c / π.fL c ≠ 0 := by linarith [hP.wm0]
    exact glue_num hC hP rfl rfl hτ hs hτ2 (gC_num hC hP _ hτ hs hs2 hw0)
      (tri_Lo hC hP.sep hT hP.cut hG c k hk0.symm hk1 hτ hA0 hA
        (gC_lt hC hP _ hτ hs hs2 hw hτc)) i'
  | ri =>
    simp only [PT.Side.add, PT.Side.off, add_zero] at hk0
    have hgap := π.XT_gap hG (s := π.cc c + 1) (by omega) (by have := hP.cut.ccW c; omega)
    simp only [Nat.add_sub_cancel] at hgap
    have hw : wm ≤ |π.XT (π.cc c + 1) - π.XT (π.cc c)| := by
      rw [abs_of_pos (by linarith)]; linarith
    have hw0 : π.XT (π.cc c + 1) - π.XT (π.cc c) ≠ 0 := by linarith
    exact glue_num hC hP rfl rfl hτ hs hτ2 (gC_num hC hP _ hτ hs hs2 hw0)
      (tri_Ri hC hP.sep hT hP.cut hG c k hk0.symm hk1 hτ hA0 hA
        (gC_lt hC hP _ hτ hs hs2 hw hτc)) i'
  | ro =>
    simp only [PT.Side.add, PT.Side.off, add_zero] at hk0
    have hw' := hP.wR c
    have hw : wm ≤ |π.dR c / π.fR c| := by
      rw [abs_of_pos (by linarith [hP.wm0])]; exact hw'
    have hw0 : π.dR c / π.fR c ≠ 0 := by linarith [hP.wm0]
    exact glue_num hC hP rfl rfl hτ hs hτ2 (gC_num hC hP _ hτ hs hs2 hw0)
      (tri_Ro hC hP.sep hT hP.cut hG c k hk0.symm hk1 hτ hA0 hA
        (gC_lt hC hP _ hτ hs hs2 hw hτc)) i'

/-- **The anchors move with their cells.** -/
theorem anc_bnd (hC : C.OK r) (hP : π.Good β gm δ M wm κ Vs) {τ : ℝ} (hτ : 0 < τ)
    (hτ2 : τ ≤ 1 / 2) (hs : C.s ≤ τ ^ 2) (hτc : τ * π.Kc M δ ≤ wm / 2) {k : Cell π.g.D}
    {a : Fin π.g.nA} {w : PT.ASide} (hk : π.IsN k (.inr (a, w))) (i' : Fin 2) :
    |(C.t (.cell k) - C.t (π.pcN (.inr (a, w)))) i'| ≤ τ * π.Kn M δ := by
  have hs2 : C.s ≤ 1 / 2 := by nlinarith
  have hA0 : (0 : ℝ) ≤ 72 * C.s * π.N ^ 2 := by have := hC.s0; positivity
  have hA := uncov_num hC hP
  have hw : wm ≤ |(1 / 5 : ℝ)| := by rw [abs_of_pos (by norm_num)]; exact hP.wA
  have hw0 : (1 / 5 : ℝ) ≠ 0 := by norm_num
  have hG := hP.cov.grid
  cases w <;> obtain ⟨hk0, hk1⟩ := hk
  case llo =>
    exact glue_num hC hP rfl rfl hτ hs hτ2 (gC_num hC hP _ hτ hs hs2 hw0)
      (anc_Llo hC hP.sep hP.cov.nT hP.anc hG a k hk0 hk1 hτ hA0 hA
        (gC_lt hC hP _ hτ hs hs2 hw hτc)) i'
  case lup =>
    exact glue_num hC hP rfl rfl hτ hs hτ2 (gC_num hC hP _ hτ hs hs2 hw0)
      (anc_Lup hC hP.sep hP.cov.nT hP.anc hG a k hk0 hk1 hτ hA0 hA
        (gC_lt hC hP _ hτ hs hs2 hw hτc)) i'
  case rlo =>
    exact glue_num hC hP rfl rfl hτ hs hτ2 (gC_num hC hP _ hτ hs hs2 hw0)
      (anc_Rlo hC hP.sep hP.cov.nT hP.anc hG a k hk0 hk1 hτ hA0 hA
        (gC_lt hC hP _ hτ hs hs2 hw hτc)) i'
  case rup =>
    exact glue_num hC hP rfl rfl hτ hs hτ2 (gC_num hC hP _ hτ hs hs2 hw0)
      (anc_Rup hC hP.sep hP.cov.nT hP.anc hG a k hk0 hk1 hτ hA0 hA
        (gC_lt hC hP _ hτ hs hs2 hw hτc)) i'

/-- **Every notch moves with its cell.** -/
theorem notch_bnd (hC : C.OK r) (hP : π.Good β gm δ M wm κ Vs) {τ : ℝ} (hτ : 0 < τ)
    (hτ2 : τ ≤ 1 / 2) (hs : C.s ≤ τ ^ 2) (hτc : τ * π.Kc M δ ≤ wm / 2) {k : Cell π.g.D}
    {z : PT.NtI π} (hk : π.IsN k z) (i' : Fin 2) :
    |(C.t (.cell k) - C.t (π.pcN z)) i'| ≤ τ * π.Kn M δ := by
  rcases z with ⟨c, i⟩ | ⟨a, w⟩
  · exact tri_bnd hC hP hτ hτ2 hs hτc hk i'
  · exact anc_bnd hC hP hτ hτ2 hs hτc hk i'

theorem gC_numP (hC : C.OK r) {S : PPc π} {N' τ w M' : ℝ} (hδ : 0 < δ) (hM' : 0 ≤ M' + 11)
    (hτ : 0 < τ) (hs : C.s ≤ τ ^ 2) (hs2 : C.s ≤ 1 / 2) (hw : w ≠ 0) :
    C.gC S (72 * C.s * N' ^ 2) τ w δ M' * |w| ≤
      τ * (144 * N' ^ 2 + 2 * π.Rb * (M' + 11) / δ) := by
  have hs0 := hC.s0
  refine (gC_mul_le S hs2 (by positivity) hτ hw hδ hM').trans ?_
  have : 2 * (72 * C.s * N' ^ 2) / τ ≤ 144 * τ * N' ^ 2 := by
    rw [div_le_iff₀ hτ]
    have : 0 ≤ N' ^ 2 := sq_nonneg _
    nlinarith
  have e : τ * (144 * N' ^ 2 + 2 * π.Rb * (M' + 11) / δ) =
      144 * τ * N' ^ 2 + 2 * π.Rb * τ * (M' + 11) / δ := by ring
  rw [e]; linarith

/-- From a glued pair of large pieces to their translations. -/
theorem glue_numB (hC : C.OK r) (hP : π.Good β gm δ M wm κ Vs) {a b : PPc π}
    (ha : a.isSmall = false) (hb : b.isSmall = false) {B τ : ℝ} (hs : C.s ≤ τ ^ 2)
    (hτ2 : τ ≤ 1 / 2) (hτ : 0 < τ) (i : Fin 2)
    (h : |(C.t a - C.t b + C.s • (C.c a - C.c b)) i| ≤ B) :
    |(C.t a - C.t b) i| ≤ B + 3 * π.N * τ := by
  have hca := hC.c_abs hP ha i
  have hcb := hC.c_abs hP hb i
  have hs0 := hC.s0
  have hN := hP.N0
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
  have e : C.t a i - C.t b i =
      (C.t a i - C.t b i + C.s * (C.c a i - C.c b i)) - C.s * (C.c a i - C.c b i) := by ring
  have hc : |C.s * (C.c a i - C.c b i)| ≤ 3 * π.N * τ := by
    rw [abs_mul, abs_of_nonneg hs0]
    have : |C.c a i - C.c b i| ≤ 6 * π.N := by
      have := abs_sub (C.c a i) (C.c b i); linarith
    calc C.s * |C.c a i - C.c b i| ≤ τ ^ 2 * (6 * π.N) := by gcongr
      _ ≤ 3 * π.N * τ := by
          have := mul_le_mul_of_nonneg_left hτ2 (by positivity : (0 : ℝ) ≤ τ * (6 * π.N))
          nlinarith
  rw [e]
  exact (abs_sub _ _).trans (add_le_add h hc)

/-- **Diagonal neighbours move together.** -/
theorem jn_bnd (hC : C.OK r) (hP : π.Good β gm δ M wm κ Vs) {τ : ℝ} (hτ : 0 < τ)
    (hτ2 : τ ≤ 1 / 2) (hs : C.s ≤ τ ^ 2) (hτj : τ * π.Kc (M ^ 2 + 12 * M + 5) δ ≤ wm / 2)
    {rr ss : ℕ} (hJ : π.Jn rr ss) (a b : Cell π.g.D) (ha0 : (a 0 : ℕ) + 1 = ss)
    (ha1 : (a 1 : ℕ) + 1 = rr) (hb0 : (b 0 : ℕ) = ss) (hb1 : (b 1 : ℕ) = rr) (i : Fin 2) :
    |(C.t (.cell a) - C.t (.cell b)) i| ≤ τ * π.Kj M δ := by
  have hs2 : C.s ≤ 1 / 2 := by nlinarith
  have hs0 := hC.s0
  have hA0 : (0 : ℝ) ≤ 72 * C.s * π.N ^ 2 := by positivity
  have hM := hP.sep.M2
  have hδ0 := hP.δ0
  have hwm := hP.wm0
  have hw' := hP.wF rr ss hJ
  have hwa : |π.g.X (rr - 1) ss - π.g.X rr ss| = π.g.X (rr - 1) ss - π.g.X rr ss :=
    abs_of_pos (by linarith)
  have hM' : (0 : ℝ) ≤ M ^ 2 + 12 * M + 5 + 11 := by positivity
  have hg := gC_numP (S := .cell b) (N' := π.N) hC hδ0 hM' hτ hs hs2
    (w := π.g.X (rr - 1) ss - π.g.X rr ss) (fun h => by linarith)
  have hKc : π.Kc (M ^ 2 + 12 * M + 5) δ =
      144 * π.N ^ 2 + 2 * π.Rb * (M ^ 2 + 12 * M + 5 + 11) / δ := rfl
  rw [← hKc] at hg
  set γ := C.gC (.cell b) (72 * C.s * π.N ^ 2) τ (π.g.X (rr - 1) ss - π.g.X rr ss) δ
    (M ^ 2 + 12 * M + 5) with hγ
  rw [hwa] at hg
  have hγ1 : γ < 1 := by
    by_contra hc
    push Not at hc
    have : π.g.X (rr - 1) ss - π.g.X rr ss ≤ γ * (π.g.X (rr - 1) ss - π.g.X rr ss) :=
      le_mul_of_one_le_left (by linarith) hc
    linarith
  have h := jn_glue hC hP.sep hP.cov.nT hP.cut hP.anc hP.cov.grid hJ a b ha0 ha1 hb0 hb1 hτ hA0
    (uncov_num hC hP) hγ1 i
  rw [hwa] at h
  have h' := glue_numB hC hP rfl rfl hs hτ2 hτ i h
  have hM1 : 0 ≤ 1 + M := by linarith
  calc _ ≤ _ := h'
    _ ≤ (1 + M) * (τ * π.Kc (M ^ 2 + 12 * M + 5) δ + τ) + 3 * π.N * τ := by gcongr
    _ = τ * π.Kj M δ := by unfold PT.Kj; ring

/-- The constants of the filler estimates. -/
def _root_.Hull.Per.PT.KH (π : PT) (M : ℝ) : ℝ := 2 * π.N + 60 * π.Rb * M / π.N
def _root_.Hull.Per.PT.Kf (π : PT) (M : ℝ) : ℝ := 11 * π.N * π.KH M + 12 + 5 * π.N

theorem gH_nonneg (hP : π.Good β gm δ M wm κ Vs) {A τ : ℝ} (hA : 0 ≤ A) (hτ : 0 < τ) :
    0 ≤ C.gH A τ M := by
  have hN := hP.N0
  have hM := hP.sep.M2
  unfold gH
  have : 0 ≤ ∑ k, ((C.obsH k).length : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have : 0 ≤ τ * (60 * M / π.N) := by positivity
  positivity

/-- The filler error in numbers. -/
theorem gH_num (hP : π.Good β gm δ M wm κ Vs) {τ : ℝ} (hτ : 0 < τ) (hs : C.s ≤ τ ^ 2) :
    C.gH (72 * C.s * π.N ^ 2) τ M ≤ τ * π.KH M := by
  have hN3 := hP.N3
  have hN : 0 < π.N := by linarith
  have hM := hP.sep.M2
  have e : π.dH 0 * PT.nH 1 - PT.nH 0 * π.dH 1 = 2873 * π.N / 60 := by
    simp only [PT.dH, PT.nH, cons_val_zero, cons_val_one]; ring
  have hJ : |π.dH 0 * PT.nH 1 - PT.nH 0 * π.dH 1| = 2873 * π.N / 60 := by
    rw [e, abs_of_pos (by positivity)]
  unfold gH
  rw [hJ]
  have hO := C.sum_obsH_le
  have f1 : 72 * C.s * π.N ^ 2 / (2873 * π.N / 60 * τ) ≤ 2 * π.N * τ := by
    rw [div_le_iff₀ (by positivity)]
    have : C.s * π.N ^ 2 ≤ τ ^ 2 * π.N ^ 2 := mul_le_mul_of_nonneg_right hs (sq_nonneg _)
    nlinarith [sq_nonneg (τ * π.N)]
  have f2 : (∑ k, ((C.obsH k).length : ℝ)) * (τ * (60 * M / π.N)) ≤
      π.Rb * (τ * (60 * M / π.N)) := by
    have : 0 ≤ τ * (60 * M / π.N) := by positivity
    gcongr
  have e2 : τ * π.KH M = 2 * π.N * τ + π.Rb * (τ * (60 * M / π.N)) := by
    unfold PT.KH; ring
  rw [e2]; linarith

/-- The offset of a filler off the hypotenuse direction. -/
theorem DH_sub (j : PPc π) (hN : 0 < π.N) (i : Fin 2) :
    |C.DH j i - C.al j * π.dH i| ≤ 12 * (|PT.nH ⬝ᵥ C.DH j| / 169) := by
  have hdn := π.dH_nH
  have hd : π.dH ≠ 0 := by
    intro h; have := congrFun h 0; simp [PT.dH] at this; linarith
  have hn : PT.nH ≠ 0 := by
    intro h; have := congrFun h 0; simp [PT.nH] at this
  have hdec := decomp2 hdn hd hn (C.DH j)
  have e : C.DH j i - C.al j * π.dH i = (PT.nH ⬝ᵥ C.DH j / 169) * PT.nH i := by
    conv_lhs => rw [hdec]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, al, PT.nH_nH]; ring
  rw [e, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 169)]
  have : |PT.nH i| ≤ 12 := by fin_cases i <;> norm_num [PT.nH]
  have h0 : 0 ≤ |PT.nH ⬝ᵥ C.DH j| / 169 := by positivity
  nlinarith

/-- A filler near a point of the hypotenuse direction. -/
theorem fill_key (hC : C.OK r) (hP : π.Good β gm δ M wm κ Vs) {τ : ℝ} (hτ : 0 < τ)
    (hτ2 : τ ≤ 1 / 2) (hs : C.s ≤ τ ^ 2) {j : PPc π} (hj : j.isSmall = false) {a g : ℝ}
    (hg : g ≤ τ * π.KH M) (hal : |C.al j - a| ≤ 3 * g + C.s) (hn0 : 0 ≤ PT.nH ⬝ᵥ C.DH j)
    (hn1 : PT.nH ⬝ᵥ C.DH j ≤ 169 * τ) (i : Fin 2) :
    |C.t j i - a * π.dH i| ≤ τ * π.Kf M := by
  have hN3 := hP.N3
  have hN : 0 < π.N := by linarith
  have hs0 := hC.s0
  have h1 := DH_sub (C := C) j hN i
  rw [abs_of_nonneg hn0] at h1
  have hc := hC.c_abs hP hj i
  have hZ : |π.Z1 i| ≤ 12 * π.N / 5 := by
    fin_cases i <;> simp [PT.Z1]
    · positivity
    · rw [abs_of_pos (by positivity)]
  have hdH : |π.dH i| ≤ 17 * π.N / 5 := by
    fin_cases i
    · simp [PT.dH]; rw [abs_of_pos (by positivity)]; linarith
    · simp [PT.dH]; rw [abs_of_pos (by positivity)]
  have e : C.t j i - a * π.dH i = (C.DH j i - C.al j * π.dH i) + (C.al j - a) * π.dH i -
      C.s * (C.c j i - π.Z1 i) := by
    simp only [DH, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  rw [e]
  have f1 : |(C.al j - a) * π.dH i| ≤ (3 * g + C.s) * (17 * π.N / 5) := by
    rw [abs_mul]; exact mul_le_mul hal hdH (abs_nonneg _) (by linarith [abs_nonneg (C.al j - a)])
  have f2 : |C.s * (C.c j i - π.Z1 i)| ≤ C.s * (6 * π.N) := by
    rw [abs_mul, abs_of_nonneg hs0]
    have := abs_sub (C.c j i) (π.Z1 i)
    gcongr; linarith
  have f3 : C.s * (6 * π.N) ≤ 3 * π.N * τ := by
    have := mul_le_mul_of_nonneg_left hτ2 (by positivity : (0 : ℝ) ≤ τ * (6 * π.N))
    nlinarith
  have f4 : C.s * (17 * π.N / 5) ≤ 2 * π.N * τ := by
    have := mul_le_mul_of_nonneg_left hτ2 (by positivity : (0 : ℝ) ≤ τ * (17 * π.N / 5))
    nlinarith
  have f5 : 3 * g * (17 * π.N / 5) ≤ 11 * π.N * (τ * π.KH M) := by
    have hKH : 0 ≤ π.KH M := by
      have := π.Rb_nonneg; have := hP.sep.M2; unfold PT.KH; positivity
    have h17 : 0 ≤ 17 * π.N / 5 := by positivity
    have := mul_le_mul_of_nonneg_right hg h17
    have : 0 ≤ π.N * (τ * π.KH M) := by positivity
    nlinarith
  have := abs_add_le ((C.DH j i - C.al j * π.dH i) + (C.al j - a) * π.dH i)
    (-(C.s * (C.c j i - π.Z1 i)))
  rw [← sub_eq_add_neg, abs_neg] at this
  have := abs_add_le (C.DH j i - C.al j * π.dH i) ((C.al j - a) * π.dH i)
  unfold PT.Kf
  nlinarith

/-- **The fillers sit at their displayed or reversed places.** -/
theorem fill_bnd (hC : C.OK r) (hP : π.Good β gm δ M wm κ Vs) {τ : ℝ} (hτ : 0 < τ)
    (hτ2 : τ ≤ 1 / 2) (hs : C.s ≤ τ ^ 2) (hτH : τ * π.KH M ≤ 1 / 16) :
    (∀ i, |C.t .fLow i| ≤ τ * π.Kf M ∧ |C.t .fRight i| ≤ τ * π.Kf M) ∨
    (∀ i, |(C.t .fLow - π.vLR) i| ≤ τ * π.Kf M ∧ |(C.t .fRight - π.vRR) i| ≤ τ * π.Kf M) := by
  have hs2 : C.s ≤ 1 / 2 := by nlinarith
  have hs0 := hC.s0
  have hN3 := hP.N3
  have hN : 0 < π.N := by linarith
  have hA0 : (0 : ℝ) ≤ 72 * C.s * π.N ^ 2 := by positivity
  set g := C.gH (72 * C.s * π.N ^ 2) τ M with hgdef
  have hgH : g ≤ τ * π.KH M := gH_num hP hτ hs
  have hg0 : 0 ≤ g := gH_nonneg hP hA0 hτ
  have hγ : 2 * g < (1 - C.s) * (5 / 17) := by nlinarith
  obtain ⟨hord, ⟨l0, l1⟩, ⟨r0, r1⟩⟩ :=
    fillers hC hP.cov.nT hP.sep hN hτ hA0 (uncov_num hC hP) hγ
  rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    intro i
    have a1 := fill_key hC hP hτ hτ2 hs (j := .fLow) rfl (a := 0) hgH
      (by rw [sub_zero]; linarith) l0 l1 i
    have a2 := fill_key hC hP hτ hτ2 hs (j := .fRight) rfl (a := 0) hgH
      (by rw [sub_zero]; linarith) r0 r1 i
    simp only [zero_mul, sub_zero] at a1 a2
    exact ⟨a1, a2⟩
  · right
    intro i
    have a1 := fill_key hC hP hτ hτ2 hs (j := .fLow) rfl (a := 5 / 17) hgH
      (by
        have := abs_sub_le (C.al .fLow) ((1 - C.s) * (5 / 17)) (5 / 17)
        have e : |(1 - C.s) * (5 / 17) - 5 / 17| = C.s * (5 / 17) := by
          rw [show (1 - C.s) * (5 / 17) - 5 / 17 = -(C.s * (5 / 17)) by ring, abs_neg,
            abs_of_nonneg (by positivity)]
        linarith) l0 l1 i
    have a2 := fill_key hC hP hτ hτ2 hs (j := .fRight) rfl (a := -(12 / 17)) hgH
      (by
        have := abs_sub_le (C.al .fRight) (-((1 - C.s) * (12 / 17))) (-(12 / 17))
        have e : |-((1 - C.s) * (12 / 17)) + 12 / 17| = C.s * (12 / 17) := by
          rw [show -((1 - C.s) * (12 / 17)) + 12 / 17 = C.s * (12 / 17) by ring,
            abs_of_nonneg (by positivity)]
        simp only [sub_neg_eq_add] at this ⊢
        rw [← hgdef] at h2
        linarith) r0 r1 i
    have e1 : π.vLR i = 5 / 17 * π.dH i := by
      fin_cases i <;> simp [PT.vLR, PT.dH]
      all_goals ring
    have e2 : π.vRR i = -(12 / 17) * π.dH i := by
      fin_cases i <;> simp [PT.vRR, PT.dH]
      all_goals ring
    simp only [Pi.sub_apply]
    rw [e1, e2]
    exact ⟨a1, a2⟩

end Cfg

end

end Hull.Per
