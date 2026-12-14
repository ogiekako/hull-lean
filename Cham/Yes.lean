import Cham.Const

/-!
# The output as an input of the area problem

The output pieces, listed along a bijection `e : Fin k ≃ Pc`, form a `ConnInstance` of convex
rational polygons. With the rational budget `budQ = outA + I0`, it is a yes-instance of
`problem .translation .area .convex` iff the pieces fit (`Fits`).
-/

namespace Hull.Cham.Lay

open ConnLean Schoenflies Sig MeasureTheory Set

variable {S : Sys} {n : ℕ} {τ : ℚ}

/-! ## Translations from coordinates -/

/-- The translation by `x`. -/
noncomputable def trM (x : P) : PlaneRigidMotion :=
  ⟨PlaneRigidMotion.id.rot, PlaneRigidMotion.id.rot_unit, toP.symm x⟩

theorem trM_rot (x : P) : (trM x).rot 0 = 1 ∧ (trM x).rot 1 = 0 := by
  simp [trM, PlaneRigidMotion.id, Plane.mk]

theorem toP_trM (x : P) : toP (trM x).trans = x := toP.apply_symm_apply x

/-- **Coordinates give a yes-instance.** The converse of `yes_coords`. -/
theorem coords_yes {d : ConnInstance} {V : Fin d.n → VL} (hV : ∀ i, d.pieces i = (V i).poly)
    (t : Fin d.n → P) (hd : ∀ i j, i ≠ j → Disjoint (interior (Shift (V i).set (t i)))
      (interior (Shift (V j).set (t j)))) {B : ℝ}
    (hb : volume (convexHull ℝ (⋃ i, Shift (V i).set (t i))) ≤ ENNReal.ofReal B) :
    Packing d (fun i => trM (t i)) ∧ volume (body d (fun i => trM (t i))) ≤ ENNReal.ofReal B := by
  constructor
  · intro i j hij
    rw [hV i, hV j, image_interior (trM_rot _), image_interior (trM_rot _), toP_trM, toP_trM]
    exact disjoint_planeSet.2 (hd i j hij)
  · have e : body d (fun i => trM (t i)) =
        planeSet (convexHull ℝ (⋃ i, Shift (V i).set (t i))) := by
      unfold body
      simp_rw [hV, image_region (trM_rot _), toP_trM]
      rw [← convexHull_planeSet]
      congr 1
      simp [planeSet, preimage_iUnion]
    rwa [e, volume_planeSet ((convex_convexHull ℝ _).nullMeasurableSet (μ := volume))]

/-! ## The budget as a rational -/

/-- A rational point in the real plane. -/
def qq (p : ℚ × ℚ) : ℝ × ℝ := ((p.1 : ℝ), (p.2 : ℝ))

/-- The trapezoid sum over rationals. -/
def trapQ : List (ℚ × ℚ) → ℚ
  | [] => 0
  | [_] => 0
  | p :: q :: rest => (q.1 - p.1) * (p.2 + q.2) / 2 + trapQ (q :: rest)

theorem trapQ_cast : ∀ l : List (ℚ × ℚ), (trapQ l : ℝ) = trap (l.map qq)
  | [] => by simp [trapQ, trap]
  | [_] => by simp [trapQ, trap]
  | p :: q :: rest => by
    have ih := trapQ_cast (q :: rest)
    rw [List.map_cons] at ih
    rw [List.map_cons, List.map_cons, trap, ← ih, trapQ]
    simp only [qq]
    push_cast
    ring

/-- The nominal roof tip of column `s`, rational. -/
def rp0q (S : Sys) (τ : ℚ) (s : ℕ) : ℚ × ℚ := ((s : ℚ) + 1 / 2, tipY S τ s)

/-- The nominal points of block `j`, rational. -/
def blk0q (S : Sys) (τ : ℚ) (j : ℕ) : List (ℚ × ℚ) :=
  match (blocks S)[j]? with
  | some (.fP _ _ _) => [tipT S τ (j - S.lin.length + 1)]
  | some _ => [rp0q S τ (12 * j + 6)]
  | none => []

/-- The nominal chain, rational. -/
def chn0q (S : Sys) (τ : ℚ) : ℕ → ℕ → List (ℚ × ℚ)
  | 0, j => [rp0q S τ (12 * j)]
  | m + 1, j => rp0q S τ (12 * j) :: (blk0q S τ j ++ chn0q S τ m (j + 1))

theorem rp0q_cast (s : ℕ) : qq (rp0q S τ s) = rp0 S τ s := by
  simp [qq, rp0q, rp0]

theorem blk0q_cast (j : ℕ) : (blk0q S τ j).map qq = blk0 S τ j := by
  unfold blk0q blk0
  generalize (blocks S)[j]? = o
  rcases o with _ | ⟨l | ⟨r, t, σ⟩ | ⟨r, t, σ⟩⟩
  · rfl
  · simp [rp0q_cast]
  · simp [qq, tp0]
  · simp [rp0q_cast]

theorem chn0q_cast : ∀ m j, (chn0q S τ m j).map qq = chn0 S τ m j
  | 0, j => by simp [chn0q, chn0, rp0q_cast]
  | m + 1, j => by
    simp only [chn0q, chn0, List.map_cons, List.map_append, rp0q_cast, blk0q_cast,
      chn0q_cast m (j + 1)]

/-- The nominal area above `H`, rational. -/
def I0q (S : Sys) (τ : ℚ) : ℚ := trapQ ((0, 0) :: chn0q S τ (nB S) 0 ++ [((W S : ℚ), 0)])

theorem I0q_cast : (I0q S τ : ℝ) = I0 S τ := by
  unfold I0q I0
  rw [trapQ_cast, List.map_append, List.map_cons, chn0q_cast]
  simp [qq]

/-- **The budget** `outA + I0`, rational. -/
def budQ (S : Sys) (n : ℕ) (τ : ℚ) : ℚ :=
  (W S + 14) * Tb S n + (W S + 14) ^ 2 / 20 + 7 * (2 * H n - 1) + W S * H n + I0q S τ

theorem budQ_cast : (budQ S n τ : ℝ) = outA (W S) (H n) (Tb S n) + I0 S τ := by
  unfold budQ outA
  push_cast
  rw [I0q_cast]

theorem budQ_nonneg (hτ : 0 ≤ τ) : 0 ≤ budQ S n τ := by
  have h : (0 : ℝ) ≤ budQ S n τ := by
    rw [budQ_cast]
    have hI := I0_nonneg (S := S) hτ
    have hT : (0 : ℝ) ≤ Tb S n := by unfold Tb; positivity
    have hH : (1 : ℝ) ≤ H n := by exact_mod_cast H_pos (n := n)
    unfold outA
    have hW0 : (0 : ℝ) ≤ W S := Nat.cast_nonneg _
    have h1 : (0 : ℝ) ≤ ((W S : ℝ) + 14) * (Tb S n : ℝ) := mul_nonneg (by linarith) hT
    have h2 : (0 : ℝ) ≤ ((W S : ℝ) + 14) ^ 2 / 20 := by positivity
    have h3 : (0 : ℝ) ≤ (W S : ℝ) * (H n : ℝ) := mul_nonneg hW0 (by linarith)
    linarith
  exact_mod_cast h

/-! ## The output instance -/

theorem convex_poly (V : VL) : Family.allows .convex V.poly := by
  show Convex ℝ V.poly.region
  rw [V.region]
  exact V.convex.linear_preimage (toP : Plane →ₗ[ℝ] P)

/-- The output pieces along `e`. -/
noncomputable def outData (hW : WF S n) {k : ℕ} (e : Fin k ≃ Pc (tmpl S n)) (hk : 1 ≤ k) :
    ConnInstance :=
  ⟨k, hk, fun i => (outV hW (τo_Sm (n := n)) τo_pos (e i)).poly⟩

/-- **The output instance**: the pieces along `e` and the budget `outA + I0`. -/
noncomputable def outIn (hW : WF S n) {k : ℕ} (e : Fin k ≃ Pc (tmpl S n)) (hk : 1 ≤ k) :
    Input .convex :=
  ⟨outData hW e hk, fun _ => convex_poly _, budQ S n (τo S n)⟩

theorem fits_iff_fin (hW : WF S n) {k : ℕ} (e : Fin k ≃ Pc (tmpl S n)) :
    (∃ t, Fits hW t) ↔ ∃ t : Fin k → P,
      (∀ i j, i ≠ j → Disjoint (interior (Shift (outV hW (τo_Sm (n := n)) τo_pos (e i)).set (t i)))
        (interior (Shift (outV hW (τo_Sm (n := n)) τo_pos (e j)).set (t j)))) ∧
      volume (convexHull ℝ (⋃ i, Shift (outV hW (τo_Sm (n := n)) τo_pos (e i)).set (t i))) ≤
        ENNReal.ofReal (outA (W S) (H n) (Tb S n) + I0 S (τo S n)) := by
  constructor
  · rintro ⟨t, hd, hv⟩
    refine ⟨fun i => t (e i), fun i j hij => hd _ _ (e.injective.ne hij), ?_⟩
    have h : (⋃ i, Shift (outV hW (τo_Sm (n := n)) τo_pos (e i)).set (t (e i))) =
        ⋃ k, Shift (outV hW (τo_Sm (n := n)) τo_pos k).set (t k) :=
      e.surjective.iUnion_comp (fun k => Shift (outV hW (τo_Sm (n := n)) τo_pos k).set (t k))
    rw [h]; exact hv
  · rintro ⟨t, hd, hv⟩
    refine ⟨fun k => t (e.symm k), fun k k' hkk' => ?_, ?_⟩
    · have := hd (e.symm k) (e.symm k') (e.symm.injective.ne hkk')
      simpa only [Equiv.apply_symm_apply] using this
    · have h : (⋃ k, Shift (outV hW (τo_Sm (n := n)) τo_pos k).set (t (e.symm k))) =
          ⋃ i, Shift (outV hW (τo_Sm (n := n)) τo_pos (e i)).set (t i) := by
        have := e.symm.surjective.iUnion_comp
          (fun i => Shift (outV hW (τo_Sm (n := n)) τo_pos (e i)).set (t i))
        simpa only [Equiv.apply_symm_apply] using this
      rw [h]; exact hv

/-- **The bridge.** The output instance is a yes-instance iff the pieces fit. -/
theorem yes_iff_fits (hW : WF S n) {k : ℕ} (e : Fin k ≃ Pc (tmpl S n)) (hk : 1 ≤ k) :
    Yes .translation .area (outIn hW e hk) ↔ ∃ t, Fits hW t := by
  rw [fits_iff_fin hW e]
  set d := outData hW e hk with hd
  set V : Fin k → VL := fun i => outV hW (τo_Sm (n := n)) τo_pos (e i) with hVd
  have hV : ∀ i, d.pieces i = (V i).poly := fun _ => rfl
  have hB : (budQ S n (τo S n) : ℝ) = outA (W S) (H n) (Tb S n) + I0 S (τo S n) := budQ_cast
  show (0 ≤ budQ S n (τo S n) ∧ ∃ m : Moves d, (∀ i, (m i).rot 0 = 1 ∧ (m i).rot 1 = 0) ∧
      Packing d m ∧ volume (body d m) ≤ ENNReal.ofReal (budQ S n (τo S n) : ℝ)) ↔
    ∃ t : Fin k → P, (∀ i j, i ≠ j → Disjoint (interior (Shift (V i).set (t i)))
      (interior (Shift (V j).set (t j)))) ∧
      volume (convexHull ℝ (⋃ i, Shift (V i).set (t i))) ≤
        ENNReal.ofReal (outA (W S) (H n) (Tb S n) + I0 S (τo S n))
  rw [hB]
  constructor
  · rintro ⟨-, m, hm, hp, hb⟩
    exact ⟨fun i => toP (m i).trans, yes_coords (d := d) (V := V) hV hm hp hb⟩
  · rintro ⟨t, hdj, hv⟩
    obtain ⟨hp, hb⟩ := coords_yes (d := d) (V := V) hV t hdj hv
    exact ⟨budQ_nonneg τo_pos.le, fun i => trM (t i), fun i => trM_rot (t i), hp, hb⟩

/-! ## The map of the reduction -/

/-- The empty instance is replaced by the satisfiable `x₀ = 1`. -/
def nz (cs : List InvConstraint) : List InvConstraint := if cs = [] then [.one 0] else cs

theorem nz_ne (cs : List InvConstraint) : nz cs ≠ [] := by
  unfold nz; split_ifs with h
  · simp
  · exact h

theorem accepts_nz (cs : List InvConstraint) : etrInv.accepts (nz cs) ↔ etrInv.accepts cs := by
  unfold nz
  split_ifs with h
  · subst h
    have hx : ∀ i : ℕ, 1 / 2 ≤ (fun _ : ℕ => (1 : ℝ)) i ∧ (fun _ : ℕ => (1 : ℝ)) i ≤ 2 :=
      fun _ => by norm_num
    constructor
    · intro _; exact ⟨fun _ => 1, hx, by simp⟩
    · intro _
      refine ⟨fun _ => 1, hx, ?_⟩
      intro c hc
      simp only [List.mem_singleton] at hc
      subst hc
      rfl
  · exact Iff.rfl

theorem one_le_card : 1 ≤ Fintype.card (Pc (tmpl S n)) :=
  Fintype.card_pos_iff.2 ⟨.base⟩

/-- **The correctness of the map** (for any listing `e` of the pieces). -/
theorem area_correct (cs : List InvConstraint) {k : ℕ}
    (e : Fin k ≃ Pc (tmpl (sys (nz cs)) (B * (nz cs).length))) (hk : 1 ≤ k) :
    etrInv.accepts cs ↔ (problem .translation .area .convex).accepts (outIn (sys_WF (nz_ne cs)) e hk) :=
  (accepts_nz cs).symm.trans ((etrInv_iff (nz_ne cs)).trans (yes_iff_fits _ e hk).symm)

end Hull.Cham.Lay
