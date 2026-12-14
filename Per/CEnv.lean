import Per.CSpec
import Per.CPlace
import Per.CLen

/-!
# The envelope of the intended placement (completeness of the perimeter reduction)

At a solution of the core system, every point of every placed output piece (`CData.tpl`,
Per/CData.lean, with the data `Sys.cdat` of Per/CSpec.lean) lies over `[-w, w]`, below the lines
of the clipped upper polyline `CLen.Uc` and above those of the lower polyline `CLen.Lc`
(Per/CLen.lean), with the clip scale `κ = 8 ε` and the amounts `X j = u (hX j)`, `Y j = u (hY j)`.

* The three conditions are intersections of half-planes in `(x, y)`, so they hold on a translated
  vertex list once they hold at its translated vertices (`CEnv.env_shift`).
* The frames and the lower filler: their vertices are `V1 … V6`, `BF`, or lie under the rim
  (`up_rim5`) and over the base (`dn_base`, `dn_high`).
* The pieces of the upper pocket lie in their bounding boxes (`CData.mem_bx`), which are over
  `[0, 17 N / 12]` and above `-12 N / 5` (`CEnv.bx_bd`), so above the base. Below the rim
  `N + 5 N p` (`up_rim5`) are all of them but three kinds:
  - the top cells under a roof: placed at `(0, 0)`, below the two roof segments from the ends
    `(xL, N)`, `(xR, N)` of their top side to the tip, which is a vertex of `Uc` (`CEnv.tip_up`);
  - the cut triangles: their raised corner is the clip point `pM c` (left) or `pP c` (right);
  - the right filler: its raised corner is `RF`.
* `Sys.clipOK` and `Sys.env`: the clip parameters are valid and every placed output piece lies in
  the envelope.
-/

namespace Hull.Per

open Hull.Cham Hull.Cham.Lay Set Matrix
open Hull.Core Hull.Core.Expand PIneqs

noncomputable section

namespace CEnv

/-! ## Half-planes on translated vertex lists -/

/-- A half-plane containing the translated vertices of a vertex list contains the translated
piece. -/
theorem shift_half (V : VL) (t : P) {α β c : ℝ}
    (h : ∀ a ∈ V.L, α * ((a.1.1 : ℝ) + t 0) + β * ((a.1.2 : ℝ) + t 1) ≤ c) :
    ∀ p ∈ Shift V.set t, α * p 0 + β * p 1 ≤ c := by
  intro p hp
  have hq : p - t ∈ V.set := hp
  have := vl_half V (α := α) (β := β) (c := c - α * t 0 - β * t 1)
    (fun a ha => by have := h a ha; linarith) _ hq
  simp only [Pi.sub_apply] at this
  linarith

theorem up_shift {U : List (ℝ × ℝ)} (V : VL) (t : P)
    (h : ∀ a ∈ V.L, Up U ((a.1.1 : ℝ) + t 0) ((a.1.2 : ℝ) + t 1)) :
    ∀ p ∈ Shift V.set t, Up U (p 0) (p 1) := by
  intro p hp e he
  have := shift_half V t (α := -sl e.1 e.2) (β := 1) (c := e.1.2 - sl e.1 e.2 * e.1.1)
    (fun a ha => by have := h a ha e he; rw [lin2_aff] at this; linarith) p hp
  rw [lin2_aff]; linarith

theorem dn_shift {Lo : List (ℝ × ℝ)} (V : VL) (t : P)
    (h : ∀ a ∈ V.L, Dn Lo ((a.1.1 : ℝ) + t 0) ((a.1.2 : ℝ) + t 1)) :
    ∀ p ∈ Shift V.set t, Dn Lo (p 0) (p 1) := by
  intro p hp e he
  have := shift_half V t (α := sl e.1 e.2) (β := -1) (c := -(e.1.2 - sl e.1 e.2 * e.1.1))
    (fun a ha => by have := h a ha e he; rw [lin2_aff] at this; linarith) p hp
  rw [lin2_aff]; linarith

/-- **The envelope**: over `[-w, w]`, below the lines of `U` and above those of `Lo`. -/
def Env (U Lo : List (ℝ × ℝ)) (w x y : ℝ) : Prop := -w ≤ x ∧ x ≤ w ∧ Up U x y ∧ Dn Lo x y

/-- The envelope holds on a translated vertex list once it holds at the translated vertices. -/
theorem env_shift {U Lo : List (ℝ × ℝ)} {w : ℝ} (V : VL) (t : P)
    (h : ∀ a ∈ V.L, Env U Lo w ((a.1.1 : ℝ) + t 0) ((a.1.2 : ℝ) + t 1)) :
    ∀ p ∈ Shift V.set t, Env U Lo w (p 0) (p 1) := by
  intro p hp
  refine ⟨?_, ?_, up_shift V t (fun a ha => (h a ha).2.2.1) p hp,
    dn_shift V t (fun a ha => (h a ha).2.2.2) p hp⟩
  · have := shift_half V t (α := -1) (β := 0) (c := w)
      (fun a ha => by have := (h a ha).1; linarith) p hp
    linarith
  · have := shift_half V t (α := 1) (β := 0) (c := w)
      (fun a ha => by have := (h a ha).2.1; linarith) p hp
    linarith

/-- The translated vertices are in the translated piece. -/
theorem vert_mem (V : VL) (t : P) {a : (ℚ × ℚ) × ℕ} (ha : a ∈ V.L) :
    ![(a.1.1 : ℝ) + t 0, (a.1.2 : ℝ) + t 1] ∈ Shift V.set t := by
  have e : ![(a.1.1 : ℝ) + t 0, (a.1.2 : ℝ) + t 1] - t = qp a.1 := by
    funext i; fin_cases i <;> simp [qp]
  show _ - t ∈ V.set
  rw [e]; exact V.mem_set ha

/-! ## Below a roof -/

/-- The two roof rows of a cell with a roof at `t`. -/
theorem roof_rows {g : PCellG} (hg : g.Good) {q : P} (hq : q ∈ (PCellG.toVL hg).set)
    {t : ℚ × ℚ} (hr : g.roof = some t) :
    0 ≤ ((t.1 : ℝ) - g.xR) * (q 1 - g.yT) - ((t.2 : ℝ) - g.yT) * (q 0 - g.xR) ∧
      0 ≤ ((g.xL : ℝ) - t.1) * (q 1 - t.2) - ((g.yT : ℝ) - t.2) * (q 0 - t.1) := by
  have h1 := PCellG'.row_le hg hq (x := segRow (qp (g.xR, g.yT)) (qp t))
    (by unfold PCellG.natRows; rw [hr]; simp)
  have h2 := PCellG'.row_le hg hq (x := segRow (qp t) (qp (g.xL, g.yT)))
    (by unfold PCellG.natRows; rw [hr]; simp)
  rw [segRow_le_iff] at h1 h2
  simp only [qp0, qp1] at h1 h2
  exact ⟨h1, h2⟩

/-- **Below a roof**: a point over `[xL, xR]` below the two segments from `(xL, yT)` and
`(xR, yT)` to the tip `(t1, t2)` is below the lines of `U` when these three points are. -/
theorem up_roof {U : List (ℝ × ℝ)} {xL xR yT t1 t2 x y : ℝ} (ha : Up U xL yT) (hb : Up U xR yT)
    (ht : Up U t1 t2) (h1 : xL < t1) (h2 : t1 < xR) (hx1 : xL ≤ x) (hx2 : x ≤ xR)
    (r1 : 0 ≤ (t1 - xR) * (y - yT) - (t2 - yT) * (x - xR))
    (r2 : 0 ≤ (xL - t1) * (y - t2) - (yT - t2) * (x - t1)) : Up U x y := by
  rcases le_total x t1 with hx | hx
  · refine up_chord (a := (xL, yT)) (b := (t1, t2)) ha ht h1 hx1 hx ?_
    unfold lin2; simp only
    have hd : 0 < t1 - xL := by linarith
    rw [div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ hd]
    have e : (t2 - yT) * (x - xL) - (y - yT) * (t1 - xL) -
        ((xL - t1) * (y - t2) - (yT - t2) * (x - t1)) = 0 := by ring
    linarith
  · refine up_chord (a := (t1, t2)) (b := (xR, yT)) ht hb h2 hx hx2 ?_
    unfold lin2; simp only
    have hd : 0 < xR - t1 := by linarith
    rw [div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ hd]
    have e : (yT - t2) * (x - t1) - (y - t2) * (xR - t1) -
        ((t1 - xR) * (y - yT) - (t2 - yT) * (x - xR)) = 0 := by ring
    linarith


/-! ## The vertices of the chains -/

section Chain

variable {G : GSys} {Pa : LPar} {κ : ℝ} {X Y : ℕ → ℝ} (hrp : RoofPar G Pa)
  (hcl : CLen.ClipOK G κ X Y)
include hrp hcl

theorem upV1 {y : ℝ} (hy : y ≤ (Pa.N : ℝ) - 17 * Pa.N / 5) :
    Up (CLen.Uc G Pa κ X Y) (-(G.wF Pa : ℝ)) y := by
  have := CLen.up_V1 hrp hcl; simp only [CLen.zr_V1] at this; exact up_mono this hy

theorem upV2 {y : ℝ} (hy : y ≤ Pa.N) :
    Up (CLen.Uc G Pa κ X Y) (-(G.wF Pa : ℝ) + 17 * Pa.N / 12) y := by
  have := CLen.up_V2 hrp hcl; simp only [CLen.zr_V2] at this; exact up_mono this hy

theorem upV3 {y : ℝ} (hy : y ≤ Pa.N) : Up (CLen.Uc G Pa κ X Y) (G.wF Pa : ℝ) y := by
  have := CLen.up_V3 hrp hcl; simp only [CLen.zr_V3] at this; exact up_mono this hy

/-- **The tips are below the lines of the upper polyline**: they are the posts and the corners
of the test and unused blocks. -/
theorem tip_up {s : ℕ} {t : ℚ × ℚ} (hst : G.tip Pa s = some t) :
    Up (CLen.Uc G Pa κ X Y) (t.1 : ℝ) (t.2 : ℝ) := by
  unfold GSys.tip at hst
  split_ifs at hst with h0 h1 h2
  · cases hst
    have := CLen.up_post1 hrp hcl
    simp only [CLen.zr_post1] at this
    push_cast; exact this
  · cases hst
    have := CLen.up_post2 hrp hcl
    simp only [CLen.zr_post2] at this
    push_cast; exact this
  · cases hst
    obtain ⟨h6, hj1, hj⟩ := h2
    have := CLen.up_blk hrp hcl hj1 hj
    simp only [CLen.zr_blk] at this
    have hs : (s : ℚ) = 12 * ((s / 12 : ℕ) : ℚ) + 6 := by
      exact_mod_cast (by omega : s = 12 * (s / 12) + 6)
    have hx : G.xC Pa (s / 12) = (s : ℚ) + 1 / 2 := by
      unfold GSys.xC; rw [if_neg (by omega), hs]; ring
    rw [hx] at this
    push_cast at this ⊢; exact this

end Chain

/-! ## The frames, the lower filler and the right filler -/

section Frames

variable {G : GSys} {Pa : LPar} {κ : ℝ} {X Y : ℕ → ℝ} (hrp : RoofPar G Pa)
  (hcl : CLen.ClipOK G κ X Y)
include hrp hcl

theorem env_fr1 (hP : (G.play Pa).POK) (hw : 17 * ((G.play Pa).N : ℚ) < 12 * G.wF Pa) :
    ∀ p ∈ Shift ((G.play Pa).frameV hP (G.wF Pa) hw).set 0,
      Env (CLen.Uc G Pa κ X Y) (CLen.Lc G Pa) (G.wF Pa) (p 0) (p 1) := by
  have hN := CLen.N_pos (Pa := Pa)
  have hw7 := CLen.w_gt hrp
  have hA := CLen.A_lt_w hrp
  have hNp : 0 ≤ (Pa.N : ℝ) * Pa.p := mul_nonneg hN.le (CLen.p0 hrp).le
  have e : (G.play Pa).N = Pa.N := rfl
  apply env_shift
  intro a ha
  simp only [PLay.frameV, Pp.frame, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [e, Pi.zero_apply, add_zero] <;> push_cast
  · exact ⟨le_rfl, by linarith, upV1 hrp hcl (by linarith),
      CLen.dn_high hrp _ _ le_rfl (by linarith) le_rfl⟩
  · exact ⟨by linarith, by linarith, upV2 hrp hcl (by linarith),
      CLen.dn_base hrp _ _ le_rfl (by linarith) le_rfl⟩
  · exact ⟨by linarith, by linarith,
      CLen.up_rim5 hrp hcl _ _ le_rfl (by linarith) (by linarith),
      CLen.dn_base hrp _ _ (by linarith) (by linarith) le_rfl⟩
  · exact ⟨by linarith, by linarith,
      CLen.up_rim5 hrp hcl _ _ le_rfl (by linarith) (by linarith),
      CLen.dn_base hrp _ _ (by linarith) (by linarith) (by linarith)⟩
  · exact ⟨by linarith, by linarith, upV2 hrp hcl le_rfl,
      CLen.dn_base hrp _ _ le_rfl (by linarith) (by linarith)⟩
  · exact ⟨le_rfl, by linarith, upV1 hrp hcl le_rfl,
      CLen.dn_high hrp _ _ le_rfl (by linarith) (by linarith)⟩

theorem env_fr2 (hP : (G.play Pa).POK) (hw : 17 * ((G.play Pa).N : ℚ) < 12 * G.wF Pa) :
    ∀ p ∈ Shift ((G.play Pa).frameV hP (G.wF Pa) hw).set ![(G.wF Pa : ℝ), 0],
      Env (CLen.Uc G Pa κ X Y) (CLen.Lc G Pa) (G.wF Pa) (p 0) (p 1) := by
  have hN := CLen.N_pos (Pa := Pa)
  have hw7 := CLen.w_gt hrp
  have hA := CLen.A_lt_w hrp
  have hNp : 0 ≤ (Pa.N : ℝ) * Pa.p := mul_nonneg hN.le (CLen.p0 hrp).le
  have e : (G.play Pa).N = Pa.N := rfl
  apply env_shift
  intro a ha
  simp only [PLay.frameV, Pp.frame, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [e, cons_val_zero, cons_val_one, add_zero] <;> push_cast
  · refine ⟨by linarith, by linarith, CLen.up_rim5 hrp hcl _ _ (by linarith) (by linarith)
      (by linarith), CLen.dn_high hrp _ _ (by linarith) (by linarith) (by linarith)⟩
  · refine ⟨by linarith, by linarith, CLen.up_rim5 hrp hcl _ _ (by linarith) (by linarith)
      (by linarith), CLen.dn_base hrp _ _ (by linarith) (by linarith) (by linarith)⟩
  · have e1 : (0 : ℝ) + G.wF Pa = G.wF Pa := by ring
    rw [e1]
    exact ⟨by linarith, le_rfl, upV3 hrp hcl (by linarith),
      CLen.dn_base hrp _ _ (by linarith) le_rfl le_rfl⟩
  · have e1 : (0 : ℝ) + G.wF Pa = G.wF Pa := by ring
    rw [e1]
    exact ⟨by linarith, le_rfl, upV3 hrp hcl le_rfl,
      CLen.dn_base hrp _ _ (by linarith) le_rfl (by linarith)⟩
  · refine ⟨by linarith, by linarith, CLen.up_rim5 hrp hcl _ _ (by linarith) (by linarith)
      (by linarith), CLen.dn_base hrp _ _ (by linarith) (by linarith) (by linarith)⟩
  · refine ⟨by linarith, by linarith, CLen.up_rim5 hrp hcl _ _ (by linarith) (by linarith)
      (by linarith), CLen.dn_high hrp _ _ (by linarith) (by linarith) (by linarith)⟩

theorem env_bot (hP : (G.play Pa).POK) (hx0 : 0 < G.xb Pa)
    (hx1 : G.xb Pa < 17 * ((G.play Pa).N : ℚ) / 12) (hb0 : 0 < G.hb Pa) :
    ∀ p ∈ Shift ((G.play Pa).lowBV hP (G.wF Pa) (G.xb Pa) (G.hb Pa) hx0 hx1 hb0).set 0,
      Env (CLen.Uc G Pa κ X Y) (CLen.Lc G Pa) (G.wF Pa) (p 0) (p 1) := by
  have hN := CLen.N_pos (Pa := Pa)
  have hw7 := CLen.w_gt hrp
  have hA := CLen.A_lt_w hrp
  have hNp : 0 ≤ (Pa.N : ℝ) * Pa.p := mul_nonneg hN.le (CLen.p0 hrp).le
  have hx0' : (0 : ℝ) < G.xb Pa := by exact_mod_cast hx0
  have hx1' : (G.xb Pa : ℝ) < 17 * Pa.N / 12 := by
    have := (Rat.cast_lt (K := ℝ)).2 hx1; push_cast at this; exact this
  have hb0' : (0 : ℝ) < G.hb Pa := by exact_mod_cast hb0
  have e : (G.play Pa).N = Pa.N := rfl
  apply env_shift
  intro a ha
  simp only [PLay.lowBV, Pp.lowB, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl <;>
    simp only [e, Pi.zero_apply, add_zero] <;> push_cast
  · exact ⟨by linarith, by linarith, CLen.up_rim5 hrp hcl _ _ le_rfl (by linarith) (by linarith),
      CLen.dn_base hrp _ _ (by linarith) (by linarith) le_rfl⟩
  · have := CLen.dn_Lc hrp (v := CLen.zr G Pa .BF) (by simp [CLen.Lc])
    simp only [CLen.zr_BF] at this
    exact ⟨by linarith, by linarith,
      CLen.up_rim5 hrp hcl _ _ hx0'.le hx1'.le (by linarith), this⟩
  · exact ⟨by linarith, by linarith, CLen.up_rim5 hrp hcl _ _ (by linarith) le_rfl (by linarith),
      CLen.dn_base hrp _ _ (by linarith) (by linarith) le_rfl⟩
  · exact ⟨by linarith, by linarith, CLen.up_rim5 hrp hcl _ _ le_rfl (by linarith) (by linarith),
      CLen.dn_base hrp _ _ (by linarith) (by linarith) (by linarith)⟩

theorem up_fRight (hP : (G.play Pa).POK) (hr0 : 0 < G.h₀ Pa + G.J Pa) :
    ∀ p ∈ Shift ((G.play Pa).fRightO hP (G.h₀ Pa + G.J Pa) hr0).set 0,
      Up (CLen.Uc G Pa κ X Y) (p 0) (p 1) := by
  have hN := CLen.N_pos (Pa := Pa)
  have hNp : 0 ≤ (Pa.N : ℝ) * Pa.p := mul_nonneg hN.le (CLen.p0 hrp).le
  have e : (G.play Pa).N = Pa.N := rfl
  apply up_shift
  intro a ha
  simp only [PLay.fRightO, Pp.fRightO, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl <;>
    simp only [e, Pi.zero_apply, add_zero] <;> push_cast
  · exact CLen.up_rim5 hrp hcl _ _ (by linarith) (by linarith) (by linarith)
  · exact CLen.up_rim5 hrp hcl _ _ (by linarith) le_rfl (by linarith)
  · have := CLen.up_RF hrp hcl
    simp only [CLen.zr_RF] at this
    exact this

end Frames

/-! ## The pieces of the upper pocket -/

section Pocket

theorem bxc_bd {L : PLay} {η ρ M gm δ wm κ : ℚ} (h : L.OK η ρ M gm δ wm κ) {s r : ℕ}
    (hs : s < L.N) {p : P} (hp : InB (PLay.CData.bxc L s r) p) :
    0 ≤ p 0 ∧ p 0 ≤ 17 * (L.N : ℝ) / 12 ∧ -(12 * (L.N : ℝ) / 5) ≤ p 1 := by
  obtain ⟨m, hm⟩ := h.six
  have hN6 : (6 : ℝ) ≤ L.N := by exact_mod_cast (show 6 ≤ L.N by omega)
  simp only [PLay.CData.bxc, InB] at hp
  obtain ⟨h1, h2, h3, -⟩ := hp
  have hx0 : 0 ≤ p 0 := by
    split_ifs at h1 with hs0
    · exact h1
    · have : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
      linarith
  have hx1 : p 0 ≤ 17 * (L.N : ℝ) / 12 := by
    split_ifs at h2 with hsN
    · linarith
    · have : ((s + 2 : ℕ) : ℝ) ≤ L.N := by exact_mod_cast (show s + 2 ≤ L.N by omega)
      push_cast at this
      linarith
  have hy0 : -(12 * (L.N : ℝ) / 5) ≤ p 1 := by
    split_ifs at h3 with hr0
    · linarith
    · have : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
      linarith
  exact ⟨hx0, hx1, hy0⟩

/-- Every bounding box of the upper pocket lies over `[0, 17 N / 12]` and above `-12 N / 5`. -/
theorem bx_bd {L : PLay} {η ρ M gm δ wm κ : ℚ} (h : L.OK η ρ M gm δ wm κ) (hr : ℚ)
    {k : PPc L.pt} {p : P} (hp : InB (PLay.CData.bx L hr k) p) :
    0 ≤ p 0 ∧ p 0 ≤ 17 * (L.N : ℝ) / 12 ∧ -(12 * (L.N : ℝ) / 5) ≤ p 1 := by
  obtain ⟨m, hm⟩ := h.six
  have hN6 : (6 : ℝ) ≤ L.N := by exact_mod_cast (show 6 ≤ L.N by omega)
  cases k with
  | fLow =>
    simp only [PLay.CData.bx, InB] at hp
    exact ⟨hp.1, by linarith, hp.2.2.1⟩
  | fRight =>
    simp only [PLay.CData.bx, InB] at hp
    exact ⟨by linarith, hp.2.1, by linarith⟩
  | cell k =>
    exact bxc_bd h (k 0).isLt hp
  | ancL i =>
    simp only [PLay.CData.bx, InB] at hp
    have h3 : (3 : ℝ) ≤ L.ar i := by exact_mod_cast h.ar3 i
    exact ⟨hp.1, by linarith, by linarith⟩
  | ancR i =>
    simp only [PLay.CData.bx, InB] at hp
    have h3 : (3 : ℝ) ≤ L.ar i := by exact_mod_cast h.ar3 i
    exact ⟨by linarith, by linarith, by linarith⟩
  | plug b e =>
    simp only [PLay.CData.bx, InB] at hp
    have hsc0 : (0 : ℝ) ≤ L.sc b e := Nat.cast_nonneg _
    have hscN : (L.sc b e : ℝ) + 1 ≤ L.N := by exact_mod_cast h.scN b e
    exact ⟨by linarith, by linarith, by linarith⟩
  | triL c =>
    simp only [PLay.CData.bx, InB] at hp
    have hc4 : (4 : ℝ) ≤ L.cc c := by exact_mod_cast h.cc4 c
    have hcN : (L.cc c : ℝ) + 2 ≤ L.N := by exact_mod_cast h.ccN c
    exact ⟨by linarith, by linarith, by linarith⟩
  | triR c =>
    simp only [PLay.CData.bx, InB] at hp
    have hc4 : (4 : ℝ) ≤ L.cc c := by exact_mod_cast h.cc4 c
    have hcN : (L.cc c : ℝ) + 2 ≤ L.N := by exact_mod_cast h.ccN c
    exact ⟨by linarith, by linarith, by linarith⟩

/-- A point over `[0, 17 N / 12]`, above `-12 N / 5` and below `Uc` lies in the envelope. -/
theorem env_of_bx {G : GSys} {Pa : LPar} {κ : ℝ} {X Y : ℕ → ℝ} (hrp : RoofPar G Pa) {p : P}
    (hx0 : 0 ≤ p 0) (hx1 : p 0 ≤ 17 * (Pa.N : ℝ) / 12) (hy0 : -(12 * (Pa.N : ℝ) / 5) ≤ p 1)
    (hup : Up (CLen.Uc G Pa κ X Y) (p 0) (p 1)) :
    Env (CLen.Uc G Pa κ X Y) (CLen.Lc G Pa) (G.wF Pa) (p 0) (p 1) := by
  have hN := CLen.N_pos (Pa := Pa)
  have hw7 := CLen.w_gt hrp
  have hA := CLen.A_lt_w hrp
  exact ⟨by linarith, by linarith, hup,
    CLen.dn_base hrp (p 0) (p 1) (by linarith) (by linarith) (by linarith)⟩

/-- **A placed cell is below the upper polyline**: under the rim `N + 5 N p` when it has no roof,
and below its roof segments (to a tip on `Uc`) when it has one. -/
theorem up_cell {G : GSys} {Pa : LPar} {κ : ℝ} {X Y : ℕ → ℝ} (hrp : RoofPar G Pa)
    (hcl : CLen.ClipOK G κ X Y) {η ρ M gm δ wm κ0 fm : ℚ}
    (h : (G.play Pa).OK η ρ M gm δ wm κ0) (ho : (G.play Pa).OutOK wm fm)
    {tall : Fin (G.play Pa).nB → Fin 2 → Bool} {D : PLay.CData (G.play Pa)} {ξ ν τ : ℝ}
    (hc : D.CPar tall ξ ν τ wm) (hνp : ν ≤ 5 * (Pa.N : ℝ) * Pa.p)
    (hVtip : ∀ s t, (G.play Pa).tip s = some t → D.V (Pa.N - 1) s = 0)
    (hP : (G.play Pa).POK) {s r : ℕ} (hs : s < (G.play Pa).N) (hrN : r < (G.play Pa).N)
    (hg : ((G.play Pa).ocell true s r).Good) :
    ∀ p ∈ Shift (((G.play Pa).ocell true s r).toVL hg).set ![D.X r, D.V r s],
      Up (CLen.Uc G Pa κ X Y) (p 0) (p 1) := by
  have hN := CLen.N_pos (Pa := Pa)
  have hN6 := CLen.N6 (Pa := Pa)
  have hNp : 0 ≤ (Pa.N : ℝ) * Pa.p := mul_nonneg hN.le (CLen.p0 hrp).le
  have eN : (G.play Pa).N = Pa.N := rfl
  intro p hp
  have hq := PLay.CData.shift_mk hp
  rcases PLay.oroof (L := G.play Pa) (out := true) (s := s) (r := r) with
      hn | ⟨t, -, htop, ht, hro⟩
  · -- no roof: below `N + 5 N p`
    have hbx := PLay.CData.bx_cell' h ho hc hP hs hrN hg hq
    have hbx' : InB (PLay.CData.bxc (G.play Pa) s r) p := by
      simpa only [InB, cons_val_zero, cons_val_one, sub_add_cancel] using hbx
    obtain ⟨hx0, hx1, -⟩ := bxc_bd h hs hbx'
    rw [eN] at hx1
    have b4 := PCellG'.top_le hg hq
    rw [hn] at b4
    simp only [Option.map_none, Option.getD_none, cons_val_one, cons_val_zero] at b4
    have hV := (abs_le.1 (hc.V_bd r s)).2
    have hy : p 1 ≤ Pa.N + 5 * (Pa.N : ℝ) * Pa.p := by
      by_cases htop : r + 1 = (G.play Pa).N
      · rw [PLay.ocell_yT, htop, h.Yq_N, eN] at b4
        push_cast at b4
        linarith
      · have hyT := (Rat.cast_le (K := ℝ)).2 (PLay.oyT h (out := true) (s := s) hrN).2
        push_cast at hyT
        have hr2 : ((r + 2 : ℕ) : ℝ) ≤ Pa.N := by
          exact_mod_cast (show r + 2 ≤ Pa.N by rw [eN] at hrN htop; omega)
        push_cast at hr2
        have hν1 := hc.ν1
        linarith
    exact CLen.up_rim5 hrp hcl (p 0) (p 1) hx0 hx1 hy
  · -- roof on the top row: placed at `(0, 0)`, below the two roof segments to the tip
    have hr_eq : r = Pa.N - 1 := by rw [eN] at htop; omega
    have hX0 : D.X r = 0 := hc.X_un r (Bool.eq_false_iff.2 (PLay.not_paired_top ho htop))
    have hV0 : D.V r s = 0 := by rw [hr_eq]; exact hVtip s t ht
    have eqp : ![p 0 - D.X r, p 1 - D.V r s] = p := by
      funext i; fin_cases i <;> simp [hX0, hV0]
    rw [eqp] at hq
    obtain ⟨r1, r2⟩ := roof_rows hg hq hro
    obtain ⟨bx1, bx2, -⟩ := PCellG'.box hg hq
    obtain ⟨-, -, hx1, hx2, -⟩ := hg.roof t hro
    have hx1' : (((G.play Pa).ocell true s r).xL : ℝ) < t.1 := by exact_mod_cast hx1
    have hx2' : (t.1 : ℝ) < ((G.play Pa).ocell true s r).xR := by exact_mod_cast hx2
    have hyT : (((G.play Pa).ocell true s r).yT : ℝ) = Pa.N := by
      rw [PLay.ocell_yT, htop, h.Yq_N, eN]; simp
    have hxL0 : (0 : ℝ) ≤ ((G.play Pa).ocell true s r).xL := by
      by_cases hs0 : s = 0
      · rw [PLay.xL_of (fun e => PLay.not_paired_top ho htop e.1), hs0, PLay.Xq_zero]; simp
      · have h1 := (Rat.cast_le (K := ℝ)).2 (PLay.oxL h ho (out := true) (r := r) hs).1
        push_cast at h1
        have : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
        linarith
    have hxL1 : (((G.play Pa).ocell true s r).xL : ℝ) ≤ 17 * Pa.N / 12 := by
      have h1 := (Rat.cast_le (K := ℝ)).2 (PLay.oxL h ho (out := true) (r := r) hs).2
      push_cast at h1
      have : (s : ℝ) ≤ Pa.N := by exact_mod_cast (show s ≤ Pa.N by rw [eN] at hs; omega)
      linarith
    have hxR := PLay.oxR h ho (out := true) (r := r) hs
    have hxR0 := (Rat.cast_le (K := ℝ)).2 hxR.1
    have hxR1 := (Rat.cast_le (K := ℝ)).2 hxR.2
    push_cast at hxR0 hxR1
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have hs1 : (s : ℝ) + 1 ≤ Pa.N := by
      exact_mod_cast (show s + 1 ≤ Pa.N by rw [eN] at hs; omega)
    have ha : Up (CLen.Uc G Pa κ X Y) (((G.play Pa).ocell true s r).xL : ℝ)
        (((G.play Pa).ocell true s r).yT : ℝ) := by
      rw [hyT]; exact CLen.up_rim5 hrp hcl _ _ hxL0 hxL1 (by linarith)
    have hb : Up (CLen.Uc G Pa κ X Y) (((G.play Pa).ocell true s r).xR : ℝ)
        (((G.play Pa).ocell true s r).yT : ℝ) := by
      rw [hyT]; exact CLen.up_rim5 hrp hcl _ _ (by linarith) (by linarith) (by linarith)
    have htip : Up (CLen.Uc G Pa κ X Y) (t.1 : ℝ) (t.2 : ℝ) := tip_up hrp hcl ht
    exact up_roof ha hb htip hx1' hx2' bx1 bx2 r1 r2

/-- **The placed left cut triangle** is below the upper polyline once its raised corner is. -/
theorem up_triL {G : GSys} {Pa : LPar} {κ : ℝ} {X Y : ℕ → ℝ} (hrp : RoofPar G Pa)
    (hcl : CLen.ClipOK G κ X Y) {η ρ M gm δ wm κ0 : ℚ}
    (h : (G.play Pa).OK η ρ M gm δ wm κ0)
    {tall : Fin (G.play Pa).nB → Fin 2 → Bool} {D : PLay.CData (G.play Pa)} {ξ ν τ : ℝ}
    (hc : D.CPar tall ξ ν τ wm) (hτp : τ ≤ 5 * (Pa.N : ℝ) * Pa.p)
    (hP : (G.play Pa).POK) (c : Fin (G.play Pa).nC)
    (htop : Up (CLen.Uc G Pa κ X Y)
      (((G.play Pa).XTq ((G.play Pa).cc c) : ℝ) + D.tL c 0)
      ((Pa.N : ℝ) + ((G.play Pa).hcut c : ℝ) + D.tL c 1)) :
    ∀ p ∈ Shift ((G.play Pa).cutLO hP c).set (D.tp (.triL c)),
      Up (CLen.Uc G Pa κ X Y) (p 0) (p 1) := by
  have ht1 := (abs_le.1 (hc.t_bd c).2.1).2
  have hd0 : (0 : ℝ) < (G.play Pa).dLq c := by exact_mod_cast hP.dL0 c
  have eN : (G.play Pa).N = Pa.N := rfl
  apply up_shift
  intro a ha
  have hmem := vert_mem ((G.play Pa).cutLO hP c) (D.tp (.triL c)) ha
  have hbx := PLay.CData.bx_triL h hc 0 hP c _ hmem
  obtain ⟨hx0, hx1, -⟩ := bx_bd h 0 hbx
  simp only [cons_val_zero, eN, PLay.CData.tp] at hx0 hx1
  simp only [PLay.cutLO, Pp.cutL, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact CLen.up_rim5 hrp hcl _ _ hx0 hx1 (by simp only [eN, PLay.CData.tp]; push_cast; linarith)
  · exact CLen.up_rim5 hrp hcl _ _ hx0 hx1 (by simp only [eN, PLay.CData.tp]; push_cast; linarith)
  · exact CLen.up_rim5 hrp hcl _ _ hx0 hx1 (by simp only [eN, PLay.CData.tp]; push_cast; linarith)
  · simp only [PLay.CData.tp, eN]
    push_cast
    exact htop

/-- **The placed right cut triangle** is below the upper polyline once its raised corner is. -/
theorem up_triR {G : GSys} {Pa : LPar} {κ : ℝ} {X Y : ℕ → ℝ} (hrp : RoofPar G Pa)
    (hcl : CLen.ClipOK G κ X Y) {η ρ M gm δ wm κ0 : ℚ}
    (h : (G.play Pa).OK η ρ M gm δ wm κ0)
    {tall : Fin (G.play Pa).nB → Fin 2 → Bool} {D : PLay.CData (G.play Pa)} {ξ ν τ : ℝ}
    (hc : D.CPar tall ξ ν τ wm) (hτp : τ ≤ 5 * (Pa.N : ℝ) * Pa.p)
    (hP : (G.play Pa).POK) (c : Fin (G.play Pa).nC)
    (htop : Up (CLen.Uc G Pa κ X Y)
      (((G.play Pa).XTq ((G.play Pa).cc c) : ℝ) + D.tR c 0)
      ((Pa.N : ℝ) + ((G.play Pa).hcut c : ℝ) + D.tR c 1)) :
    ∀ p ∈ Shift ((G.play Pa).cutRO hP c).set (D.tp (.triR c)),
      Up (CLen.Uc G Pa κ X Y) (p 0) (p 1) := by
  have ht1 := (abs_le.1 (hc.t_bd c).2.2.2).2
  have hd0 : (0 : ℝ) < (G.play Pa).dRq c := by exact_mod_cast hP.dR0 c
  have eN : (G.play Pa).N = Pa.N := rfl
  apply up_shift
  intro a ha
  have hmem := vert_mem ((G.play Pa).cutRO hP c) (D.tp (.triR c)) ha
  have hbx := PLay.CData.bx_triR h hc 0 hP c _ hmem
  obtain ⟨hx0, hx1, -⟩ := bx_bd h 0 hbx
  simp only [cons_val_zero, eN, PLay.CData.tp] at hx0 hx1
  simp only [PLay.cutRO, Pp.cutR, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact CLen.up_rim5 hrp hcl _ _ hx0 hx1 (by simp only [eN, PLay.CData.tp]; push_cast; linarith)
  · exact CLen.up_rim5 hrp hcl _ _ hx0 hx1 (by simp only [eN, PLay.CData.tp]; push_cast; linarith)
  · exact CLen.up_rim5 hrp hcl _ _ hx0 hx1 (by simp only [eN, PLay.CData.tp]; push_cast; linarith)
  · simp only [PLay.CData.tp, eN]
    push_cast
    exact htop

/-- **Every placed piece of the upper pocket lies in the envelope.** -/
theorem env_pc {G : GSys} {Pa : LPar} {κ : ℝ} {X Y : ℕ → ℝ} (hrp : RoofPar G Pa)
    (hcl : CLen.ClipOK G κ X Y) {η ρ M gm δ wm κ0 fm : ℚ}
    (h : (G.play Pa).OK η ρ M gm δ wm κ0) (ho : (G.play Pa).OutOK wm fm)
    {tall : Fin (G.play Pa).nB → Fin 2 → Bool} {D : PLay.CData (G.play Pa)} {ξ ν τ : ℝ}
    (hc : D.CPar tall ξ ν τ wm) (hνp : ν ≤ 5 * (Pa.N : ℝ) * Pa.p)
    (hτp : τ ≤ 5 * (Pa.N : ℝ) * Pa.p)
    (hVtip : ∀ s t, (G.play Pa).tip s = some t → D.V (Pa.N - 1) s = 0)
    (hL : ∀ c : Fin (G.play Pa).nC, Up (CLen.Uc G Pa κ X Y)
      (((G.play Pa).XTq ((G.play Pa).cc c) : ℝ) + D.tL c 0)
      ((Pa.N : ℝ) + ((G.play Pa).hcut c : ℝ) + D.tL c 1))
    (hR : ∀ c : Fin (G.play Pa).nC, Up (CLen.Uc G Pa κ X Y)
      (((G.play Pa).XTq ((G.play Pa).cc c) : ℝ) + D.tR c 0)
      ((Pa.N : ℝ) + ((G.play Pa).hcut c : ℝ) + D.tR c 1))
    (hP : (G.play Pa).POK) (hr0 : 0 < G.h₀ Pa + G.J Pa)
    (hg : ∀ s r, s < (G.play Pa).N → r < (G.play Pa).N → ((G.play Pa).ocell true s r).Good)
    (k : PPc (G.play Pa).pt) :
    ∀ p ∈ Shift ((G.play Pa).pcV hP tall (G.h₀ Pa + G.J Pa) hr0 hg k).set (D.tp k),
      Env (CLen.Uc G Pa κ X Y) (CLen.Lc G Pa) (G.wF Pa) (p 0) (p 1) := by
  have hN := CLen.N_pos (Pa := Pa)
  have hN6 := CLen.N6 (Pa := Pa)
  have hNp : 0 ≤ (Pa.N : ℝ) * Pa.p := mul_nonneg hN.le (CLen.p0 hrp).le
  have eN : (G.play Pa).N = Pa.N := rfl
  intro p hp
  have hbx := PLay.CData.mem_bx h ho hc (G.h₀ Pa + G.J Pa) hP hr0 hg k p hp
  obtain ⟨hx0, hx1, hy0⟩ := bx_bd h _ hbx
  rw [eN] at hx1 hy0
  refine env_of_bx hrp hx0 hx1 hy0 ?_
  cases k with
  | fLow =>
    simp only [PLay.CData.bx, InB] at hbx
    exact CLen.up_rim5 hrp hcl (p 0) (p 1) hx0 hx1 (by linarith)
  | fRight =>
    exact up_fRight hrp hcl hP hr0 p hp
  | cell k =>
    exact up_cell hrp hcl h ho hc hνp hVtip hP (k 0).isLt (k 1).isLt
      (hg _ _ (k 0).isLt (k 1).isLt) p hp
  | ancL i =>
    simp only [PLay.CData.bx, InB] at hbx
    have har : ((G.play Pa).ar i : ℝ) + 2 ≤ Pa.N := by exact_mod_cast h.arN i
    exact CLen.up_rim5 hrp hcl (p 0) (p 1) hx0 hx1 (by linarith)
  | ancR i =>
    simp only [PLay.CData.bx, InB] at hbx
    have har : ((G.play Pa).ar i : ℝ) + 2 ≤ Pa.N := by exact_mod_cast h.arN i
    exact CLen.up_rim5 hrp hcl (p 0) (p 1) hx0 hx1 (by linarith)
  | plug b e =>
    simp only [PLay.CData.bx, InB] at hbx
    exact CLen.up_rim5 hrp hcl (p 0) (p 1) hx0 hx1 (by linarith)
  | triL c =>
    exact up_triL hrp hcl h hc hτp hP c (hL c) p hp
  | triR c =>
    exact up_triR hrp hcl h hc hτp hP c (hR c) p hp

end Pocket

end CEnv

namespace Sys

variable {C : Instance} {k : ℕ} {σ αη : ℚ} {Pa : LPar}

/-- **The clip parameters at a solution are valid**: `κ = 8 ε > 0`, nonnegative amounts at the
cuts, and `8 ε u ≤ 16 ε ≤ 1`. -/
theorem clipOK (hε : 0 < Pa.ε) (hε1 : 16 * Pa.ε ≤ 1) {u : ℕ → ℝ} (hu : ∀ a, |u a| ≤ 2)
    (hX0 : ∀ p < nO C, 0 ≤ u (hX C k p k)) (hY0 : ∀ p < nO C, 0 ≤ u (hY C k p k)) :
    CLen.ClipOK (sys C k σ αη) (8 * (Pa.ε : ℝ))
      (fun j => u (hX C k j k)) (fun j => u (hY C k j k)) := by
  have hε' : (0 : ℝ) < Pa.ε := by exact_mod_cast hε
  have hε1' : 16 * (Pa.ε : ℝ) ≤ 1 := by exact_mod_cast hε1
  have hcl : (sys C k σ αη).cuts.length = nO C := length_cuts C k
  refine
    { κ0 := by positivity
      X0 := fun j hj => hX0 j (hcl ▸ hj)
      Y0 := fun j hj => hY0 j (hcl ▸ hj)
      X1 := fun j _ => ?_
      Y1 := fun j _ => ?_ }
  · have := (abs_le.1 (hu (hX C k j k))).2; nlinarith
  · have := (abs_le.1 (hu (hY C k j k))).2; nlinarith

/-- **The envelope of the intended placement**: at a solution `u` of the core system, every point
of every placed output piece lies over `[-wF, wF]`, below `Uc` and above `Lc`. -/
theorem env (h : SysPar C k σ αη Pa) (hrp : RoofPar (sys C k σ αη) Pa) (ho : OutPar Pa)
    (hε : 0 < Pa.ε) (hF : 26 ≤ Pa.F)
    (hp : Pa.ε * (1024 * (Pa.F + 50)) + 2 ^ 14 * Pa.ε ≤ Pa.p)
    (hP : ((sys C k σ αη).play Pa).POK)
    (tall : Fin ((sys C k σ αη).play Pa).nB → Fin 2 → Bool)
    (hr0 : 0 < (sys C k σ αη).h₀ Pa + (sys C k σ αη).J Pa)
    (hw : 17 * (((sys C k σ αη).play Pa).N : ℚ) < 12 * (sys C k σ αη).wF Pa)
    (hx0 : 0 < (sys C k σ αη).xb Pa)
    (hx1 : (sys C k σ αη).xb Pa < 17 * (((sys C k σ αη).play Pa).N : ℚ) / 12)
    (hb0 : 0 < (sys C k σ αη).hb Pa)
    (hg : ∀ s r, s < ((sys C k σ αη).play Pa).N → r < ((sys C k σ αη).play Pa).N →
      (((sys C k σ αη).play Pa).ocell true s r).Good)
    {u : ℕ → ℝ} (hu : ∀ a, |u a| ≤ 2)
    (hX0 : ∀ p < nO C, 0 ≤ u (hX C k p k)) (hY0 : ∀ p < nO C, 0 ≤ u (hY C k p k))
    (htv : ∀ i T, (tests C k)[i]? = some T →
      tv T (bonT ((sys C k σ αη).play Pa).nB tall i) u ≤ 0)
    (a : LPc ((sys C k σ αη).play Pa).pt) :
    ∀ p ∈ Shift (((sys C k σ αη).play Pa).pieceV hP tall
      ((sys C k σ αη).h₀ Pa + (sys C k σ αη).J Pa) hr0
      ((sys C k σ αη).wF Pa) hw ((sys C k σ αη).xb Pa) ((sys C k σ αη).hb Pa)
      hx0 hx1 hb0 hg a).set ((cdat C k σ αη Pa tall u).tpl ((sys C k σ αη).wF Pa) a),
      CEnv.Env (CLen.Uc (sys C k σ αη) Pa (8 * (Pa.ε : ℝ))
        (fun j => u (hX C k j k)) (fun j => u (hY C k j k)))
        (CLen.Lc (sys C k σ αη) Pa) ((sys C k σ αη).wF Pa) (p 0) (p 1) := by
  have hε0 : (0 : ℝ) ≤ Pa.ε := by exact_mod_cast hε.le
  have hF0 : (0 : ℚ) ≤ Pa.F := by linarith
  have hν0 : 0 ≤ Pa.ε * (1024 * (Pa.F + 50)) := mul_nonneg hε.le (by linarith)
  have hε1 : 16 * Pa.ε ≤ 1 := by have := hrp.p_le; linarith
  have hcl := clipOK (C := C) (k := k) (σ := σ) (αη := αη) hε hε1 hu hX0 hY0
  cases a with
  | fr1 => exact CEnv.env_fr1 hrp hcl hP hw
  | fr2 => exact CEnv.env_fr2 hrp hcl hP hw
  | bot => exact CEnv.env_bot hrp hcl hP hx0 hx1 hb0
  | pc j =>
    have hok := h.ok
    have hout := h.outOK ho hrp
    have hwm : 2 * Pa.ε ≤ Pa.ρl := by
      have h1 : Pa.p ≤ Pa.ρl / 100 := hout.pw
      have h2 := h.ρ0
      linarith
    have hc := cdat_cpar_out h hrp ho hF hp hwm tall hu hX0 hY0 htv
    have hN6 := CLen.N6 (Pa := Pa)
    have hp0 := CLen.p0 hrp
    have hp' : (Pa.ε : ℝ) * (1024 * ((Pa.F : ℝ) + 50)) + 2 ^ 14 * (Pa.ε : ℝ) ≤ Pa.p := by
      exact_mod_cast hp
    have hν0' : (0 : ℝ) ≤ (Pa.ε : ℝ) * (1024 * ((Pa.F : ℝ) + 50)) := by exact_mod_cast hν0
    have hνp : (Pa.ε : ℝ) * (1024 * ((Pa.F : ℝ) + 50)) ≤ 5 * (Pa.N : ℝ) * Pa.p := by nlinarith
    have hτp : 16 * (Pa.ε : ℝ) ≤ 5 * (Pa.N : ℝ) * Pa.p := by nlinarith
    have hVtip : ∀ s t, ((sys C k σ αη).play Pa).tip s = some t →
        (cdat C k σ αη Pa tall u).V (Pa.N - 1) s = 0 :=
      Vp_tip h hε0 hF hu tall htv
    have hL : ∀ c : Fin ((sys C k σ αη).play Pa).nC,
        Up (CLen.Uc (sys C k σ αη) Pa (8 * (Pa.ε : ℝ))
            (fun j => u (hX C k j k)) (fun j => u (hY C k j k)))
          ((((sys C k σ αη).play Pa).XTq (((sys C k σ αη).play Pa).cc c) : ℝ) +
            (cdat C k σ αη Pa tall u).tL c 0)
          ((Pa.N : ℝ) + (((sys C k σ αη).play Pa).hcut c : ℝ) +
            (cdat C k σ αη Pa tall u).tL c 1) := by
      intro c
      have hcl' : (c : ℕ) < (sys C k σ αη).cuts.length := c.isLt
      have hcm : (c : ℕ) < Pa.m := lt_of_lt_of_le hcl' hrp.cuts
      have h1 := CLen.up_pM hrp hcl hcm
      rw [CLen.pM_cut hcl'] at h1
      have hxC : ((sys C k σ αη).play Pa).XTq (((sys C k σ αη).play Pa).cc c) =
          (sys C k σ αη).xC Pa c := by
        unfold GSys.xC; rw [if_pos hcl']; rfl
      have ht : (sys C k σ αη).tIn Pa.D c = cutT σ c :=
        GSys.tIn_of_le (sys C k σ αη) Pa.D hcl'.le
      have hhcut : (((sys C k σ αη).play Pa).hcut c : ℝ) =
          ((sys C k σ αη).h₀ Pa : ℝ) + ((sys C k σ αη).gC Pa c : ℝ) := by
        show (((sys C k σ αη).h₀ Pa + (sys C k σ αη).gC Pa c : ℚ) : ℝ) = _
        push_cast; ring
      rw [hxC, hhcut]
      simp only [cdat, cons_val_zero, cons_val_one]
      rw [ht] at h1
      convert h1 using 1 <;> ring
    have hR : ∀ c : Fin ((sys C k σ αη).play Pa).nC,
        Up (CLen.Uc (sys C k σ αη) Pa (8 * (Pa.ε : ℝ))
            (fun j => u (hX C k j k)) (fun j => u (hY C k j k)))
          ((((sys C k σ αη).play Pa).XTq (((sys C k σ αη).play Pa).cc c) : ℝ) +
            (cdat C k σ αη Pa tall u).tR c 0)
          ((Pa.N : ℝ) + (((sys C k σ αη).play Pa).hcut c : ℝ) +
            (cdat C k σ αη Pa tall u).tR c 1) := by
      intro c
      have hcl' : (c : ℕ) < (sys C k σ αη).cuts.length := c.isLt
      have hcm : (c : ℕ) < Pa.m := lt_of_lt_of_le hcl' hrp.cuts
      have h1 := CLen.up_pP hrp hcl hcm
      rw [CLen.pP_cut hcl'] at h1
      have hxC : ((sys C k σ αη).play Pa).XTq (((sys C k σ αη).play Pa).cc c) =
          (sys C k σ αη).xC Pa c := by
        unfold GSys.xC; rw [if_pos hcl']; rfl
      have ht : (sys C k σ αη).tIn Pa.D ((c : ℕ) + 1) = cutT σ ((c : ℕ) + 1) :=
        GSys.tIn_succ_of_lt (sys C k σ αη) Pa.D hcl'
      have hhcut : (((sys C k σ αη).play Pa).hcut c : ℝ) =
          ((sys C k σ αη).h₀ Pa : ℝ) + ((sys C k σ αη).gC Pa c : ℝ) := by
        show (((sys C k σ αη).h₀ Pa + (sys C k σ αη).gC Pa c : ℚ) : ℝ) = _
        push_cast; ring
      rw [hxC, hhcut]
      simp only [cdat, cons_val_zero, cons_val_one]
      rw [ht] at h1
      convert h1 using 1
      ring
    exact CEnv.env_pc hrp hcl hok hout hc hνp hτp hVtip hL hR hP hr0 hg j

end Sys

end

end Hull.Per
