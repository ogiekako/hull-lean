import Per.CPlace

/-!
# Separation of the placed pieces of the perimeter output (completeness)

The intended placement (`CData.tpl`, Per/CData.lean) of the output pieces of a layout `L` with
data `D` satisfying `CPar` has pairwise disjoint interiors. Neighbouring pieces are separated by a
common line: the sides and the diagonal cuts of the cells (as in `Cham.Lay.dj_row` … `dj_diag`),
the anchor cuts, the slot lines, the sides of the cut triangles; the frames and the lower filler by
the lines of the pockets. All other pairs are separated by their bounding boxes (Per/CPlace.lean).
-/

namespace Hull.Per

open Hull.Cham Hull.Cham.Lay Set Matrix

noncomputable section

namespace PLay

variable {L : PLay}

namespace CData

variable {D : CData L} {η ρ M gm δ wm κ fm : ℚ} (h : L.OK η ρ M gm δ wm κ) (ho : L.OutOK wm fm)
  {tall : Fin L.nB → Fin 2 → Bool} {ξ ν τ : ℝ} (hc : D.CPar tall ξ ν τ wm)
  (hg : ∀ s r, s < L.N → r < L.N → (L.ocell true s r).Good)

/-- The placed cell `(s, r)`. -/
def CS (D : CData L) (hg : ∀ s r, s < L.N → r < L.N → (L.ocell true s r).Good) (s r : ℕ)
    (hs : s < L.N) (hr : r < L.N) : Set P :=
  Shift ((L.ocell true s r).toVL (hg s r hs hr)).set ![D.X r, D.V r s]

theorem cs_q {s r : ℕ} {hs : s < L.N} {hr : r < L.N} {p : P} (hp : p ∈ CS D hg s r hs hr) :
    ![p 0 - D.X r, p 1 - D.V r s] ∈ ((L.ocell true s r).toVL (hg s r hs hr)).set :=
  shift_mk hp

/-! ## Neighbouring cells -/

/-- **Neighbours in a row** are separated by their common vertical side. -/
theorem dj_row {s r : ℕ} (h1 : s + 1 < L.N) (h2 : r < L.N) :
    Disjoint (interior (CS D hg s r (by omega) h2)) (interior (CS D hg (s + 1) r h1 h2)) := by
  refine disj_lin 1 0 ((L.Xq r (s + 1) : ℝ) + D.X r) (Or.inl one_ne_zero) (fun p hp => ?_)
    (fun p hp => ?_)
  · obtain ⟨-, b, -⟩ := PCellG'.box (hg s r (by omega) h2) (cs_q hg hp)
    rw [xR_of (fun e => by omega)] at b
    simp only [cons_val_zero] at b
    linarith
  · obtain ⟨b, -, -⟩ := PCellG'.box (hg (s + 1) r h1 h2) (cs_q hg hp)
    rw [xL_of (fun e => by omega)] at b
    simp only [cons_val_zero] at b
    linarith

include hc in
/-- **Neighbours in a column** are separated by their common horizontal side. -/
theorem dj_col {s r : ℕ} (h1 : s < L.N) (h2 : r + 1 < L.N) :
    Disjoint (interior (CS D hg s r h1 (by omega))) (interior (CS D hg s (r + 1) h1 h2)) := by
  refine disj_lin 0 1 ((L.Yq (r + 1) s : ℝ) + D.V r s) (Or.inr one_ne_zero)
    (fun p hp => ?_) (fun p hp => ?_)
  · have b := PCellG'.top_le (hg s r h1 (by omega)) (cs_q hg hp)
    rcases oroof (L := L) (out := true) (s := s) (r := r) with hn | ⟨t, -, hrN, -, -⟩
    · rw [hn] at b
      simp only [Option.map_none, Option.getD_none, ocell_yT, cons_val_one, cons_val_zero] at b
      linarith
    · omega
  · obtain ⟨-, -, b⟩ := PCellG'.box (hg s (r + 1) h1 h2) (cs_q hg hp)
    rw [yB_of (by omega)] at b
    simp only [cons_val_one, cons_val_zero] at b
    have := hc.V_mono r s
    linarith

include h hc in
/-- **The anti-diagonal neighbours** are separated by the stagger of the rows. -/
theorem dj_anti {s r : ℕ} (h1 : s + 1 < L.N) (h2 : r + 1 < L.N) :
    Disjoint (interior (CS D hg s (r + 1) (by omega) h2))
      (interior (CS D hg (s + 1) r h1 (by omega))) := by
  have hX := OK.runX (L := L) (r := r + 1) (s := s + 1) (by omega) h2 (by omega) h1
  rw [Nat.add_sub_cancel] at hX
  have hl := (h.l (r + 1) (s + 1) ⟨by omega, h2, by omega, h1⟩).1
  have hX' : (L.Xq r (s + 1) : ℝ) - L.Xq (r + 1) (s + 1) = L.l (r + 1) (s + 1) := by
    exact_mod_cast hX
  have hl' : (wm : ℝ) ≤ L.l (r + 1) (s + 1) := by exact_mod_cast hl
  have x1 := abs_le.1 (hc.X_bd r)
  have x2 := abs_le.1 (hc.X_bd (r + 1))
  have hw := hc.ξw
  refine disj_lin 1 0 ((L.Xq (r + 1) (s + 1) : ℝ) + D.X (r + 1)) (Or.inl one_ne_zero)
    (fun p hp => ?_) (fun p hp => ?_)
  · obtain ⟨-, b, -⟩ := PCellG'.box (hg s (r + 1) (by omega) h2) (cs_q hg hp)
    rw [xR_of (fun e => by omega)] at b
    simp only [cons_val_zero] at b
    linarith
  · obtain ⟨b, -, -⟩ := PCellG'.box (hg (s + 1) r h1 (by omega)) (cs_q hg hp)
    rw [xL_of (fun e => by omega)] at b
    simp only [cons_val_zero] at b
    linarith

include h ho hc in
/-- **The diagonal neighbours** are separated by the line of their junction. -/
theorem dj_diag {s r : ℕ} (h1 : s + 1 < L.N) (h2 : r + 1 < L.N) :
    Disjoint (interior (CS D hg s r (by omega) (by omega)))
      (interior (CS D hg (s + 1) (r + 1) h1 h2)) := by
  obtain ⟨l0, -, lam1⟩ := h.jn (r := r + 1) (s := s + 1) (by omega) h2 (by omega) h1
  obtain ⟨d0, -⟩ := odel_bd h ho (out := true) (r + 1) (s + 1)
  have hX := OK.runX (L := L) (r := r + 1) (s := s + 1) (by omega) h2 (by omega) h1
  have hY := OK.runY (L := L) (r := r + 1) (s := s + 1) (by omega) h2 (by omega) h1
  rw [Nat.add_sub_cancel] at hX hY
  set lm := L.lam (r + 1) (s + 1) with hlm
  set d := L.odel true (r + 1) (s + 1) with hd
  set l := L.l (r + 1) (s + 1) with hll
  have hlm0 : (0 : ℚ) < lm := by linarith
  have hlm0' : (0 : ℝ) < lm := by exact_mod_cast hlm0
  have hl0' : (0 : ℝ) < l := by exact_mod_cast l0
  have hd0' : (0 : ℝ) ≤ d := by exact_mod_cast d0
  have hX' : (L.Xq r (s + 1) : ℝ) - L.Xq (r + 1) (s + 1) = l := by exact_mod_cast hX
  have hY' : (L.Yq (r + 1) s : ℝ) - L.Yq (r + 1) (s + 1) = lm * l := by exact_mod_cast hY
  set A : ℝ := (l : ℝ) + (d : ℝ) / lm with hA
  have hA0 : 0 < A := by have : (0 : ℝ) ≤ d / lm := div_nonneg hd0' hlm0'.le; linarith
  have hlmA : (lm : ℝ) * A = lm * l + d := by
    rw [hA, mul_add, mul_div_cancel₀ _ hlm0'.ne']
  -- the two cuts
  have cutA : ∀ q ∈ ((L.ocell true s r).toVL (hg s r (by omega) (by omega))).set,
      (lm : ℝ) * q 0 + q 1 ≤ (L.Yq (r + 1) (s + 1) : ℝ) - d + lm * L.Xq r (s + 1) := by
    intro q hq
    have hro : (L.ocell true s r).roof = none := by
      rcases oroof (L := L) (out := true) (s := s) (r := r) with hn | ⟨t, -, hrN, -, -⟩
      · exact hn
      · omega
    have hsl : (L.ocell true s r).slant = none := by
      rcases oslant (L := L) (out := true) (s := s) (r := r) with hn | ⟨c, hrN, -⟩ | ⟨c, hrN, -⟩
      · exact hn
      · omega
      · omega
    have hne : (L.ocell true s r).ne = some (L.Yq (r + 1) (s + 1) - d,
        L.Xq (r + 1) (s + 1) - d / lm) := by
      rcases one (L := L) (out := true) (s := s) (r := r) with hn | ⟨-, -, e⟩ | ⟨i, e, -⟩ |
        ⟨c, -, e, -⟩
      · simp only [ocell] at hn; rw [if_pos ⟨h2, h1⟩] at hn; cases hn
      · exact e
      · omega
      · omega
    have := PCellG'.ne_line (hg s r (by omega) (by omega)) hq hro hsl hne (L := lm) hA0
      (by rw [xR_of (fun e => by omega)]; push_cast; linarith)
      (by rw [ocell_yT, hlmA]; push_cast; linarith)
    rw [xR_of (fun e => by omega)] at this
    push_cast at this
    linarith
  have cutB : ∀ q ∈ ((L.ocell true (s + 1) (r + 1)).toVL (hg (s + 1) (r + 1) h1 h2)).set,
      (L.Yq (r + 1) (s + 1) : ℝ) + d + lm * L.Xq r (s + 1) ≤ (lm : ℝ) * q 0 + q 1 := by
    intro q hq
    have hsw : (L.ocell true (s + 1) (r + 1)).sw = some (L.Xq r (s + 1) + d / lm,
        L.Yq (r + 1) s + d) := by
      simp only [ocell]
      rw [if_pos ⟨by omega, by omega⟩]
      simp only [Nat.add_sub_cancel, hd, hlm]
    have := PCellG'.sw_line (hg (s + 1) (r + 1) h1 h2) hq hsw (L := lm) hA0
      (by rw [xL_of (fun e => by omega)]; push_cast; linarith)
      (by rw [yB_of (by omega), hlmA]; push_cast; linarith)
    rw [xL_of (fun e => by omega)] at this
    push_cast at this
    have e : (lm : ℝ) * L.Xq (r + 1) (s + 1) = lm * L.Xq r (s + 1) - lm * l := by
      rw [← hX']; ring
    linarith
  have key := hc.jn r s h2 h1
  refine disj_lin lm 1 ((L.Yq (r + 1) (s + 1) : ℝ) - d + lm * L.Xq r (s + 1) +
      lm * D.X r + D.V r s) (Or.inr one_ne_zero) (fun p hp => ?_) (fun p hp => ?_)
  · have := cutA _ (cs_q hg hp)
    simp only [cons_val_zero, cons_val_one] at this
    linarith
  · have := cutB _ (cs_q hg hp)
    simp only [cons_val_zero, cons_val_one] at this
    linarith

/-! ## The anchors against their two cells -/

include h ho in
theorem anc_A {a : ℚ} (ha : 0 < a) (hpa : L.p ≤ wm * a / 100) :
    (0 : ℝ) < (a : ℝ) / 5 - L.p := by
  have := ho.p0
  have := h.wm5
  have : L.p < a / 5 := by nlinarith
  have := (Rat.cast_lt (K := ℝ)).2 this
  push_cast at this
  linarith

theorem opc_t : L.opc true = L.p := by simp [opc]

include h ho in
/-- **The left anchor and its upper cell** are separated by the cut of the anchor. -/
theorem dj_ancL_up (hP : L.POK) (i : Fin L.nA) :
    Disjoint (interior (Shift (L.ancLV hP i).set (D.tp (.ancL i))))
      (interior (CS D hg 0 (L.ar i) (by have := h.arN i; omega) (by have := h.arN i; omega))) := by
  have a0 : (0 : ℝ) < L.aL i := by exact_mod_cast (h.aL i).1.trans_lt' h.δ0
  have hA := anc_A h ho (h.δ0.trans_le (h.aL i).1) (ho.pA i).1
  have hsw : (L.ocell true 0 (L.ar i)).sw =
      some (L.aL i / 5, L.Yq (L.ar i) 0 + 1 / 5 - L.opc true / L.aL i) := by
    have e : (L.ocell true 0 (L.ar i)).sw =
        (L.oAnc (L.ar i)).map fun j => (L.aL j / 5, L.Yq (L.ar i) 0 + 1 / 5 - L.opc true / L.aL j) := by
      simp only [ocell]; split_ifs <;> first | rfl | omega
    rw [e, h.oAnc_eq i]; rfl
  have hxL := xL_pc (L := L) (out := true) (s := 0) (r := L.ar i) ⟨(ho.ancP i).2, rfl⟩
  have hyB := yB_of (L := L) (out := true) (s := 0) (r := L.ar i) (by have := h.ar3 i; omega)
  set Y : ℝ := (L.Yq (L.ar i) 0 : ℝ)
  refine disj_lin (1 / (L.aL i : ℝ)) 1 (Y + 1 / 5 + D.X (L.ar i) / L.aL i + D.V (L.ar i) 0)
    (Or.inr one_ne_zero) (fun p hp => ?_) (fun p hp => ?_)
  · have hq := shift_mk hp
    have := vl_half (L.ancLV hP i) (α := 1 / (L.aL i : ℝ)) (β := 1) (c := Y + 1 / 5)
      (fun a ha => by
        simp only [ancLV, Pc'.ancL, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl <;> simp only [Y] <;> push_cast <;> field_simp <;> linarith) _ hq
    simp only [cons_val_zero, cons_val_one] at this
    have e : 1 / (L.aL i : ℝ) * (p 0 - 0) + 1 * (p 1 - (D.V (L.ar i) 0 + D.X (L.ar i) / L.aL i)) =
        1 / (L.aL i : ℝ) * p 0 + 1 * p 1 - (D.X (L.ar i) / L.aL i + D.V (L.ar i) 0) := by ring
    rw [e] at this
    linarith
  · have hq := cs_q hg hp
    have := PCellG'.sw_line (hg 0 (L.ar i) (by have := h.arN i; omega) (by have := h.arN i; omega)) hq hsw (L := 1 / (L.aL i : ℝ))
      (A := (L.aL i : ℝ) / 5 - L.p) hA
      (by rw [hxL, opc_t]; push_cast; ring)
      (by rw [hyB, opc_t]; push_cast; field_simp; ring)
    rw [hxL, opc_t] at this
    simp only [cons_val_zero, cons_val_one] at this
    push_cast at this
    have e : 1 / (L.aL i : ℝ) * (p 0 - D.X (L.ar i)) + (p 1 - D.V (L.ar i) 0) =
        1 / (L.aL i : ℝ) * p 0 + 1 * p 1 - (D.X (L.ar i) / L.aL i + D.V (L.ar i) 0) := by ring
    have e2 : (L.Yq (L.ar i) 0 : ℝ) + 1 / 5 - L.p / L.aL i + 1 / L.aL i * L.p = Y + 1 / 5 := by
      simp only [Y]; ring
    linarith

include h ho hc in
/-- **The left anchor and its lower cell** are separated by the cut of the anchor. -/
theorem dj_ancL_lo (hP : L.POK) (i : Fin L.nA) :
    Disjoint (interior (CS D hg 0 (L.ar i - 1) (by have := h.arN i; omega)
        (by have := h.arN i; omega)))
      (interior (Shift (L.ancLV hP i).set (D.tp (.ancL i)))) := by
  have a0 : (0 : ℝ) < L.aL i := by exact_mod_cast (h.aL i).1.trans_lt' h.δ0
  have hA := anc_A h ho (h.δ0.trans_le (h.aL i).1) (ho.pA i).1
  have h3 := h.ar3 i
  have hN := h.arN i
  have hr1 : L.ar i - 1 + 1 = L.ar i := by omega
  have hnw : (L.ocell true 0 (L.ar i - 1)).nw =
      some (L.aL i / 5, L.Yq (L.ar i) 0 - 1 / 5 + L.opc true / L.aL i) := by
    have e : (L.ocell true 0 (L.ar i - 1)).nw = (L.oAnc (L.ar i - 1 + 1)).map fun j =>
        (L.aL j / 5, L.Yq (L.ar i - 1 + 1) 0 - 1 / 5 + L.opc true / L.aL j) := by
      simp only [ocell]; split_ifs <;> rfl
    rw [e, hr1, h.oAnc_eq i]; rfl
  have hro : (L.ocell true 0 (L.ar i - 1)).roof = none := by
    rcases oroof (L := L) (out := true) (s := 0) (r := L.ar i - 1) with hn | ⟨t, -, hrN, -, -⟩
    · exact hn
    · omega
  have hsl : (L.ocell true 0 (L.ar i - 1)).slant = none := by
    rcases oslant (L := L) (out := true) (s := 0) (r := L.ar i - 1) with hn | ⟨c, hrN, -⟩ |
      ⟨c, hrN, -⟩
    · exact hn
    · omega
    · omega
  have hxL := xL_pc (L := L) (out := true) (s := 0) (r := L.ar i - 1) ⟨(ho.ancP i).1, rfl⟩
  have hyT : (L.ocell true 0 (L.ar i - 1)).yT = L.Yq (L.ar i) 0 := by rw [ocell_yT, hr1]
  set Y : ℝ := (L.Yq (L.ar i) 0 : ℝ)
  have hX := hc.anc i
  have hV := hc.V_mono (L.ar i - 1) 0
  rw [hr1] at hV
  refine disj_lin (-(1 / (L.aL i : ℝ))) 1 (Y - 1 / 5 + D.V (L.ar i - 1) 0 - D.X (L.ar i - 1) / L.aL i)
    (Or.inr one_ne_zero) (fun p hp => ?_) (fun p hp => ?_)
  · have hq := cs_q hg hp
    have := PCellG'.nw_line (hg 0 (L.ar i - 1) (by omega) (by omega)) hq hro hsl hnw
      (M := 1 / (L.aL i : ℝ)) (A := (L.aL i : ℝ) / 5 - L.p) hA
      (by rw [hxL, opc_t]; push_cast; ring)
      (by rw [hyT, opc_t]; push_cast; field_simp; ring)
    rw [hyT] at this
    simp only [cons_val_zero, cons_val_one] at this
    push_cast at this
    have e : (L.aL i : ℝ) / 5 * (1 / L.aL i) = 1 / 5 := by field_simp
    have e2 : p 1 - D.V (L.ar i - 1) 0 - 1 / (L.aL i : ℝ) * (p 0 - D.X (L.ar i - 1)) =
        -(1 / (L.aL i : ℝ)) * p 0 + 1 * p 1 - (D.V (L.ar i - 1) 0 - D.X (L.ar i - 1) / L.aL i) := by
      ring
    have e3 : 1 / (L.aL i : ℝ) * (L.aL i / 5) = 1 / 5 := by field_simp
    linarith
  · have hq := shift_mk hp
    have := vl_half (L.ancLV hP i) (α := 1 / (L.aL i : ℝ)) (β := -1) (c := -(Y - 1 / 5))
      (fun a ha => by
        simp only [ancLV, Pc'.ancL, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl <;> simp only [Y] <;> push_cast <;> field_simp <;> linarith) _ hq
    simp only [cons_val_zero, cons_val_one] at this
    have e : D.X (L.ar i - 1) / (L.aL i : ℝ) = -(D.X (L.ar i) / L.aL i) := by
      rw [show D.X (L.ar i - 1) = -D.X (L.ar i) by linarith]; ring
    have e2 : 1 / (L.aL i : ℝ) * (p 0 - 0) + -1 * (p 1 - (D.V (L.ar i) 0 + D.X (L.ar i) / L.aL i)) =
        -(-(1 / (L.aL i : ℝ)) * p 0 + 1 * p 1) + D.V (L.ar i) 0 + D.X (L.ar i) / L.aL i := by ring
    rw [e2] at this
    linarith

include h ho in
/-- **The right anchor and its upper cell** are separated by the cut of the anchor. -/
theorem dj_ancR_up (hP : L.POK) (i : Fin L.nA) :
    Disjoint (interior (Shift (L.ancRV hP i).set (D.tp (.ancR i))))
      (interior (CS D hg (L.N - 1) (L.ar i) (by have := h.arN i; omega)
        (by have := h.arN i; omega))) := by
  have a0 : (0 : ℝ) < L.aR i := by exact_mod_cast (h.aR i).1.trans_lt' h.δ0
  have hA := anc_A h ho (h.δ0.trans_le (h.aR i).1) (ho.pA i).2
  have hN := h.arN i
  have hN1 : L.N - 1 + 1 = L.N := by omega
  have hse : (L.ocell true (L.N - 1) (L.ar i)).se =
      some (L.N - L.aR i / 5, L.Yq (L.ar i) (L.N - 1) + 1 / 5 - L.opc true / L.aR i) := by
    have e : (L.ocell true (L.N - 1) (L.ar i)).se = (L.oAnc (L.ar i)).map fun j =>
        (L.N - L.aR j / 5, L.Yq (L.ar i) (L.N - 1) + 1 / 5 - L.opc true / L.aR j) := by
      simp only [ocell]; split_ifs; rfl
    rw [e, h.oAnc_eq i]; rfl
  have hxR := xR_pc (L := L) (out := true) (s := L.N - 1) (r := L.ar i) ⟨(ho.ancP i).2, hN1⟩
  have hyB := yB_of (L := L) (out := true) (s := L.N - 1) (r := L.ar i)
    (by have := h.ar3 i; omega)
  set Y : ℝ := (L.Yq (L.ar i) (L.N - 1) : ℝ)
  refine disj_lin (-(1 / (L.aR i : ℝ))) 1
    (Y + 1 / 5 - L.N / L.aR i + D.V (L.ar i) (L.N - 1) - D.X (L.ar i) / L.aR i)
    (Or.inr one_ne_zero) (fun p hp => ?_) (fun p hp => ?_)
  · have hq := shift_mk hp
    have := vl_half (L.ancRV hP i) (α := -(1 / (L.aR i : ℝ))) (β := 1) (c := Y + 1 / 5 - L.N / L.aR i)
      (fun a ha => by
        simp only [ancRV, Pc'.ancR, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl <;> simp only [Y] <;> push_cast <;> field_simp <;> linarith) _ hq
    simp only [cons_val_zero, cons_val_one] at this
    linarith
  · have hq := cs_q hg hp
    have := PCellG'.se_line (hg (L.N - 1) (L.ar i) (by omega) (by omega)) hq hse
      (M := 1 / (L.aR i : ℝ)) (A := (L.aR i : ℝ) / 5 - L.p) hA
      (by rw [hxR, opc_t]; push_cast; ring)
      (by rw [hyB, opc_t]; push_cast; field_simp; ring)
    rw [hyB] at this
    simp only [cons_val_zero, cons_val_one] at this
    push_cast at this
    have e : 1 / (L.aR i : ℝ) * ((L.N : ℝ) - L.aR i / 5) = L.N / L.aR i - 1 / 5 := by
      field_simp
    have e2 : 1 / (L.aR i : ℝ) * (p 0 - D.X (L.ar i)) = 1 / (L.aR i : ℝ) * p 0 - D.X (L.ar i) / L.aR i := by
      ring
    linarith

include h ho hc in
/-- **The right anchor and its lower cell** are separated by the cut of the anchor. -/
theorem dj_ancR_lo (hP : L.POK) (i : Fin L.nA) :
    Disjoint (interior (CS D hg (L.N - 1) (L.ar i - 1) (by have := h.arN i; omega)
        (by have := h.arN i; omega)))
      (interior (Shift (L.ancRV hP i).set (D.tp (.ancR i)))) := by
  have a0 : (0 : ℝ) < L.aR i := by exact_mod_cast (h.aR i).1.trans_lt' h.δ0
  have hA := anc_A h ho (h.δ0.trans_le (h.aR i).1) (ho.pA i).2
  have h3 := h.ar3 i
  have hN := h.arN i
  have hr1 : L.ar i - 1 + 1 = L.ar i := by omega
  have hN1 : L.N - 1 + 1 = L.N := by omega
  have hne : (L.ocell true (L.N - 1) (L.ar i - 1)).ne =
      some (L.Yq (L.ar i) (L.N - 1) - 1 / 5 + L.opc true / L.aR i, L.N - L.aR i / 5) := by
    have e : (L.ocell true (L.N - 1) (L.ar i - 1)).ne = (L.oAnc (L.ar i - 1 + 1)).map fun j =>
        (L.Yq (L.ar i - 1 + 1) (L.N - 1) - 1 / 5 + L.opc true / L.aR j, L.N - L.aR j / 5) := by
      simp only [ocell]; split_ifs <;> first | rfl | omega
    rw [e, hr1, h.oAnc_eq i]; rfl
  have hro : (L.ocell true (L.N - 1) (L.ar i - 1)).roof = none := by
    rcases oroof (L := L) (out := true) (s := L.N - 1) (r := L.ar i - 1) with hn | ⟨t, -, hrN, -, -⟩
    · exact hn
    · omega
  have hsl : (L.ocell true (L.N - 1) (L.ar i - 1)).slant = none := by
    rcases oslant (L := L) (out := true) (s := L.N - 1) (r := L.ar i - 1) with hn | ⟨c, hrN, -⟩ |
      ⟨c, hrN, -⟩
    · exact hn
    · omega
    · omega
  have hxR := xR_pc (L := L) (out := true) (s := L.N - 1) (r := L.ar i - 1) ⟨(ho.ancP i).1, hN1⟩
  have hyT : (L.ocell true (L.N - 1) (L.ar i - 1)).yT = L.Yq (L.ar i) (L.N - 1) := by
    rw [ocell_yT, hr1]
  set Y : ℝ := (L.Yq (L.ar i) (L.N - 1) : ℝ)
  have hX := hc.anc i
  have hV := hc.V_mono (L.ar i - 1) (L.N - 1)
  rw [hr1] at hV
  refine disj_lin (1 / (L.aR i : ℝ)) 1
    (Y - 1 / 5 + L.N / L.aR i + D.V (L.ar i - 1) (L.N - 1) + D.X (L.ar i - 1) / L.aR i)
    (Or.inr one_ne_zero) (fun p hp => ?_) (fun p hp => ?_)
  · have hq := cs_q hg hp
    have := PCellG'.ne_line (hg (L.N - 1) (L.ar i - 1) (by omega) (by omega)) hq hro hsl hne
      (L := 1 / (L.aR i : ℝ)) (A := (L.aR i : ℝ) / 5 - L.p) hA
      (by rw [hxR, opc_t]; push_cast; ring)
      (by rw [hyT, opc_t]; push_cast; field_simp; ring)
    rw [hxR, opc_t] at this
    simp only [cons_val_zero, cons_val_one] at this
    push_cast at this
    have e : 1 / (L.aR i : ℝ) * ((L.N : ℝ) - L.p) + L.p / L.aR i = L.N / L.aR i := by
      field_simp; ring
    have e2 : 1 / (L.aR i : ℝ) * (p 0 - D.X (L.ar i - 1)) + (p 1 - D.V (L.ar i - 1) (L.N - 1)) =
        1 / (L.aR i : ℝ) * p 0 + 1 * p 1 - (D.X (L.ar i - 1) / L.aR i + D.V (L.ar i - 1) (L.N - 1)) := by
      ring
    linarith
  · have hq := shift_mk hp
    have := vl_half (L.ancRV hP i) (α := -(1 / (L.aR i : ℝ))) (β := -1)
      (c := -(Y - 1 / 5 + L.N / L.aR i))
      (fun a ha => by
        simp only [ancRV, Pc'.ancR, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl <;> simp only [Y] <;> push_cast <;> field_simp <;> linarith) _ hq
    simp only [cons_val_zero, cons_val_one] at this
    have e : D.X (L.ar i - 1) / (L.aR i : ℝ) = -(D.X (L.ar i) / L.aR i) := by
      rw [show D.X (L.ar i - 1) = -D.X (L.ar i) by linarith]; ring
    linarith

theorem shift_mk' {S : Set P} {p t : P} (hp : p ∈ Shift S t) : ![p 0 - t 0, p 1 - t 1] ∈ S := by
  have e : ![p 0 - t 0, p 1 - t 1] = p - t := by funext c; fin_cases c <;> rfl
  rw [e]; exact hp

include h ho hc in
theorem X_top : D.X (L.N - 1) = 0 := by
  have := h.N6
  exact hc.X_un _ (by
    have := not_paired_top (L := L) ho (r := L.N - 1) (by omega)
    simpa using this)

/-! ## The plugs against their two cells -/

theorem plug_half (px l sg : ℚ) (hl : 0 < l) (hs : 0 < sg) :
    ∀ q ∈ (Pp.plug px l sg hl hs).set,
      -(sg : ℝ) * q 0 + 1 * q 1 ≤ l - sg * px ∧ 1 * q 0 + 0 * q 1 ≤ px := by
  have hs' : (0 : ℝ) < sg := by exact_mod_cast hs
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  intro q hq
  constructor
  · exact vl_half _ (fun a ha => by
      simp only [Pp.plug, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> push_cast <;> field_simp <;> linarith) q hq
  · exact vl_half _ (fun a ha => by
      simp only [Pp.plug, List.mem_cons, List.not_mem_nil, or_false] at ha
      have : (0 : ℝ) ≤ l / sg := by positivity
      rcases ha with rfl | rfl | rfl <;> push_cast <;> linarith) q hq

include h ho hc in
/-- **A plug and the cell left of its slot** are separated by the slanted side of the slot. -/
theorem dj_plug_l (hP : L.POK) (b : Fin L.nB) (e : Fin 2) :
    Disjoint (interior (Shift (if tall b e then L.plugT hP b e else L.plugS hP b e).set
        (D.tp (.plug b e))))
      (interior (CS D hg (L.sc b e) 0 (by have := ho.scN b e; omega)
        (by have := h.N6; omega))) := by
  have hsN := ho.scN b e
  have sg0 : (0 : ℝ) < L.sg b := by
    have := (Rat.cast_le (K := ℝ)).2 (h.sg b).1; push_cast at this; linarith
  set l : ℚ := if tall b e then L.pl + L.ht else L.pl with hl
  set px : ℚ := L.pxq b e with hpx
  have hpl : ∀ q ∈ (if tall b e then L.plugT hP b e else L.plugS hP b e).set,
      -(L.sg b : ℝ) * q 0 + 1 * q 1 ≤ l - L.sg b * px := by
    intro q hq
    split_ifs at hq with ht
    · have := (plug_half _ _ _ _ _ q hq).1
      simp only [hl, if_pos ht, hpx]; push_cast at this ⊢; exact this
    · have := (plug_half _ _ _ _ _ q hq).1
      simp only [hl, if_neg ht, hpx]; exact this
  have hse : (L.ocell true (L.sc b e) 0).se =
      some (L.Xq 0 (L.sc b e + 1) - (L.pl + L.osh true b e + L.ofl true (L.sc b e)) / L.sg b,
        L.pl + L.osh true b e) := by
    have e1 : (L.ocell true (L.sc b e) 0).se = (L.oSlot (L.sc b e)).map fun be =>
        (L.Xq 0 (L.sc b e + 1) - (L.pl + L.osh true be.1 be.2 + L.ofl true (L.sc b e)) / L.sg be.1,
          L.pl + L.osh true be.1 be.2) := by
      simp only [ocell]; split_ifs <;> first | rfl | omega
    rw [e1, ho.oSlot_eq b e]; rfl
  have hxR := xR_of (L := L) (out := true) (s := L.sc b e) (r := 0) (fun e => by omega)
  have hyB := yB_fl (L := L) (out := true) (s := L.sc b e) (r := 0) rfl
  have hsh : L.osh true b e = L.sh b e := by simp [osh]
  have hfl : L.ofl true (L.sc b e) = L.flo (L.sc b e) := by simp [ofl]
  rw [hsh, hfl] at hse
  rw [hfl] at hyB
  have hpos : (0 : ℚ) < L.pl + L.sh b e + L.flo (L.sc b e) := by
    have := abs_le.1 (ho.flo (L.sc b e)); have := (ho.sh b e).1; have := ho.fm; have := h.pl0
    linarith
  have hpos' : (0 : ℝ) < ((L.pl + L.sh b e + L.flo (L.sc b e) : ℚ) : ℝ) / L.sg b := by
    have := (Rat.cast_lt (K := ℝ)).2 hpos; push_cast at this ⊢; positivity
  have hV := hc.V0 (L.sc b e)
  have hX := hc.X0
  have hslot := (Rat.cast_le (K := ℝ)).2 (hc.slot b e)
  have hpb : L.pfl tall (L.sc b e) = L.flo (L.sc b e) + (if tall b e then L.ht else 0) := by
    simp [pfl, pbon, ho.oSlot_eq b e]
  rw [hpb] at hV
  refine disj_lin (-(L.sg b : ℝ)) 1 ((l : ℝ) - L.sg b * px) (Or.inr one_ne_zero)
    (fun p hp => ?_) (fun p hp => ?_)
  · have hq := shift_mk' hp
    have := hpl _ hq
    simp only [tp, Pi.zero_apply, sub_zero, cons_val_zero, cons_val_one] at this
    exact this
  · have hq := cs_q hg hp
    have := PCellG'.se_line (hg (L.sc b e) 0 (by omega) (by have := h.N6; omega)) hq hse
      (M := (L.sg b : ℝ)) (A := ((L.pl + L.sh b e + L.flo (L.sc b e) : ℚ) : ℝ) / L.sg b) hpos'
      (by rw [hxR]; push_cast; ring)
      (by rw [hyB]; push_cast; field_simp; ring)
    rw [hyB, hX] at this
    simp only [cons_val_zero, cons_val_one] at this
    rw [hV] at this
    push_cast at this hslot
    have e2 : (L.sg b : ℝ) * ((L.Xq 0 (L.sc b e + 1) : ℝ) -
        ((L.pl : ℝ) + L.sh b e + L.flo (L.sc b e)) / L.sg b) =
        L.sg b * L.Xq 0 (L.sc b e + 1) - (L.pl + L.sh b e + L.flo (L.sc b e)) := by
      field_simp
    have e3 : (px : ℝ) = L.Xq 0 (L.sc b e + 1) := by simp [hpx, pxq]
    rw [e3]
    split_ifs at hV this with ht
    · simp only [hl, if_pos ht]; push_cast; push_cast at hV; linarith
    · simp only [hl, if_neg ht]; push_cast at hV; linarith

include h ho hc in
/-- **A plug and the cell right of its slot** are separated by the vertical side of the slot. -/
theorem dj_plug_r (hP : L.POK) (b : Fin L.nB) (e : Fin 2) :
    Disjoint (interior (Shift (if tall b e then L.plugT hP b e else L.plugS hP b e).set
        (D.tp (.plug b e))))
      (interior (CS D hg (L.sc b e + 1) 0 (ho.scN b e) (by have := h.N6; omega))) := by
  have hX := hc.X0
  refine disj_lin 1 0 (L.pxq b e : ℝ) (Or.inl one_ne_zero) (fun p hp => ?_) (fun p hp => ?_)
  · have hq := shift_mk' hp
    have : 1 * (p 0 - D.tp (.plug b e) 0) + 0 * (p 1 - D.tp (.plug b e) 1) ≤ L.pxq b e := by
      split_ifs at hq
      · exact (plug_half _ _ _ _ _ _ hq).2
      · exact (plug_half _ _ _ _ _ _ hq).2
    simp only [tp, Pi.zero_apply, sub_zero] at this
    exact this
  · obtain ⟨bb, -, -⟩ := PCellG'.box (hg (L.sc b e + 1) 0 (ho.scN b e) (by have := h.N6; omega))
      (cs_q hg hp)
    rw [xL_of (fun e => by omega)] at bb
    simp only [cons_val_zero] at bb
    rw [hX] at bb
    simp only [pxq]
    linarith

/-! ## The cut triangles against their cells -/

theorem cutL_half (X0 X1 H d f k : ℚ) (hX : X0 < X1) (hd : 0 < d) (hf : 0 < f) (hk : 0 < k)
    {α β c : ℝ} (hv : ∀ a ∈ (Pp.cutL X0 X1 H d f k hX hd hf hk).L,
      α * (a.1.1 : ℝ) + β * (a.1.2 : ℝ) ≤ c) :
    ∀ q ∈ (Pp.cutL X0 X1 H d f k hX hd hf hk).set, α * q 0 + β * q 1 ≤ c :=
  vl_half _ hv

theorem cut_rows {t : P} {S : Set P} {p : P} (hp : p ∈ Shift S t) {α β c : ℝ}
    (hS : ∀ q ∈ S, α * q 0 + β * q 1 ≤ c) : α * p 0 + β * p 1 ≤ c + α * t 0 + β * t 1 := by
  have := hS _ (shift_mk' hp)
  simp only [cons_val_zero, cons_val_one] at this
  linarith

include h in
theorem no_cut_near {c : Fin L.nC} {s : ℕ} (h1 : s + 3 ≥ L.cc c) (h2 : s ≤ L.cc c + 3)
    (hs : s ≠ L.cc c) : L.oCut s = none := by
  rcases e : L.oCut s with _ | c'
  · rfl
  · have := oCut_spec e
    have := h.cc_near (c := c) (c' := c') (by omega) (by omega)
    subst this; omega

include h ho hc in
/-- **The left triangle and the cell `cc − 2` of the top row** are separated by the outer cut. -/
theorem dj_triL_a (hP : L.POK) (c : Fin L.nC) :
    Disjoint (interior (CS D hg (L.cc c - 2) (L.N - 1) (by have := h.ccN c; omega)
        (by have := h.N6; omega)))
      (interior (Shift (L.cutLO hP c).set (D.tp (.triL c)))) := by
  have hc4 := h.cc4 c
  have hcN := h.ccN c
  have hN1 : L.N - 1 + 1 = L.N := by omega
  obtain ⟨d0, -, -, -⟩ := cutL_bd h c
  have f0 : (0 : ℝ) < L.fL c := by
    have := (Rat.cast_le (K := ℝ)).2 (h.fL c).1; push_cast at this; linarith
  have d0' : (0 : ℝ) < L.odL c := by exact_mod_cast d0
  have hne : (L.ocell true (L.cc c - 2) (L.N - 1)).ne =
      some (L.N - L.odL c, L.XTq (L.cc c - 1) - L.odL c / L.fL c) := by
    have e : (L.ocell true (L.cc c - 2) (L.N - 1)).ne = (L.oCut (L.cc c - 2 + 2)).map fun c' =>
        (L.N - L.odL c', L.XTq (L.cc c' - 1) - L.odL c' / L.fL c') := by
      simp only [ocell]; split_ifs <;> first | rfl | omega
    rw [e, show L.cc c - 2 + 2 = L.cc c by omega, h.oCut_eq c]; rfl
  have hro : (L.ocell true (L.cc c - 2) (L.N - 1)).roof = none := by
    rcases oroof (L := L) (out := true) (s := L.cc c - 2) (r := L.N - 1) with hn | ⟨t, -, -, ht, -⟩
    · exact hn
    · exact absurd (by omega) (ho.tipC _ t c ht).1
  have hsl : (L.ocell true (L.cc c - 2) (L.N - 1)).slant = none := by
    have e : (L.ocell true (L.cc c - 2) (L.N - 1)).slant =
        match L.oCut (L.cc c - 2 + 1) with
        | some c => some (true, L.N - L.odL c)
        | none => (L.oCut (L.cc c - 2)).map fun c => (false, L.N - L.odR c) := by
      simp only [ocell]; rw [if_pos hN1]; rfl
    rw [e, no_cut_near h (c := c) (by omega) (by omega) (by omega),
      no_cut_near h (c := c) (by omega) (by omega) (by omega)]
    rfl
  have hxR : (L.ocell true (L.cc c - 2) (L.N - 1)).xR = L.XTq (L.cc c - 1) := by
    rw [xR_of (fun e => by omega), show L.cc c - 2 + 1 = L.cc c - 1 by omega]; rfl
  have hyT : (L.ocell true (L.cc c - 2) (L.N - 1)).yT = L.N := by rw [ocell_yT, hN1, h.Yq_N]
  have hX := X_top h ho hc
  have ht := (hc.triL c).1
  set X0 : ℝ := (L.XTq (L.cc c - 1) : ℝ)
  set dd : ℝ := (L.odL c : ℝ)
  refine disj_lin (L.fL c : ℝ) 1 (L.N - dd + L.fL c * X0 + D.V (L.N - 1) (L.cc c - 2))
    (Or.inr one_ne_zero) (fun p hp => ?_) (fun p hp => ?_)
  · have hq := cs_q hg hp
    have := PCellG'.ne_line (hg (L.cc c - 2) (L.N - 1) (by omega) (by omega)) hq hro hsl hne
      (L := (L.fL c : ℝ)) (A := dd / L.fL c) (div_pos d0' f0)
      (by rw [hxR]; push_cast; ring)
      (by rw [hyT]; push_cast; field_simp; ring)
    rw [hxR, hX] at this
    simp only [cons_val_zero, cons_val_one] at this
    push_cast at this
    linarith
  · have hv := cut_rows hp (α := -(L.fL c : ℝ)) (β := -1) (c := -(L.N - dd + L.fL c * X0))
      (cutL_half _ _ _ _ _ _ _ _ _ _ (fun a ha => by
        simp only [Pp.cutL, List.mem_cons, List.not_mem_nil, or_false] at ha
        have gL := (Rat.cast_lt (K := ℝ)).2 (hP.gapL c)
        have k0 := (Rat.cast_lt (K := ℝ)).2 (hP.hcut0 c)
        push_cast at k0
        have e : L.dLq c = L.odL c := rfl
        rcases ha with rfl | rfl | rfl | rfl <;> simp only [e, X0, dd] <;> push_cast <;>
          field_simp <;> nlinarith))
    simp only [tp] at hv
    linarith

include h ho hc in
/-- **The left triangle and the cell `cc − 1` of the top row** are separated by the inner cut. -/
theorem dj_triL_b (hP : L.POK) (c : Fin L.nC) :
    Disjoint (interior (CS D hg (L.cc c - 1) (L.N - 1) (by have := h.ccN c; omega)
        (by have := h.N6; omega)))
      (interior (Shift (L.cutLO hP c).set (D.tp (.triL c)))) := by
  have hc4 := h.cc4 c
  have hcN := h.ccN c
  have hN1 : L.N - 1 + 1 = L.N := by omega
  have gap := (Rat.cast_lt (K := ℝ)).2 (hP.gapL c)
  have hsl : (L.ocell true (L.cc c - 1) (L.N - 1)).slant = some (true, L.N - L.odL c) := by
    have e : (L.ocell true (L.cc c - 1) (L.N - 1)).slant =
        match L.oCut (L.cc c - 1 + 1) with
        | some c => some (true, L.N - L.odL c)
        | none => (L.oCut (L.cc c - 1)).map fun c => (false, L.N - L.odR c) := by
      simp only [ocell]; rw [if_pos hN1]; rfl
    rw [e, show L.cc c - 1 + 1 = L.cc c by omega, h.oCut_eq c]
  have hxR : (L.ocell true (L.cc c - 1) (L.N - 1)).xR = L.XTq (L.cc c) := by
    rw [xR_of (fun e => by omega), show L.cc c - 1 + 1 = L.cc c by omega]; rfl
  have hxL : (L.ocell true (L.cc c - 1) (L.N - 1)).xL = L.XTq (L.cc c - 1) := by
    rw [xL_of (fun e => by omega)]; rfl
  have hyT : (L.ocell true (L.cc c - 1) (L.N - 1)).yT = L.N := by rw [ocell_yT, hN1, h.Yq_N]
  have hX := X_top h ho hc
  have ht := (hc.triL c).2
  set X0 : ℝ := (L.XTq (L.cc c - 1) : ℝ)
  set X1 : ℝ := (L.XTq (L.cc c) : ℝ)
  set g : ℝ := (L.gL c : ℝ)
  have hd : (L.odL c : ℝ) = g * (X1 - X0) := by simp only [odL, g, X0, X1]; push_cast; ring
  refine disj_lin (-g) 1 (L.N - g * X1 + D.V (L.N - 1) (L.cc c - 1))
    (Or.inr one_ne_zero) (fun p hp => ?_) (fun p hp => ?_)
  · have hq := cs_q hg hp
    have := PCellG'.slant_true_line (hg (L.cc c - 1) (L.N - 1) (by omega) (by omega)) hq hsl
      (M := g) (A := X1 - X0) (by linarith)
      (by rw [hxR, hxL])
      (by rw [hyT]; push_cast; rw [hd]; ring)
    rw [hxR, hyT, hX] at this
    simp only [cons_val_zero, cons_val_one] at this
    push_cast at this
    linarith
  · have g0 : (0 : ℝ) ≤ g := by
      have := (Rat.cast_le (K := ℝ)).2 ((h.wg.trans (h.gL c).1))
      have := (Rat.cast_lt (K := ℝ)).2 h.wm0; push_cast at this; simp only [g]; linarith
    have f0 : (0 : ℝ) < L.fL c := by
      have := (Rat.cast_le (K := ℝ)).2 (h.fL c).1; push_cast at this; linarith
    obtain ⟨d0, -, -, -⟩ := cutL_bd h c
    have d0' : (0 : ℝ) < L.odL c := by exact_mod_cast d0
    have hv := cut_rows hp (α := g) (β := -1) (c := -(L.N - g * X1))
      (cutL_half _ _ _ _ _ _ _ _ _ _ (fun a ha => by
        simp only [Pp.cutL, List.mem_cons, List.not_mem_nil, or_false] at ha
        have k0 := (Rat.cast_lt (K := ℝ)).2 (hP.hcut0 c)
        push_cast at k0
        have e : L.dLq c = L.odL c := rfl
        have q0 : (0 : ℝ) ≤ (L.odL c : ℝ) / L.fL c := by positivity
        have q1 := mul_nonneg g0 q0
        rcases ha with rfl | rfl | rfl | rfl <;> simp only [e] <;> push_cast <;>
          nlinarith [hd]))
    simp only [tp] at hv
    linarith

include h ho hc in
/-- **The left triangle and the cell `cc` of the top row** are separated by the seam `XT cc`. -/
theorem dj_triL_c (hP : L.POK) (c : Fin L.nC) :
    Disjoint (interior (Shift (L.cutLO hP c).set (D.tp (.triL c))))
      (interior (CS D hg (L.cc c) (L.N - 1) (by have := h.ccN c; omega)
        (by have := h.N6; omega))) := by
  have hc4 := h.cc4 c
  have hX := X_top h ho hc
  have hx0 := hc.tLx c
  refine disj_lin 1 0 (L.XTq (L.cc c) : ℝ) (Or.inl one_ne_zero) (fun p hp => ?_) (fun p hp => ?_)
  · have hv := cut_rows hp (α := 1) (β := 0) (c := (L.XTq (L.cc c) : ℝ))
      (cutL_half _ _ _ _ _ _ _ _ _ _ (fun a ha => by
        simp only [Pp.cutL, List.mem_cons, List.not_mem_nil, or_false] at ha
        have gL := (Rat.cast_lt (K := ℝ)).2 (hP.gapL c)
        obtain ⟨d0, -, f0, -⟩ := cutL_bd h c
        have : (0 : ℝ) < (L.odL c : ℝ) / L.fL c := by exact_mod_cast f0
        have e : L.dLq c = L.odL c := rfl
        rcases ha with rfl | rfl | rfl | rfl <;> simp only [e] <;> push_cast <;> linarith))
    simp only [tp] at hv
    linarith
  · obtain ⟨bb, -, -⟩ := PCellG'.box (hg (L.cc c) (L.N - 1) (by have := h.ccN c; omega)
      (by have := h.N6; omega)) (cs_q hg hp)
    rw [xL_of (fun e => by omega)] at bb
    simp only [cons_val_zero] at bb
    rw [hX] at bb
    have : (L.XTq (L.cc c) : ℝ) = (L.Xq (L.N - 1) (L.cc c) : ℝ) := rfl
    linarith

theorem cutR_half (X1 X2 H d f k : ℚ) (hX : X1 < X2) (hd : 0 < d) (hf : 0 < f) (hk : 0 < k)
    {α β c : ℝ} (hv : ∀ a ∈ (Pp.cutR X1 X2 H d f k hX hd hf hk).L,
      α * (a.1.1 : ℝ) + β * (a.1.2 : ℝ) ≤ c) :
    ∀ q ∈ (Pp.cutR X1 X2 H d f k hX hd hf hk).set, α * q 0 + β * q 1 ≤ c :=
  vl_half _ hv

include h ho hc in
/-- **The right triangle and the cell `cc − 1` of the top row** are separated by the seam
`XT cc`. -/
theorem dj_triR_a (hP : L.POK) (c : Fin L.nC) :
    Disjoint (interior (CS D hg (L.cc c - 1) (L.N - 1) (by have := h.ccN c; omega)
        (by have := h.N6; omega)))
      (interior (Shift (L.cutRO hP c).set (D.tp (.triR c)))) := by
  have hc4 := h.cc4 c
  have hX := X_top h ho hc
  have hx0 := hc.tRx c
  refine disj_lin 1 0 (L.XTq (L.cc c) : ℝ) (Or.inl one_ne_zero) (fun p hp => ?_) (fun p hp => ?_)
  · obtain ⟨-, bb, -⟩ := PCellG'.box (hg (L.cc c - 1) (L.N - 1) (by have := h.ccN c; omega)
      (by have := h.N6; omega)) (cs_q hg hp)
    rw [xR_of (fun e => by have := h.ccN c; omega), show L.cc c - 1 + 1 = L.cc c by omega] at bb
    simp only [cons_val_zero] at bb
    rw [hX] at bb
    have : (L.XTq (L.cc c) : ℝ) = (L.Xq (L.N - 1) (L.cc c) : ℝ) := rfl
    linarith
  · have hv := cut_rows hp (α := -1) (β := 0) (c := -(L.XTq (L.cc c) : ℝ))
      (cutR_half _ _ _ _ _ _ _ _ _ _ (fun a ha => by
        simp only [Pp.cutR, List.mem_cons, List.not_mem_nil, or_false] at ha
        have gR := (Rat.cast_lt (K := ℝ)).2 (hP.gapR c)
        obtain ⟨d0, -, f0, -⟩ := cutR_bd h c
        have : (0 : ℝ) < (L.odR c : ℝ) / L.fR c := by exact_mod_cast f0
        have e : L.dRq c = L.odR c := rfl
        rcases ha with rfl | rfl | rfl | rfl <;> simp only [e] <;> push_cast <;> linarith))
    simp only [tp] at hv
    linarith

include h ho hc in
/-- **The right triangle and the cell `cc` of the top row** are separated by the inner cut. -/
theorem dj_triR_b (hP : L.POK) (c : Fin L.nC) :
    Disjoint (interior (CS D hg (L.cc c) (L.N - 1) (by have := h.ccN c; omega)
        (by have := h.N6; omega)))
      (interior (Shift (L.cutRO hP c).set (D.tp (.triR c)))) := by
  have hc4 := h.cc4 c
  have hcN := h.ccN c
  have hN1 : L.N - 1 + 1 = L.N := by omega
  have gap := (Rat.cast_lt (K := ℝ)).2 (hP.gapR c)
  have hsl : (L.ocell true (L.cc c) (L.N - 1)).slant = some (false, L.N - L.odR c) := by
    have e : (L.ocell true (L.cc c) (L.N - 1)).slant =
        match L.oCut (L.cc c + 1) with
        | some c => some (true, L.N - L.odL c)
        | none => (L.oCut (L.cc c)).map fun c => (false, L.N - L.odR c) := by
      simp only [ocell]; rw [if_pos hN1]; rfl
    rw [e, no_cut_near h (c := c) (by omega) (by omega) (by omega), h.oCut_eq c]; rfl
  have hxR : (L.ocell true (L.cc c) (L.N - 1)).xR = L.XTq (L.cc c + 1) := by
    rw [xR_of (fun e => by omega)]; rfl
  have hxL : (L.ocell true (L.cc c) (L.N - 1)).xL = L.XTq (L.cc c) := by
    rw [xL_of (fun e => by omega)]; rfl
  have hyT : (L.ocell true (L.cc c) (L.N - 1)).yT = L.N := by rw [ocell_yT, hN1, h.Yq_N]
  have hX := X_top h ho hc
  have ht := (hc.triR c).1
  set X1 : ℝ := (L.XTq (L.cc c) : ℝ)
  set X2 : ℝ := (L.XTq (L.cc c + 1) : ℝ)
  set g : ℝ := (L.gR c : ℝ)
  have hd : (L.odR c : ℝ) = g * (X2 - X1) := by simp only [odR, g, X1, X2]; push_cast; ring
  refine disj_lin g 1 (L.N + g * X1 + D.V (L.N - 1) (L.cc c))
    (Or.inr one_ne_zero) (fun p hp => ?_) (fun p hp => ?_)
  · have hq := cs_q hg hp
    have := PCellG'.slant_false_line (hg (L.cc c) (L.N - 1) (by omega) (by omega)) hq hsl
      (M := g) (A := X2 - X1) (by linarith)
      (by rw [hxR, hxL])
      (by rw [hyT]; push_cast; rw [hd]; ring)
    rw [hxL, hyT, hX] at this
    simp only [cons_val_zero, cons_val_one] at this
    push_cast at this
    linarith
  · have g0 : (0 : ℝ) ≤ g := by
      have := (Rat.cast_le (K := ℝ)).2 ((h.wg.trans (h.gR c).1))
      have := (Rat.cast_lt (K := ℝ)).2 h.wm0; push_cast at this; simp only [g]; linarith
    have f0 : (0 : ℝ) < L.fR c := by
      have := (Rat.cast_le (K := ℝ)).2 (h.fR c).1; push_cast at this; linarith
    obtain ⟨d0, -, -, -⟩ := cutR_bd h c
    have d0' : (0 : ℝ) < L.odR c := by exact_mod_cast d0
    have hv := cut_rows hp (α := -g) (β := -1) (c := -(L.N + g * X1))
      (cutR_half _ _ _ _ _ _ _ _ _ _ (fun a ha => by
        simp only [Pp.cutR, List.mem_cons, List.not_mem_nil, or_false] at ha
        have k0 := (Rat.cast_lt (K := ℝ)).2 (hP.hcut0 c)
        push_cast at k0
        have e : L.dRq c = L.odR c := rfl
        have q0 : (0 : ℝ) ≤ (L.odR c : ℝ) / L.fR c := by positivity
        have q1 := mul_nonneg g0 q0
        rcases ha with rfl | rfl | rfl | rfl <;> simp only [e] <;> push_cast <;>
          nlinarith [hd]))
    simp only [tp] at hv
    linarith

include h ho hc in
/-- **The right triangle and the cell `cc + 1` of the top row** are separated by the outer
cut. -/
theorem dj_triR_c (hP : L.POK) (c : Fin L.nC) :
    Disjoint (interior (CS D hg (L.cc c + 1) (L.N - 1) (by have := h.ccN c; omega)
        (by have := h.N6; omega)))
      (interior (Shift (L.cutRO hP c).set (D.tp (.triR c)))) := by
  have hc4 := h.cc4 c
  have hcN := h.ccN c
  have hN1 : L.N - 1 + 1 = L.N := by omega
  obtain ⟨d0, -, -, -⟩ := cutR_bd h c
  have f0 : (0 : ℝ) < L.fR c := by
    have := (Rat.cast_le (K := ℝ)).2 (h.fR c).1; push_cast at this; linarith
  have d0' : (0 : ℝ) < L.odR c := by exact_mod_cast d0
  have hnw : (L.ocell true (L.cc c + 1) (L.N - 1)).nw =
      some (L.XTq (L.cc c + 1) + L.odR c / L.fR c, L.N - L.odR c) := by
    have e : (L.ocell true (L.cc c + 1) (L.N - 1)).nw = (L.oCut1 (L.cc c + 1)).map fun c' =>
        (L.XTq (L.cc c' + 1) + L.odR c' / L.fR c', L.N - L.odR c') := by
      simp only [ocell]; rw [if_neg (by omega), if_pos hN1]
    rw [e, h.oCut1_eq c]; rfl
  have hro : (L.ocell true (L.cc c + 1) (L.N - 1)).roof = none := by
    rcases oroof (L := L) (out := true) (s := L.cc c + 1) (r := L.N - 1) with hn | ⟨t, -, -, ht, -⟩
    · exact hn
    · exact absurd rfl (ho.tipC _ t c ht).2.2.2
  have hsl : (L.ocell true (L.cc c + 1) (L.N - 1)).slant = none := by
    have e : (L.ocell true (L.cc c + 1) (L.N - 1)).slant =
        match L.oCut (L.cc c + 1 + 1) with
        | some c => some (true, L.N - L.odL c)
        | none => (L.oCut (L.cc c + 1)).map fun c => (false, L.N - L.odR c) := by
      simp only [ocell]; rw [if_pos hN1]; rfl
    rw [e, no_cut_near h (c := c) (by omega) (by omega) (by omega),
      no_cut_near h (c := c) (by omega) (by omega) (by omega)]
    rfl
  have hxL : (L.ocell true (L.cc c + 1) (L.N - 1)).xL = L.XTq (L.cc c + 1) := by
    rw [xL_of (fun e => by omega)]; rfl
  have hyT : (L.ocell true (L.cc c + 1) (L.N - 1)).yT = L.N := by rw [ocell_yT, hN1, h.Yq_N]
  have hX := X_top h ho hc
  have ht := (hc.triR c).2
  set X2 : ℝ := (L.XTq (L.cc c + 1) : ℝ)
  set dd : ℝ := (L.odR c : ℝ)
  refine disj_lin (-(L.fR c : ℝ)) 1 (L.N - L.fR c * X2 - dd + D.V (L.N - 1) (L.cc c + 1))
    (Or.inr one_ne_zero) (fun p hp => ?_) (fun p hp => ?_)
  · have hq := cs_q hg hp
    have := PCellG'.nw_line (hg (L.cc c + 1) (L.N - 1) (by omega) (by omega)) hq hro hsl hnw
      (M := (L.fR c : ℝ)) (A := dd / L.fR c) (div_pos d0' f0)
      (by rw [hxL]; push_cast; ring)
      (by rw [hyT]; push_cast; field_simp; ring)
    rw [hyT, hX] at this
    simp only [cons_val_zero, cons_val_one] at this
    push_cast at this
    have e : (L.fR c : ℝ) * (X2 + dd / L.fR c) = L.fR c * X2 + dd := by field_simp
    linarith
  · have hv := cut_rows hp (α := (L.fR c : ℝ)) (β := -1) (c := -(L.N - L.fR c * X2 - dd))
      (cutR_half _ _ _ _ _ _ _ _ _ _ (fun a ha => by
        simp only [Pp.cutR, List.mem_cons, List.not_mem_nil, or_false] at ha
        have gR := (Rat.cast_lt (K := ℝ)).2 (hP.gapR c)
        have k0 := (Rat.cast_lt (K := ℝ)).2 (hP.hcut0 c)
        push_cast at k0
        have e : L.dRq c = L.odR c := rfl
        rcases ha with rfl | rfl | rfl | rfl <;> simp only [e, X2, dd] <;> push_cast <;>
          field_simp <;> nlinarith))
    simp only [tp] at hv
    linarith

include h hc in
/-- **The two triangles of a cut** are separated by the seam `XT cc`. -/
theorem dj_tri_LR (hP : L.POK) (c : Fin L.nC) :
    Disjoint (interior (Shift (L.cutLO hP c).set (D.tp (.triL c))))
      (interior (Shift (L.cutRO hP c).set (D.tp (.triR c)))) := by
  have hx0 := hc.tLx c
  have hx1 := hc.tRx c
  refine disj_lin 1 0 (L.XTq (L.cc c) : ℝ) (Or.inl one_ne_zero) (fun p hp => ?_) (fun p hp => ?_)
  · have hv := cut_rows hp (α := 1) (β := 0) (c := (L.XTq (L.cc c) : ℝ))
      (cutL_half _ _ _ _ _ _ _ _ _ _ (fun a ha => by
        simp only [Pp.cutL, List.mem_cons, List.not_mem_nil, or_false] at ha
        have gL := (Rat.cast_lt (K := ℝ)).2 (hP.gapL c)
        obtain ⟨d0, -, f0, -⟩ := cutL_bd h c
        have : (0 : ℝ) < (L.odL c : ℝ) / L.fL c := by exact_mod_cast f0
        have e : L.dLq c = L.odL c := rfl
        rcases ha with rfl | rfl | rfl | rfl <;> simp only [e] <;> push_cast <;> linarith))
    simp only [tp] at hv
    linarith
  · have hv := cut_rows hp (α := -1) (β := 0) (c := -(L.XTq (L.cc c) : ℝ))
      (cutR_half _ _ _ _ _ _ _ _ _ _ (fun a ha => by
        simp only [Pp.cutR, List.mem_cons, List.not_mem_nil, or_false] at ha
        have gR := (Rat.cast_lt (K := ℝ)).2 (hP.gapR c)
        obtain ⟨d0, -, f0, -⟩ := cutR_bd h c
        have : (0 : ℝ) < (L.odR c : ℝ) / L.fR c := by exact_mod_cast f0
        have e : L.dRq c = L.odR c := rfl
        rcases ha with rfl | rfl | rfl | rfl <;> simp only [e] <;> push_cast <;> linarith))
    simp only [tp] at hv
    linarith

/-! ## Pairs of placed pieces of the upper pocket -/

theorem bxc_bd {s r : ℕ} (hs : s < L.N) (hrN : r < L.N) :
    (s : ℝ) - 1 / 50 ≤ (bxc L s r).1 ∧ (bxc L s r).2.1 ≤ s + 1 + 1 / 50 ∧
    (r : ℝ) - 1 / 10 ≤ (bxc L s r).2.2.1 ∧ (bxc L s r).2.2.2 ≤ r + 1 + 1 / 25 ∧
    0 ≤ (bxc L s r).1 ∧ (bxc L s r).2.1 ≤ L.N ∧ 0 ≤ (bxc L s r).2.2.1 ∧
    (bxc L s r).2.2.2 ≤ L.N + 1 / 25 := by
  have s0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have r0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  simp only [bxc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> split_ifs with e <;>
    first
    | linarith
    | (have e' : (s : ℝ) = 0 := by exact_mod_cast e
       linarith)
    | (have e' : (r : ℝ) = 0 := by exact_mod_cast e
       linarith)
    | (have e' : (s : ℝ) + 1 = L.N := by exact_mod_cast e
       linarith)
    | (have e' : (r : ℝ) + 1 = L.N := by exact_mod_cast e
       linarith)
    | (have e' : (s : ℝ) + 2 ≤ L.N := by exact_mod_cast (by omega : s + 2 ≤ L.N)
       linarith)
    | (have e' : (r : ℝ) + 2 ≤ L.N := by exact_mod_cast (by omega : r + 2 ≤ L.N)
       linarith)
    | (have e' : (1 : ℝ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
       linarith)
    | (have e' : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
       linarith)

include h ho hc in
theorem cs_bx (hP : L.POK) {s r : ℕ} (hs : s < L.N) (hrN : r < L.N) :
    ∀ p ∈ CS D hg s r hs hrN, InB (bxc L s r) p := by
  intro p hp
  have := bx_cell' h ho hc hP hs hrN (hg s r hs hrN) (cs_q hg hp)
  have e : (![(![p 0 - D.X r, p 1 - D.V r s] : P) 0 + D.X r,
      (![p 0 - D.X r, p 1 - D.V r s] : P) 1 + D.V r s] : P) = p := by
    funext i; fin_cases i <;> simp
  rw [e] at this; exact this

include h ho hc in
/-- **Two cells** have disjoint interiors. -/
theorem dj_cells (hP : L.POK) {s r s' r' : ℕ} (hs : s < L.N) (hrN : r < L.N) (hs' : s' < L.N)
    (hr' : r' < L.N) (hne : s ≠ s' ∨ r ≠ r') :
    Disjoint (interior (CS D hg s r hs hrN)) (interior (CS D hg s' r' hs' hr')) := by
  have A := cs_bx h ho hc hg hP hs hrN
  have B := cs_bx h ho hc hg hP hs' hr'
  have a := bxc_bd (L := L) hs hrN
  have b := bxc_bd (L := L) hs' hr'
  have cs : ∀ m n : ℕ, m + 2 ≤ n → (m : ℝ) + 2 ≤ n := fun m n e => by exact_mod_cast e
  rcases le_or_gt (s + 2) s' with e | e
  · exact disj_box A B (Or.inl (by have := cs _ _ e; linarith))
  rcases le_or_gt (s' + 2) s with e' | e'
  · exact disj_box A B (Or.inr (Or.inl (by have := cs _ _ e'; linarith)))
  rcases le_or_gt (r + 2) r' with f | f
  · exact disj_box A B (Or.inr (Or.inr (Or.inl (by have := cs _ _ f; linarith))))
  rcases le_or_gt (r' + 2) r with f' | f'
  · exact disj_box A B (Or.inr (Or.inr (Or.inr (by have := cs _ _ f'; linarith))))
  -- neighbours
  rcases Nat.lt_trichotomy s s' with g1 | g1 | g1 <;>
    rcases Nat.lt_trichotomy r r' with g2 | g2 | g2
  · obtain rfl : s' = s + 1 := by omega
    obtain rfl : r' = r + 1 := by omega
    exact dj_diag h ho hc hg hs' hr'
  · obtain rfl : s' = s + 1 := by omega
    subst g2
    exact dj_row hg hs' hrN
  · obtain rfl : s' = s + 1 := by omega
    obtain rfl : r = r' + 1 := by omega
    exact dj_anti h hc hg hs' hrN
  · subst g1
    obtain rfl : r' = r + 1 := by omega
    exact dj_col hc hg hs hr'
  · subst g1; subst g2; omega
  · subst g1
    obtain rfl : r = r' + 1 := by omega
    exact (dj_col hc hg hs hrN).symm
  · obtain rfl : s = s' + 1 := by omega
    obtain rfl : r' = r + 1 := by omega
    exact (dj_anti h hc hg hs hr').symm
  · obtain rfl : s = s' + 1 := by omega
    subst g2
    exact (dj_row hg hs hrN).symm
  · obtain rfl : s = s' + 1 := by omega
    obtain rfl : r = r' + 1 := by omega
    exact (dj_diag h ho hc hg hs hrN).symm

theorem cast_le2 {m n : ℕ} (e : m + 2 ≤ n) : (m : ℝ) + 2 ≤ n := by exact_mod_cast e
theorem cast_le1 {m n : ℕ} (e : m + 1 ≤ n) : (m : ℝ) + 1 ≤ n := by exact_mod_cast e

include h ho hc in
theorem dj_cell_ancL (hP : L.POK) {s r : ℕ} (hs : s < L.N) (hrN : r < L.N) (i : Fin L.nA) :
    Disjoint (interior (CS D hg s r hs hrN))
      (interior (Shift (L.ancLV hP i).set (D.tp (.ancL i)))) := by
  have A := cs_bx h ho hc hg hP hs hrN
  have B := bx_ancL h ho hc 0 hP i
  have a := bxc_bd (L := L) hs hrN
  have a3 := h.ar3 i
  rcases Nat.eq_zero_or_pos s with rfl | s1
  · by_cases e1 : r = L.ar i
    · subst e1; exact (dj_ancL_up h ho hg hP i).symm
    by_cases e2 : r = L.ar i - 1
    · subst e2; exact dj_ancL_lo h ho hc hg hP i
    rcases lt_or_gt_of_ne e1 with lt | gt
    · have := cast_le2 (show r + 2 ≤ L.ar i by omega)
      exact disj_box A B (Or.inr (Or.inr (Or.inl (by simp only [bx]; linarith))))
    · have := cast_le1 (show L.ar i + 1 ≤ r by omega)
      exact disj_box A B (Or.inr (Or.inr (Or.inr (by simp only [bx]; linarith))))
  · have := cast_le1 (show 0 + 1 ≤ s by omega)
    exact disj_box A B (Or.inr (Or.inl (by simp only [bx]; push_cast at this; linarith)))

include h ho hc in
theorem dj_cell_ancR (hP : L.POK) {s r : ℕ} (hs : s < L.N) (hrN : r < L.N) (i : Fin L.nA) :
    Disjoint (interior (CS D hg s r hs hrN))
      (interior (Shift (L.ancRV hP i).set (D.tp (.ancR i)))) := by
  have A := cs_bx h ho hc hg hP hs hrN
  have B := bx_ancR h ho hc 0 hP i
  have a := bxc_bd (L := L) hs hrN
  have a3 := h.ar3 i
  by_cases e0 : s = L.N - 1
  · subst e0
    by_cases e1 : r = L.ar i
    · subst e1; exact (dj_ancR_up h ho hg hP i).symm
    by_cases e2 : r = L.ar i - 1
    · subst e2; exact dj_ancR_lo h ho hc hg hP i
    rcases lt_or_gt_of_ne e1 with lt | gt
    · have := cast_le2 (show r + 2 ≤ L.ar i by omega)
      exact disj_box A B (Or.inr (Or.inr (Or.inl (by simp only [bx]; linarith))))
    · have := cast_le1 (show L.ar i + 1 ≤ r by omega)
      exact disj_box A B (Or.inr (Or.inr (Or.inr (by simp only [bx]; linarith))))
  · have := cast_le2 (show s + 2 ≤ L.N by omega)
    exact disj_box A B (Or.inl (by simp only [bx]; linarith))

include h ho hc in
theorem dj_cell_plug (hP : L.POK) {s r : ℕ} (hs : s < L.N) (hrN : r < L.N) (b : Fin L.nB)
    (e : Fin 2) :
    Disjoint (interior (CS D hg s r hs hrN))
      (interior (Shift (if tall b e then L.plugT hP b e else L.plugS hP b e).set
        (D.tp (.plug b e)))) := by
  have A := cs_bx h ho hc hg hP hs hrN
  have B := bx_plug h hc 0 hP b e
  have a := bxc_bd (L := L) hs hrN
  rcases Nat.eq_zero_or_pos r with rfl | r1
  · by_cases e1 : s = L.sc b e
    · subst e1; exact (dj_plug_l h ho hc hg hP b e).symm
    by_cases e2 : s = L.sc b e + 1
    · subst e2; exact (dj_plug_r h ho hc hg hP b e).symm
    rcases lt_or_gt_of_ne e1 with lt | gt
    · have := cast_le1 (show s + 1 ≤ L.sc b e by omega)
      exact disj_box A B (Or.inl (by simp only [bx]; linarith))
    · have := cast_le2 (show L.sc b e + 2 ≤ s by omega)
      exact disj_box A B (Or.inr (Or.inl (by simp only [bx]; linarith)))
  · have := cast_le1 (show 0 + 1 ≤ r by omega)
    exact disj_box A B (Or.inr (Or.inr (Or.inr (by simp only [bx]; push_cast at this; linarith))))

include h ho hc in
theorem dj_cell_triL (hP : L.POK) {s r : ℕ} (hs : s < L.N) (hrN : r < L.N) (c : Fin L.nC) :
    Disjoint (interior (CS D hg s r hs hrN))
      (interior (Shift (L.cutLO hP c).set (D.tp (.triL c)))) := by
  have A := cs_bx h ho hc hg hP hs hrN
  have B := bx_triL h hc 0 hP c
  have a := bxc_bd (L := L) hs hrN
  have hc4 := h.cc4 c
  by_cases e0 : r = L.N - 1
  · subst e0
    by_cases e1 : s = L.cc c - 2
    · subst e1; exact dj_triL_a h ho hc hg hP c
    by_cases e2 : s = L.cc c - 1
    · subst e2; exact dj_triL_b h ho hc hg hP c
    by_cases e3 : s = L.cc c
    · subst e3; exact (dj_triL_c h ho hc hg hP c).symm
    rcases lt_or_gt_of_ne e3 with lt | gt
    · have := cast_le2 (show s + 2 ≤ L.cc c - 1 by omega)
      have e4 : ((L.cc c - 1 : ℕ) : ℝ) = L.cc c - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [e4] at this
      exact disj_box A B (Or.inl (by simp only [bx]; linarith))
    · have := cast_le1 (show L.cc c + 1 ≤ s by omega)
      exact disj_box A B (Or.inr (Or.inl (by simp only [bx]; linarith)))
  · have := cast_le2 (show r + 2 ≤ L.N by omega)
    exact disj_box A B (Or.inr (Or.inr (Or.inl (by simp only [bx]; linarith))))

include h ho hc in
theorem dj_cell_triR (hP : L.POK) {s r : ℕ} (hs : s < L.N) (hrN : r < L.N) (c : Fin L.nC) :
    Disjoint (interior (CS D hg s r hs hrN))
      (interior (Shift (L.cutRO hP c).set (D.tp (.triR c)))) := by
  have A := cs_bx h ho hc hg hP hs hrN
  have B := bx_triR h hc 0 hP c
  have a := bxc_bd (L := L) hs hrN
  have hc4 := h.cc4 c
  by_cases e0 : r = L.N - 1
  · subst e0
    by_cases e1 : s = L.cc c - 1
    · subst e1; exact dj_triR_a h ho hc hg hP c
    by_cases e2 : s = L.cc c
    · subst e2; exact dj_triR_b h ho hc hg hP c
    by_cases e3 : s = L.cc c + 1
    · subst e3; exact dj_triR_c h ho hc hg hP c
    rcases lt_or_gt_of_ne e1 with lt | gt
    · have := cast_le2 (show s + 2 ≤ L.cc c by omega)
      exact disj_box A B (Or.inl (by simp only [bx]; linarith))
    · have := cast_le2 (show L.cc c + 2 ≤ s by omega)
      exact disj_box A B (Or.inr (Or.inl (by simp only [bx]; linarith)))
  · have := cast_le2 (show r + 2 ≤ L.N by omega)
    exact disj_box A B (Or.inr (Or.inr (Or.inl (by simp only [bx]; linarith))))

theorem cell_ne {k k' : Cell L.pt.g.D} (hne : k ≠ k') :
    (k 0 : ℕ) ≠ k' 0 ∨ (k 1 : ℕ) ≠ k' 1 := by
  by_cases h0 : (k 0 : ℕ) = k' 0
  · right
    intro h1
    apply hne
    funext c
    fin_cases c
    · exact Fin.ext h0
    · exact Fin.ext h1
  · left; exact h0

include h in
theorem bx_x0 (hr : ℚ) (k : PPc L.pt) : 0 ≤ (bx L hr k).1 := by
  have hN : (6 : ℝ) ≤ L.N := by exact_mod_cast h.N6
  cases k with
  | fLow => simp [bx]
  | fRight => simp [bx]
  | cell c => exact (bxc_bd (L := L) (c 0).isLt (c 1).isLt).2.2.2.2.1
  | ancL i => simp [bx]
  | ancR i => simp [bx]; linarith
  | plug b e =>
    have : (0 : ℝ) ≤ L.sc b e := Nat.cast_nonneg _
    simp [bx]; linarith
  | triL c =>
    have : (4 : ℝ) ≤ L.cc c := by exact_mod_cast h.cc4 c
    simp [bx]; linarith
  | triR c =>
    have : (4 : ℝ) ≤ L.cc c := by exact_mod_cast h.cc4 c
    simp [bx]; linarith

include h ho in
theorem bx_xN (hr : ℚ) {k : PPc L.pt} (hk : k ≠ .fRight) : (bx L hr k).2.1 ≤ L.N := by
  have hN : (6 : ℝ) ≤ L.N := by exact_mod_cast h.N6
  cases k with
  | fLow => simp [bx]
  | fRight => exact absurd rfl hk
  | cell c => exact (bxc_bd (L := L) (c 0).isLt (c 1).isLt).2.2.2.2.2.1
  | ancL i => simp [bx]; linarith
  | ancR i => simp [bx]
  | plug b e =>
    have : (L.sc b e : ℝ) + 2 ≤ L.N := cast_le2 (by have := ho.scN b e; omega)
    simp [bx]; linarith
  | triL c =>
    have : (L.cc c : ℝ) + 2 ≤ L.N := cast_le2 (h.ccN c)
    simp [bx]; linarith
  | triR c =>
    have : (L.cc c : ℝ) + 2 ≤ L.N := cast_le2 (h.ccN c)
    simp [bx]; linarith

include h in
theorem bx_y0 (hr : ℚ) {k : PPc L.pt} (hk : k ≠ .fLow) : 0 ≤ (bx L hr k).2.2.1 := by
  have hN : (6 : ℝ) ≤ L.N := by exact_mod_cast h.N6
  cases k with
  | fLow => exact absurd rfl hk
  | fRight => simp [bx]
  | cell c => exact (bxc_bd (L := L) (c 0).isLt (c 1).isLt).2.2.2.2.2.2.1
  | ancL i =>
    have : (3 : ℝ) ≤ L.ar i := by exact_mod_cast h.ar3 i
    simp [bx]; linarith
  | ancR i =>
    have : (3 : ℝ) ≤ L.ar i := by exact_mod_cast h.ar3 i
    simp [bx]; linarith
  | plug b e => simp [bx]
  | triL c => simp [bx]; linarith
  | triR c => simp [bx]; linarith

include h in
theorem bx_yL (hr : ℚ) (k : PPc L.pt) : -(12 * (L.N : ℝ) / 5) ≤ (bx L hr k).2.2.1 := by
  by_cases hk : k = .fLow
  · subst hk; simp [bx]
  · have hN : (0 : ℝ) ≤ L.N := Nat.cast_nonneg _
    have := bx_y0 h hr hk
    linarith

include h hc in
theorem dj_triL_triR (hP : L.POK) (c c' : Fin L.nC) :
    Disjoint (interior (Shift (L.cutLO hP c).set (D.tp (.triL c))))
      (interior (Shift (L.cutRO hP c').set (D.tp (.triR c')))) := by
  by_cases e : c = c'
  · subst e; exact dj_tri_LR h hc hP c
  · have A := bx_triL h hc 0 hP c
    have B := bx_triR h hc 0 hP c'
    rcases h.sepc c c' e with h1 | h1
    · have : (L.cc c : ℝ) + 4 ≤ L.cc c' := by exact_mod_cast h1
      exact disj_box A B (Or.inl (by simp only [bx]; linarith))
    · have : (L.cc c' : ℝ) + 4 ≤ L.cc c := by exact_mod_cast h1
      exact disj_box A B (Or.inr (Or.inl (by simp only [bx]; linarith)))

include h ho hc in
/-- **Any two distinct placed pieces of the upper pocket** have disjoint interiors. -/
theorem dj_pp (hP : L.POK) (hr : ℚ) (hr0 : 0 < hr) {k k' : PPc L.pt} (hne : k ≠ k') :
    Disjoint (interior (Shift (L.pcV hP tall hr hr0 hg k).set (D.tp k)))
      (interior (Shift (L.pcV hP tall hr hr0 hg k').set (D.tp k'))) := by
  have hN : (6 : ℝ) ≤ L.N := by exact_mod_cast h.N6
  by_cases hL : k = .fLow
  · subst hL
    exact disj_box (mem_bx h ho hc hr hP hr0 hg .fLow) (mem_bx h ho hc hr hP hr0 hg k')
      (Or.inr (Or.inr (Or.inl (by simpa [bx] using bx_y0 h hr hne.symm))))
  by_cases hL' : k' = .fLow
  · subst hL'
    exact disj_box (mem_bx h ho hc hr hP hr0 hg k) (mem_bx h ho hc hr hP hr0 hg .fLow)
      (Or.inr (Or.inr (Or.inr (by simpa [bx] using bx_y0 h hr hL))))
  by_cases hR : k = .fRight
  · subst hR
    exact disj_box (mem_bx h ho hc hr hP hr0 hg .fRight) (mem_bx h ho hc hr hP hr0 hg k')
      (Or.inr (Or.inl (by simpa [bx] using bx_xN h ho hr hne.symm)))
  by_cases hR' : k' = .fRight
  · subst hR'
    exact disj_box (mem_bx h ho hc hr hP hr0 hg k) (mem_bx h ho hc hr hP hr0 hg .fRight)
      (Or.inl (by simpa [bx] using bx_xN h ho hr hR))
  cases k with
  | fLow => exact absurd rfl hL
  | fRight => exact absurd rfl hR
  | cell c =>
    cases k' with
    | fLow => exact absurd rfl hL'
    | fRight => exact absurd rfl hR'
    | cell c' =>
      exact dj_cells h ho hc hg hP (c 0).isLt (c 1).isLt (c' 0).isLt (c' 1).isLt
        (cell_ne (fun e => hne (congrArg PPc.cell e)))
    | ancL i => exact dj_cell_ancL h ho hc hg hP (c 0).isLt (c 1).isLt i
    | ancR i => exact dj_cell_ancR h ho hc hg hP (c 0).isLt (c 1).isLt i
    | plug b e => exact dj_cell_plug h ho hc hg hP (c 0).isLt (c 1).isLt b e
    | triL d => exact dj_cell_triL h ho hc hg hP (c 0).isLt (c 1).isLt d
    | triR d => exact dj_cell_triR h ho hc hg hP (c 0).isLt (c 1).isLt d
  | ancL i =>
    cases k' with
    | fLow => exact absurd rfl hL'
    | fRight => exact absurd rfl hR'
    | cell c => exact (dj_cell_ancL h ho hc hg hP (c 0).isLt (c 1).isLt i).symm
    | ancL i' =>
      have hi : i ≠ i' := fun e => hne (congrArg PPc.ancL e)
      rcases h.sepa i i' hi with h1 | h1
      · have : (L.ar i : ℝ) + 2 ≤ L.ar i' := cast_le2 h1
        exact disj_box (mem_bx h ho hc hr hP hr0 hg (.ancL i))
          (mem_bx h ho hc hr hP hr0 hg (.ancL i')) (Or.inr (Or.inr (Or.inl (by simp [bx]; linarith))))
      · have : (L.ar i' : ℝ) + 2 ≤ L.ar i := cast_le2 h1
        exact disj_box (mem_bx h ho hc hr hP hr0 hg (.ancL i))
          (mem_bx h ho hc hr hP hr0 hg (.ancL i')) (Or.inr (Or.inr (Or.inr (by simp [bx]; linarith))))
    | ancR i' =>
      exact disj_box (mem_bx h ho hc hr hP hr0 hg (.ancL i))
        (mem_bx h ho hc hr hP hr0 hg (.ancR i')) (Or.inl (by simp [bx]; linarith))
    | plug b e =>
      have : (3 : ℝ) ≤ L.ar i := by exact_mod_cast h.ar3 i
      exact disj_box (mem_bx h ho hc hr hP hr0 hg (.ancL i))
        (mem_bx h ho hc hr hP hr0 hg (.plug b e)) (Or.inr (Or.inr (Or.inr (by simp [bx]; linarith))))
    | triL c =>
      have : (L.ar i : ℝ) + 2 ≤ L.N := cast_le2 (h.arN i)
      exact disj_box (mem_bx h ho hc hr hP hr0 hg (.ancL i))
        (mem_bx h ho hc hr hP hr0 hg (.triL c)) (Or.inr (Or.inr (Or.inl (by simp [bx]; linarith))))
    | triR c =>
      have : (L.ar i : ℝ) + 2 ≤ L.N := cast_le2 (h.arN i)
      exact disj_box (mem_bx h ho hc hr hP hr0 hg (.ancL i))
        (mem_bx h ho hc hr hP hr0 hg (.triR c)) (Or.inr (Or.inr (Or.inl (by simp [bx]; linarith))))
  | ancR i =>
    cases k' with
    | fLow => exact absurd rfl hL'
    | fRight => exact absurd rfl hR'
    | cell c => exact (dj_cell_ancR h ho hc hg hP (c 0).isLt (c 1).isLt i).symm
    | ancL i' =>
      exact disj_box (mem_bx h ho hc hr hP hr0 hg (.ancR i))
        (mem_bx h ho hc hr hP hr0 hg (.ancL i')) (Or.inr (Or.inl (by simp [bx]; linarith)))
    | ancR i' =>
      have hi : i ≠ i' := fun e => hne (congrArg PPc.ancR e)
      rcases h.sepa i i' hi with h1 | h1
      · have : (L.ar i : ℝ) + 2 ≤ L.ar i' := cast_le2 h1
        exact disj_box (mem_bx h ho hc hr hP hr0 hg (.ancR i))
          (mem_bx h ho hc hr hP hr0 hg (.ancR i')) (Or.inr (Or.inr (Or.inl (by simp [bx]; linarith))))
      · have : (L.ar i' : ℝ) + 2 ≤ L.ar i := cast_le2 h1
        exact disj_box (mem_bx h ho hc hr hP hr0 hg (.ancR i))
          (mem_bx h ho hc hr hP hr0 hg (.ancR i')) (Or.inr (Or.inr (Or.inr (by simp [bx]; linarith))))
    | plug b e =>
      have : (3 : ℝ) ≤ L.ar i := by exact_mod_cast h.ar3 i
      exact disj_box (mem_bx h ho hc hr hP hr0 hg (.ancR i))
        (mem_bx h ho hc hr hP hr0 hg (.plug b e)) (Or.inr (Or.inr (Or.inr (by simp [bx]; linarith))))
    | triL c =>
      have : (L.ar i : ℝ) + 2 ≤ L.N := cast_le2 (h.arN i)
      exact disj_box (mem_bx h ho hc hr hP hr0 hg (.ancR i))
        (mem_bx h ho hc hr hP hr0 hg (.triL c)) (Or.inr (Or.inr (Or.inl (by simp [bx]; linarith))))
    | triR c =>
      have : (L.ar i : ℝ) + 2 ≤ L.N := cast_le2 (h.arN i)
      exact disj_box (mem_bx h ho hc hr hP hr0 hg (.ancR i))
        (mem_bx h ho hc hr hP hr0 hg (.triR c)) (Or.inr (Or.inr (Or.inl (by simp [bx]; linarith))))
  | plug b e =>
    cases k' with
    | fLow => exact absurd rfl hL'
    | fRight => exact absurd rfl hR'
    | cell c => exact (dj_cell_plug h ho hc hg hP (c 0).isLt (c 1).isLt b e).symm
    | ancL i =>
      have : (3 : ℝ) ≤ L.ar i := by exact_mod_cast h.ar3 i
      exact disj_box (mem_bx h ho hc hr hP hr0 hg (.plug b e))
        (mem_bx h ho hc hr hP hr0 hg (.ancL i)) (Or.inr (Or.inr (Or.inl (by simp [bx]; linarith))))
    | ancR i =>
      have : (3 : ℝ) ≤ L.ar i := by exact_mod_cast h.ar3 i
      exact disj_box (mem_bx h ho hc hr hP hr0 hg (.plug b e))
        (mem_bx h ho hc hr hP hr0 hg (.ancR i)) (Or.inr (Or.inr (Or.inl (by simp [bx]; linarith))))
    | plug b' e' =>
      have hsc : L.sc b e ≠ L.sc b' e' := fun eq => by
        obtain ⟨rfl, rfl⟩ := ho.scI b e b' e' eq
        exact hne rfl
      rcases lt_or_gt_of_ne hsc with h1 | h1
      · have : (L.sc b e : ℝ) + 1 ≤ L.sc b' e' := cast_le1 h1
        exact disj_box (mem_bx h ho hc hr hP hr0 hg (.plug b e))
          (mem_bx h ho hc hr hP hr0 hg (.plug b' e')) (Or.inl (by simp [bx]; linarith))
      · have : (L.sc b' e' : ℝ) + 1 ≤ L.sc b e := cast_le1 h1
        exact disj_box (mem_bx h ho hc hr hP hr0 hg (.plug b e))
          (mem_bx h ho hc hr hP hr0 hg (.plug b' e')) (Or.inr (Or.inl (by simp [bx]; linarith)))
    | triL c =>
      exact disj_box (mem_bx h ho hc hr hP hr0 hg (.plug b e))
        (mem_bx h ho hc hr hP hr0 hg (.triL c)) (Or.inr (Or.inr (Or.inl (by simp [bx]; linarith))))
    | triR c =>
      exact disj_box (mem_bx h ho hc hr hP hr0 hg (.plug b e))
        (mem_bx h ho hc hr hP hr0 hg (.triR c)) (Or.inr (Or.inr (Or.inl (by simp [bx]; linarith))))
  | triL c =>
    cases k' with
    | fLow => exact absurd rfl hL'
    | fRight => exact absurd rfl hR'
    | cell k => exact (dj_cell_triL h ho hc hg hP (k 0).isLt (k 1).isLt c).symm
    | ancL i =>
      have : (L.ar i : ℝ) + 2 ≤ L.N := cast_le2 (h.arN i)
      exact disj_box (mem_bx h ho hc hr hP hr0 hg (.triL c))
        (mem_bx h ho hc hr hP hr0 hg (.ancL i)) (Or.inr (Or.inr (Or.inr (by simp [bx]; linarith))))
    | ancR i =>
      have : (L.ar i : ℝ) + 2 ≤ L.N := cast_le2 (h.arN i)
      exact disj_box (mem_bx h ho hc hr hP hr0 hg (.triL c))
        (mem_bx h ho hc hr hP hr0 hg (.ancR i)) (Or.inr (Or.inr (Or.inr (by simp [bx]; linarith))))
    | plug b e =>
      exact disj_box (mem_bx h ho hc hr hP hr0 hg (.triL c))
        (mem_bx h ho hc hr hP hr0 hg (.plug b e)) (Or.inr (Or.inr (Or.inr (by simp [bx]; linarith))))
    | triL c' =>
      have hc' : c ≠ c' := fun e => hne (congrArg PPc.triL e)
      rcases h.sepc c c' hc' with h1 | h1
      · have : (L.cc c : ℝ) + 4 ≤ L.cc c' := by exact_mod_cast h1
        exact disj_box (mem_bx h ho hc hr hP hr0 hg (.triL c))
          (mem_bx h ho hc hr hP hr0 hg (.triL c')) (Or.inl (by simp [bx]; linarith))
      · have : (L.cc c' : ℝ) + 4 ≤ L.cc c := by exact_mod_cast h1
        exact disj_box (mem_bx h ho hc hr hP hr0 hg (.triL c))
          (mem_bx h ho hc hr hP hr0 hg (.triL c')) (Or.inr (Or.inl (by simp [bx]; linarith)))
    | triR c' => exact dj_triL_triR h hc hP c c'
  | triR c =>
    cases k' with
    | fLow => exact absurd rfl hL'
    | fRight => exact absurd rfl hR'
    | cell k => exact (dj_cell_triR h ho hc hg hP (k 0).isLt (k 1).isLt c).symm
    | ancL i =>
      have : (L.ar i : ℝ) + 2 ≤ L.N := cast_le2 (h.arN i)
      exact disj_box (mem_bx h ho hc hr hP hr0 hg (.triR c))
        (mem_bx h ho hc hr hP hr0 hg (.ancL i)) (Or.inr (Or.inr (Or.inr (by simp [bx]; linarith))))
    | ancR i =>
      have : (L.ar i : ℝ) + 2 ≤ L.N := cast_le2 (h.arN i)
      exact disj_box (mem_bx h ho hc hr hP hr0 hg (.triR c))
        (mem_bx h ho hc hr hP hr0 hg (.ancR i)) (Or.inr (Or.inr (Or.inr (by simp [bx]; linarith))))
    | plug b e =>
      exact disj_box (mem_bx h ho hc hr hP hr0 hg (.triR c))
        (mem_bx h ho hc hr hP hr0 hg (.plug b e)) (Or.inr (Or.inr (Or.inr (by simp [bx]; linarith))))
    | triL c' => exact (dj_triL_triR h hc hP c' c).symm
    | triR c' =>
      have hc' : c ≠ c' := fun e => hne (congrArg PPc.triR e)
      rcases h.sepc c c' hc' with h1 | h1
      · have : (L.cc c : ℝ) + 4 ≤ L.cc c' := by exact_mod_cast h1
        exact disj_box (mem_bx h ho hc hr hP hr0 hg (.triR c))
          (mem_bx h ho hc hr hP hr0 hg (.triR c')) (Or.inl (by simp [bx]; linarith))
      · have : (L.cc c' : ℝ) + 4 ≤ L.cc c := by exact_mod_cast h1
        exact disj_box (mem_bx h ho hc hr hP hr0 hg (.triR c))
          (mem_bx h ho hc hr hP hr0 hg (.triR c')) (Or.inr (Or.inl (by simp [bx]; linarith)))

/-! ## Half-planes of the frames, the lower filler and the upper pocket -/

/-- The left frame lies in `x ≤ 0`. -/
theorem half_fr1 (hP : L.POK) (w : ℚ) (hw : 17 * (L.N : ℚ) < 12 * w) :
    ∀ p ∈ Shift (L.frameV hP w hw).set 0, p 0 ≤ 0 := by
  have hN : (0 : ℝ) < L.N := by exact_mod_cast hP.N0
  have hw' : 17 * (L.N : ℝ) < 12 * w := by exact_mod_cast hw
  intro p hp
  have hv := cut_rows hp (α := 1) (β := 0) (c := 0) (vl_half _ fun a ha => by
    simp only [frameV, Pp.frame, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> push_cast <;> linarith)
  simp only [Pi.zero_apply] at hv
  linarith

/-- The right frame lies in `x ≥ 0`, `12 x − 5 y ≥ 12 N` and `12 x + 5 y ≥ 22 N − 50 w`. -/
theorem half_fr2 (hP : L.POK) (w : ℚ) (hw : 17 * (L.N : ℚ) < 12 * w) :
    ∀ p ∈ Shift (L.frameV hP w hw).set ![(w : ℝ), 0],
      0 ≤ p 0 ∧ 12 * (L.N : ℝ) ≤ 12 * p 0 - 5 * p 1 ∧
      22 * (L.N : ℝ) - 50 * (w : ℝ) ≤ 12 * p 0 + 5 * p 1 := by
  have hN : (0 : ℝ) < L.N := by exact_mod_cast hP.N0
  have hw' : 17 * (L.N : ℝ) < 12 * w := by exact_mod_cast hw
  intro p hp
  refine ⟨?_, ?_, ?_⟩
  · have hv := cut_rows hp (α := -1) (β := 0) (c := (w : ℝ)) (vl_half _ fun a ha => by
      simp only [frameV, Pp.frame, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> push_cast <;> linarith)
    simp only [cons_val_zero, cons_val_one] at hv
    linarith
  · have hv := cut_rows hp (α := -12) (β := 5) (c := 12 * (w : ℝ) - 12 * L.N) (vl_half _ fun a ha => by
      simp only [frameV, Pp.frame, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> push_cast <;> linarith)
    simp only [cons_val_zero, cons_val_one] at hv
    linarith
  · have hv := cut_rows hp (α := -12) (β := -5) (c := 62 * (w : ℝ) - 22 * L.N) (vl_half _ fun a ha => by
      simp only [frameV, Pp.frame, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> push_cast <;> linarith)
    simp only [cons_val_zero, cons_val_one] at hv
    linarith

/-- The lower filler lies in `x ≥ 0`, `12 x + 5 y ≤ 22 N − 50 w` and `y ≤ −12 N / 5`. -/
theorem half_bot (hP : L.POK) (w : ℚ) (hw : 17 * (L.N : ℚ) < 12 * w) (xb hb : ℚ)
    (hx0 : 0 < xb) (hx1 : xb < 17 * (L.N : ℚ) / 12) (hb0 : 0 < hb) :
    ∀ p ∈ Shift (L.lowBV hP w xb hb hx0 hx1 hb0).set 0,
      0 ≤ p 0 ∧ 12 * p 0 + 5 * p 1 ≤ 22 * (L.N : ℝ) - 50 * (w : ℝ) ∧
      p 1 ≤ -(12 * (L.N : ℝ) / 5) := by
  have hN : (0 : ℝ) < L.N := by exact_mod_cast hP.N0
  have hw' : 17 * (L.N : ℝ) < 12 * w := by exact_mod_cast hw
  have hx0' : (0 : ℝ) < xb := by exact_mod_cast hx0
  have hx1' : (xb : ℝ) < 17 * (L.N : ℝ) / 12 := by
    have := (Rat.cast_lt (K := ℝ)).2 hx1; push_cast at this; exact this
  have hb0' : (0 : ℝ) < hb := by exact_mod_cast hb0
  intro p hp
  refine ⟨?_, ?_, ?_⟩
  · have hv := cut_rows hp (α := -1) (β := 0) (c := 0) (vl_half _ fun a ha => by
      simp only [lowBV, Pp.lowB, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> push_cast <;> linarith)
    simp only [Pi.zero_apply] at hv
    linarith
  · have hv := cut_rows hp (α := 12) (β := 5) (c := 22 * (L.N : ℝ) - 50 * w) (vl_half _ fun a ha => by
      simp only [lowBV, Pp.lowB, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> push_cast <;> linarith)
    simp only [Pi.zero_apply] at hv
    linarith
  · have hv := cut_rows hp (α := 0) (β := 1) (c := -(12 * (L.N : ℝ) / 5)) (vl_half _ fun a ha => by
      simp only [lowBV, Pp.lowB, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> push_cast <;> linarith)
    simp only [Pi.zero_apply] at hv
    linarith

include h ho hc in
/-- Every placed piece of the upper pocket lies in `x ≥ 0`, `12 x − 5 y ≤ 12 N` and
`y ≥ −12 N / 5`. -/
theorem half_pc (hP : L.POK) (hr : ℚ) (hr0 : 0 < hr) (k : PPc L.pt) :
    ∀ p ∈ Shift (L.pcV hP tall hr hr0 hg k).set (D.tp k),
      0 ≤ p 0 ∧ 12 * p 0 - 5 * p 1 ≤ 12 * (L.N : ℝ) ∧ -(12 * (L.N : ℝ) / 5) ≤ p 1 := by
  intro p hp
  have hb := mem_bx h ho hc hr hP hr0 hg k p hp
  refine ⟨(bx_x0 h hr k).trans hb.1, ?_, (bx_yL h hr k).trans hb.2.2.1⟩
  by_cases hL : k = .fLow
  · subst hL
    have hN : (0 : ℝ) ≤ L.N := Nat.cast_nonneg _
    have hv := cut_rows hp (α := 12) (β := -5) (c := 12 * (L.N : ℝ)) (vl_half _ fun a ha => by
      simp only [pcV, fLowV, Pp.fLow, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> push_cast <;> linarith)
    simp only [tp, Pi.zero_apply] at hv
    linarith
  by_cases hR : k = .fRight
  · subst hR
    have hN : (0 : ℝ) ≤ L.N := Nat.cast_nonneg _
    have hr0' : (0 : ℝ) < hr := by exact_mod_cast hr0
    have hv := cut_rows hp (α := 12) (β := -5) (c := 12 * (L.N : ℝ)) (vl_half _ fun a ha => by
      simp only [pcV, fRightO, Pp.fRightO, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> push_cast <;> linarith)
    simp only [tp, Pi.zero_apply] at hv
    linarith
  · have h1 := hb.2.1.trans (bx_xN h ho hr hR)
    have h2 := (bx_y0 h hr hL).trans hb.2.2.1
    linarith

/-! ## All pairs of placed output pieces -/

include h ho hc in
/-- **Any two distinct placed output pieces** have disjoint interiors. -/
theorem dj_all (hP : L.POK) (hr : ℚ) (hr0 : 0 < hr) (w : ℚ)
    (hw : 17 * (L.N : ℚ) < 12 * w) (xb hb : ℚ) (hx0 : 0 < xb)
    (hx1 : xb < 17 * (L.N : ℚ) / 12) (hb0 : 0 < hb)
    {a b : LPc L.pt} (hne : a ≠ b) :
    Disjoint (interior (Shift (L.pieceV hP tall hr hr0 w hw xb hb hx0 hx1 hb0 hg a).set (D.tpl w a)))
      (interior (Shift (L.pieceV hP tall hr hr0 w hw xb hb hx0 hx1 hb0 hg b).set (D.tpl w b))) := by
  have h1 := half_fr1 hP w hw
  have h2 := half_fr2 hP w hw
  have hB := half_bot hP w hw xb hb hx0 hx1 hb0
  have hP' := fun k => half_pc h ho hc hg hP hr hr0 k
  cases a <;> cases b
  · exact absurd rfl hne
  · exact disj_lin 1 0 0 (Or.inl one_ne_zero) (fun p hp => by have := h1 p hp; linarith)
      (fun p hp => by have := (h2 p hp).1; linarith)
  · exact disj_lin 1 0 0 (Or.inl one_ne_zero) (fun p hp => by have := h1 p hp; linarith)
      (fun p hp => by have := (hP' _ p hp).1; linarith)
  · exact disj_lin 1 0 0 (Or.inl one_ne_zero) (fun p hp => by have := h1 p hp; linarith)
      (fun p hp => by have := (hB p hp).1; linarith)
  · exact (disj_lin 1 0 0 (Or.inl one_ne_zero) (fun p hp => by have := h1 p hp; linarith)
      (fun p hp => by have := (h2 p hp).1; linarith)).symm
  · exact absurd rfl hne
  · exact (disj_lin 12 (-5) (12 * (L.N : ℝ)) (Or.inl (by norm_num))
      (fun p hp => by have := (hP' _ p hp).2.1; linarith)
      (fun p hp => by have := (h2 p hp).2.1; linarith)).symm
  · exact (disj_lin 12 5 (22 * (L.N : ℝ) - 50 * (w : ℝ)) (Or.inl (by norm_num))
      (fun p hp => by have := (hB p hp).2.1; linarith)
      (fun p hp => by have := (h2 p hp).2.2; linarith)).symm
  · exact (disj_lin 1 0 0 (Or.inl one_ne_zero) (fun p hp => by have := h1 p hp; linarith)
      (fun p hp => by have := (hP' _ p hp).1; linarith)).symm
  · exact disj_lin 12 (-5) (12 * (L.N : ℝ)) (Or.inl (by norm_num))
      (fun p hp => by have := (hP' _ p hp).2.1; linarith)
      (fun p hp => by have := (h2 p hp).2.1; linarith)
  · exact dj_pp h ho hc hg hP hr hr0 (fun e => hne (congrArg LPc.pc e))
  · exact (disj_lin 0 1 (-(12 * (L.N : ℝ) / 5)) (Or.inr one_ne_zero)
      (fun p hp => by have := (hB p hp).2.2; linarith)
      (fun p hp => by have := (hP' _ p hp).2.2; linarith)).symm
  · exact (disj_lin 1 0 0 (Or.inl one_ne_zero) (fun p hp => by have := h1 p hp; linarith)
      (fun p hp => by have := (hB p hp).1; linarith)).symm
  · exact disj_lin 12 5 (22 * (L.N : ℝ) - 50 * (w : ℝ)) (Or.inl (by norm_num))
      (fun p hp => by have := (hB p hp).2.1; linarith)
      (fun p hp => by have := (h2 p hp).2.2; linarith)
  · exact disj_lin 0 1 (-(12 * (L.N : ℝ) / 5)) (Or.inr one_ne_zero)
      (fun p hp => by have := (hB p hp).2.2; linarith)
      (fun p hp => by have := (hP' _ p hp).2.2; linarith)
  · exact absurd rfl hne

end CData

end PLay

end

end Hull.Per
