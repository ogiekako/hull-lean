import Per.CData

/-!
# The bounding boxes of the intended placement (completeness)

Every placed piece of the upper pocket (`CData.tp`, Per/CData.lean) lies in a bounding box
(`CData.bx`, `mem_bx`) when the data satisfy `CPar`.
-/

namespace Hull.Per

open Hull.Cham Hull.Cham.Lay Set Matrix

noncomputable section

namespace PLay

variable {L : PLay}

namespace CData

/-- The bounding box of the cell `(s, r)`. -/
def bxc (L : PLay) (s r : ℕ) : ℝ × ℝ × ℝ × ℝ :=
  (if s = 0 then 0 else (s : ℝ) - 1 / 50,
    if s + 1 = L.N then (L.N : ℝ) else (s : ℝ) + 1 + 1 / 50,
    if r = 0 then 0 else (r : ℝ) - 1 / 10,
    if r + 1 = L.N then (L.N : ℝ) + 1 / 25 else (r : ℝ) + 1 + 1 / 50)

/-- **The bounding boxes** of the pieces of the upper pocket. -/
def bx (L : PLay) (hr : ℚ) : PPc L.pt → ℝ × ℝ × ℝ × ℝ
  | .fLow => (0, L.N, -(12 * (L.N : ℝ) / 5), 0)
  | .fRight => (L.N, 17 * (L.N : ℝ) / 12, 0, (L.N : ℝ) + hr)
  | .cell k => bxc L (k 0) (k 1)
  | .ancL i => (0, 1 / 25, (L.ar i : ℝ) - 1 / 4, (L.ar i : ℝ) + 1 / 4)
  | .ancR i => ((L.N : ℝ) - 1 / 25, L.N, (L.ar i : ℝ) - 1 / 4, (L.ar i : ℝ) + 1 / 4)
  | .plug b e => ((L.sc b e : ℝ) + 1 - 1 / 10, (L.sc b e : ℝ) + 1 + 1 / 50, 0, 1 / 8)
  | .triL c => ((L.cc c : ℝ) - 8 / 5, (L.cc c : ℝ) + 1 / 50, (L.N : ℝ) - 1 / 5,
      (L.N : ℝ) + 1 / 25)
  | .triR c => ((L.cc c : ℝ) - 1 / 50, (L.cc c : ℝ) + 8 / 5, (L.N : ℝ) - 1 / 5,
      (L.N : ℝ) + 1 / 25)


/-! ## Small quantities -/

variable {D : CData L} {η ρ M gm δ wm κ fm : ℚ} (h : L.OK η ρ M gm δ wm κ) (ho : L.OutOK wm fm)
  {tall : Fin L.nB → Fin 2 → Bool} {ξ ν τ : ℝ} (hc : D.CPar tall ξ ν τ wm)

include h ho hc in
theorem small : 0 ≤ ξ ∧ ξ ≤ (L.p : ℝ) ∧ (L.p : ℝ) ≤ 1 / 500 ∧ 0 ≤ ν ∧ ν ≤ 1 / 100 ∧
    0 ≤ τ ∧ τ ≤ 1 / 100 := by
  have h1 := hc.ξp
  have h2 : (L.p : ℝ) ≤ 1 / 500 := by
    have := ho.pw; have := h.wm5
    have : L.p ≤ 1 / 500 := by linarith
    have := (Rat.cast_le (K := ℝ)).2 this
    push_cast at this
    exact this
  have h3 := (abs_nonneg _).trans (hc.X_bd 0)
  have h4 := (abs_nonneg _).trans (hc.V_bd 0 0)
  have h5 := hc.ν1
  have h6 := hc.τ1
  have h7 := hc.τ0
  exact ⟨h3, h1, h2, h4, h5, h7, h6⟩


/-! ## The cells -/

theorem shift_mk {S : Set P} {p : P} {a b : ℝ} (hp : p ∈ Shift S ![a, b]) :
    ![p 0 - a, p 1 - b] ∈ S := by
  have e : ![p 0 - a, p 1 - b] = p - ![a, b] := by funext c; fin_cases c <;> rfl
  rw [e]; exact hp

include h ho hc in
/-- **The box of a placed cell.** -/
theorem bx_cell' (hP : L.POK) {s r : ℕ} (hs : s < L.N) (hrN : r < L.N)
    (hg : (L.ocell true s r).Good) {q : P} (hq : q ∈ (PCellG.toVL hg).set) :
    InB (bxc L s r) ![q 0 + D.X r, q 1 + D.V r s] := by
  obtain ⟨ξ0, ξp, p1, ν0, ν1, -, -⟩ := small h ho hc
  obtain ⟨b1, b2, b3⟩ := PCellG'.box hg hq
  have b4 := PCellG'.top_le hg hq
  have hX := abs_le.1 (hc.X_bd r)
  have hV := abs_le.1 (hc.V_bd r s)
  simp only [InB, bxc, cons_val_zero, cons_val_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · split_ifs with h0
    · by_cases hpr : L.paired r = true
      · rw [xL_pc ⟨hpr, h0⟩] at b1
        have : (L.opc true : ℝ) = L.p := by simp [opc]
        rw [this] at b1
        linarith
      · rw [xL_of (fun e => hpr e.1), h0, Xq_zero] at b1
        rw [hc.X_un r (by simpa using hpr)]
        push_cast at b1; linarith
    · have := (oxL h ho (out := true) (r := r) hs).1
      have := (Rat.cast_le (K := ℝ)).2 this
      push_cast at this
      linarith
  · split_ifs with h0
    · by_cases hpr : L.paired r = true
      · rw [xR_pc ⟨hpr, h0⟩] at b2
        have : (L.opc true : ℝ) = L.p := by simp [opc]
        push_cast at b2
        rw [this] at b2
        linarith
      · rw [xR_of (fun e => hpr e.1), h0, Xq_N] at b2
        rw [hc.X_un r (by simpa using hpr)]
        push_cast at b2; linarith
    · have := (oxR h ho (out := true) (r := r) hs).2
      have := (Rat.cast_le (K := ℝ)).2 this
      push_cast at this
      linarith
  · split_ifs with h0
    · subst h0
      rw [yB_fl rfl] at b3
      rw [hc.V0 s]
      have e1 : L.ofl true s = L.flo s := by simp [ofl]
      have e2 : L.pfl tall s = L.flo s + L.pbon tall s := rfl
      have e3 : 0 ≤ L.pbon tall s := by
        unfold pbon; split
        · split_ifs
          · exact hP.ht0
          · exact le_rfl
        · exact le_rfl
      rw [e1] at b3
      rw [e2]
      have := (Rat.cast_le (K := ℝ)).2 e3
      push_cast at b3 this ⊢
      linarith
    · have := (oyB h ho (out := true) (s := s) hrN).1
      have := (Rat.cast_le (K := ℝ)).2 this
      push_cast at this
      linarith
  · split_ifs with h0
    · rcases oroof (L := L) (out := true) (s := s) (r := r) with hn | ⟨t, -, -, ht, hro⟩
      · rw [hn] at b4
        simp only [Option.map_none, Option.getD_none, ocell_yT] at b4
        rw [h0, h.Yq_N] at b4
        push_cast at b4
        linarith
      · rw [hro] at b4
        simp only [Option.map_some, Option.getD_some] at b4
        have := hc.tip s t ht
        have := (Rat.cast_le (K := ℝ)).2 this
        push_cast at this
        linarith
    · rcases oroof (L := L) (out := true) (s := s) (r := r) with hn | ⟨t, -, hrN', -, -⟩
      · rw [hn] at b4
        simp only [Option.map_none, Option.getD_none] at b4
        have := (oyT h (out := true) (s := s) hrN).2
        have := (Rat.cast_le (K := ℝ)).2 this
        push_cast at this
        linarith
      · exact absurd hrN' h0


/-! ## The other pieces of the upper pocket -/

include h ho hc in
theorem anc_div {a : ℚ} (ha : 0 < a) (hpa : L.opc true / a ≤ 1 / 500) (r : ℕ) :
    |D.X r / (a : ℝ)| ≤ 1 / 500 := by
  obtain ⟨ξ0, ξp, -, -⟩ := small h ho hc
  have hX := hc.X_bd r
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hpa' : (L.p : ℝ) / a ≤ 1 / 500 := by
    have e : L.opc true = L.p := by simp [opc]
    rw [e] at hpa
    have := (Rat.cast_le (K := ℝ)).2 hpa; push_cast at this; exact this
  rw [abs_div, abs_of_pos ha', div_le_iff₀ ha']
  rw [div_le_iff₀ ha'] at hpa'
  linarith

variable (hr : ℚ)

include h ho hc in
theorem bx_ancL (hP : L.POK) (i : Fin L.nA) :
    ∀ p ∈ Shift (L.ancLV hP i).set (D.tp (.ancL i)), InB (bx L hr (.ancL i)) p := by
  obtain ⟨-, -, -, ν0, ν1, -, -⟩ := small h ho hc
  obtain ⟨a0, a1, -, hpa, -⟩ := ancL_bd h ho (out := true) i
  have hd := abs_le.1 (anc_div h ho hc a0 hpa (L.ar i))
  have hV := abs_le.1 (hc.V_bd (L.ar i) 0)
  have hY := h.nearYq 0 (r := L.ar i) (by have := h.arN i; omega)
  have hY1 := (Rat.cast_le (K := ℝ)).2 hY.1
  have hY2 := (Rat.cast_le (K := ℝ)).2 hY.2
  have ha1 := (Rat.cast_le (K := ℝ)).2 a1
  have ha0 : (0 : ℝ) < L.aL i := by exact_mod_cast a0
  push_cast at hY1 hY2 ha1
  apply inB_of <;> intro a ha <;>
    simp only [ancLV, Pc'.ancL, List.mem_cons, List.not_mem_nil, or_false] at ha <;>
    rcases ha with rfl | rfl | rfl <;> simp [bx, tp] <;> linarith

include h ho hc in
theorem bx_ancR (hP : L.POK) (i : Fin L.nA) :
    ∀ p ∈ Shift (L.ancRV hP i).set (D.tp (.ancR i)), InB (bx L hr (.ancR i)) p := by
  obtain ⟨-, -, -, ν0, ν1, -, -⟩ := small h ho hc
  obtain ⟨a0, a1, -, hpa, -⟩ := ancR_bd h ho (out := true) i
  have hd := abs_le.1 (anc_div h ho hc a0 hpa (L.ar i))
  have hV := abs_le.1 (hc.V_bd (L.ar i) (L.N - 1))
  have hY := h.nearYq (L.N - 1) (r := L.ar i) (by have := h.arN i; omega)
  have hY1 := (Rat.cast_le (K := ℝ)).2 hY.1
  have hY2 := (Rat.cast_le (K := ℝ)).2 hY.2
  have ha1 := (Rat.cast_le (K := ℝ)).2 a1
  have ha0 : (0 : ℝ) < L.aR i := by exact_mod_cast a0
  push_cast at hY1 hY2 ha1
  apply inB_of <;> intro a ha <;>
    simp only [ancRV, Pc'.ancR, List.mem_cons, List.not_mem_nil, or_false] at ha <;>
    rcases ha with rfl | rfl | rfl <;> simp [bx, tp] <;> linarith

include h hc in
theorem bx_plug (hP : L.POK) (b : Fin L.nB) (e : Fin 2) :
    ∀ p ∈ Shift (if tall b e then L.plugT hP b e else L.plugS hP b e).set (D.tp (.plug b e)),
      InB (bx L hr (.plug b e)) p := by
  have hx := h.nearXq 0 (s := L.sc b e + 1) (by have := h.scN b e; omega)
  have hx1 := (Rat.cast_le (K := ℝ)).2 hx.1
  have hx2 := (Rat.cast_le (K := ℝ)).2 hx.2
  push_cast at hx1 hx2
  obtain ⟨g1, -⟩ := h.sg b
  have hg : (3 : ℝ) ≤ L.sg b := by
    have := (Rat.cast_le (K := ℝ)).2 g1; push_cast at this; exact this
  have := h.pl0
  have := hP.ht0
  have hp1 : (L.pl : ℝ) ≤ 1 / 10 := by
    have := (Rat.cast_le (K := ℝ)).2 h.pl1; push_cast at this; exact this
  have hp0 : (0 : ℝ) < L.pl := by exact_mod_cast h.pl0
  have hht : (L.ht : ℝ) ≤ L.pl / 4 := by
    have := (Rat.cast_le (K := ℝ)).2 hc.ht; push_cast at this; exact this
  have hht0 : (0 : ℝ) ≤ L.ht := by exact_mod_cast hP.ht0
  have hq : ∀ l : ℝ, 0 ≤ l → l ≤ 1 / 8 → l / L.sg b ≤ 1 / 20 := fun l h0 h1 => by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hl1 := hq L.pl hp0.le (by linarith)
  have hl2 := hq ((L.pl : ℝ) + L.ht) (by linarith) (by linarith)
  have hl0 : 0 ≤ (L.pl : ℝ) / L.sg b := div_nonneg hp0.le (by linarith)
  have hl0' : 0 ≤ ((L.pl : ℝ) + L.ht) / L.sg b := div_nonneg (by linarith) (by linarith)
  split_ifs
  · apply inB_of <;> intro a ha <;>
      simp only [plugT, Pp.plug, List.mem_cons, List.not_mem_nil, or_false] at ha <;>
      rcases ha with rfl | rfl | rfl <;> simp [bx, tp, pxq] <;> linarith
  · apply inB_of <;> intro a ha <;>
      simp only [plugS, Pp.plug, List.mem_cons, List.not_mem_nil, or_false] at ha <;>
      rcases ha with rfl | rfl | rfl <;> simp [bx, tp, pxq] <;> linarith

include h hc in
theorem bx_triL (hP : L.POK) (c : Fin L.nC) :
    ∀ p ∈ Shift (L.cutLO hP c).set (D.tp (.triL c)), InB (bx L hr (.triL c)) p := by
  obtain ⟨t1, t2, -, -⟩ := hc.t_bd c
  have t1' := abs_le.1 t1
  have t2' := abs_le.1 t2
  have hτ := hc.τ1
  have hx0 := hc.tLx c
  obtain ⟨d0, d1, f0, f1⟩ := cutL_bd h c
  have hc4 := h.cc4 c
  have hcN := h.ccN c
  have hX0 : L.XTq (L.cc c - 1) ≤ (L.cc c : ℚ) - 1 + 1 / 100 ∧
      (L.cc c : ℚ) - 1 - 1 / 100 ≤ L.XTq (L.cc c - 1) := by
    have := h.nearXq (L.N - 1) (s := L.cc c - 1) (by omega)
    rw [Nat.cast_sub (by omega : 1 ≤ L.cc c)] at this
    push_cast at this
    exact this
  have hX1 : L.XTq (L.cc c) ≤ (L.cc c : ℚ) + 1 / 100 ∧ (L.cc c : ℚ) - 1 / 100 ≤ L.XTq (L.cc c) :=
    h.nearXq (L.N - 1) (s := L.cc c) (by omega)
  have q1 : L.dLq c ≤ 1 / 7 := d1
  have q2 : 0 < L.dLq c / L.fL c := f0
  have q3 : L.dLq c / L.fL c ≤ 51 / 100 := f1
  have q4 : 0 < L.dLq c := d0
  have a1 := (Rat.cast_le (K := ℝ)).2 hX0.1
  have a2 := (Rat.cast_le (K := ℝ)).2 hX0.2
  have a3 := (Rat.cast_le (K := ℝ)).2 hX1.1
  have a4 := (Rat.cast_le (K := ℝ)).2 hX1.2
  have a5 := (Rat.cast_le (K := ℝ)).2 q1
  have a6 := (Rat.cast_le (K := ℝ)).2 q3
  have a7 := (Rat.cast_le (K := ℝ)).2 (hc.hcut c)
  have a8 := (Rat.cast_lt (K := ℝ)).2 q2
  have a9 := (Rat.cast_lt (K := ℝ)).2 q4
  have a10 := (Rat.cast_lt (K := ℝ)).2 (hP.hcut0 c)
  push_cast at a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  apply inB_of <;> intro a ha <;>
    simp only [cutLO, Pp.cutL, List.mem_cons, List.not_mem_nil, or_false] at ha <;>
    rcases ha with rfl | rfl | rfl | rfl <;> simp only [bx, tp] <;> push_cast <;> linarith

include h hc in
theorem bx_triR (hP : L.POK) (c : Fin L.nC) :
    ∀ p ∈ Shift (L.cutRO hP c).set (D.tp (.triR c)), InB (bx L hr (.triR c)) p := by
  obtain ⟨-, -, t1, t2⟩ := hc.t_bd c
  have t1' := abs_le.1 t1
  have t2' := abs_le.1 t2
  have hτ := hc.τ1
  have hx0 := hc.tRx c
  obtain ⟨d0, d1, f0, f1⟩ := cutR_bd h c
  have hc4 := h.cc4 c
  have hcN := h.ccN c
  have hX1 : L.XTq (L.cc c) ≤ (L.cc c : ℚ) + 1 / 100 ∧ (L.cc c : ℚ) - 1 / 100 ≤ L.XTq (L.cc c) :=
    h.nearXq (L.N - 1) (s := L.cc c) (by omega)
  have hX2 : L.XTq (L.cc c + 1) ≤ (L.cc c : ℚ) + 1 + 1 / 100 ∧
      (L.cc c : ℚ) + 1 - 1 / 100 ≤ L.XTq (L.cc c + 1) := by
    have := h.nearXq (L.N - 1) (s := L.cc c + 1) (by omega)
    push_cast at this
    exact this
  have q1 : L.dRq c ≤ 1 / 7 := d1
  have q2 : 0 < L.dRq c / L.fR c := f0
  have q3 : L.dRq c / L.fR c ≤ 51 / 100 := f1
  have q4 : 0 < L.dRq c := d0
  have a1 := (Rat.cast_le (K := ℝ)).2 hX1.1
  have a2 := (Rat.cast_le (K := ℝ)).2 hX1.2
  have a3 := (Rat.cast_le (K := ℝ)).2 hX2.1
  have a4 := (Rat.cast_le (K := ℝ)).2 hX2.2
  have a5 := (Rat.cast_le (K := ℝ)).2 q1
  have a6 := (Rat.cast_le (K := ℝ)).2 q3
  have a7 := (Rat.cast_le (K := ℝ)).2 (hc.hcut c)
  have a8 := (Rat.cast_lt (K := ℝ)).2 q2
  have a9 := (Rat.cast_lt (K := ℝ)).2 q4
  have a10 := (Rat.cast_lt (K := ℝ)).2 (hP.hcut0 c)
  push_cast at a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  apply inB_of <;> intro a ha <;>
    simp only [cutRO, Pp.cutR, List.mem_cons, List.not_mem_nil, or_false] at ha <;>
    rcases ha with rfl | rfl | rfl | rfl <;> simp only [bx, tp] <;> push_cast <;> linarith

theorem bx_fLow (hP : L.POK) :
    ∀ p ∈ Shift (L.fLowV hP).set (D.tp .fLow), InB (bx L hr .fLow) p := by
  have hN : (0 : ℝ) ≤ L.N := Nat.cast_nonneg _
  apply inB_of <;> intro a ha <;>
    simp only [fLowV, Pp.fLow, List.mem_cons, List.not_mem_nil, or_false] at ha <;>
    rcases ha with rfl | rfl | rfl <;> simp [bx, tp] <;> linarith

theorem bx_fRight (hP : L.POK) (hr0 : 0 < hr) :
    ∀ p ∈ Shift (L.fRightO hP hr hr0).set (D.tp .fRight), InB (bx L hr .fRight) p := by
  have hN : (0 : ℝ) ≤ L.N := Nat.cast_nonneg _
  have h0 : (0 : ℝ) < hr := by exact_mod_cast hr0
  apply inB_of <;> intro a ha <;>
    simp only [fRightO, Pp.fRightO, List.mem_cons, List.not_mem_nil, or_false] at ha <;>
    rcases ha with rfl | rfl | rfl <;> simp [bx, tp] <;> linarith


include h ho hc in
/-- **Every placed piece of the upper pocket lies in its box.** -/
theorem mem_bx (hP : L.POK) (hr0 : 0 < hr)
    (hg : ∀ s r, s < L.N → r < L.N → (L.ocell true s r).Good) (k : PPc L.pt) :
    ∀ p ∈ Shift (L.pcV hP tall hr hr0 hg k).set (D.tp k), InB (bx L hr k) p := by
  cases k with
  | fLow => exact bx_fLow hr hP
  | fRight => exact bx_fRight hr hP hr0
  | cell k =>
    intro p hp
    have hq := shift_mk hp
    have := bx_cell' h ho hc hP (k 0).isLt (k 1).isLt (hg _ _ (k 0).isLt (k 1).isLt) hq
    simpa [InB, bx] using this
  | ancL i => exact bx_ancL h ho hc hr hP i
  | ancR i => exact bx_ancR h ho hc hr hP i
  | plug b e => exact bx_plug h hc hr hP b e
  | triL c => exact bx_triL h hc hr hP c
  | triR c => exact bx_triR h hc hr hP c

end CData

end PLay

end

end Hull.Per
